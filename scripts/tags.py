#!/usr/bin/env python3
"""Tags of the built libraries against the labels of the sources (CLAUDE.md, principle 7).

    scripts/tags.py [--libs L1,L2] [--tags-file F] [--all-kinds] [--table [OUT]]
    scripts/tags.py --self-test

A result of a source is tagged on its declaration with `@[paper KEY "label"]`, optionally with a
third string (`FourierMukai/Tags/Attribute.lean`).  This script

* reads the registry `sources.toml` (one table per key);
* reads the tags: for each library that is built (`FourierMukai`, `WeakApprox`, `Spaces`,
  `SpacesVerified`; `--libs` chooses) it runs `<Lib>/Tags.lean`, which imports the library and
  runs `#paper_tags`; `--tags-file F` reads that output from a file instead;
* reads, for each source whose TeX is registered, the numbered environments of the TeX with
  their numbers and labels (the numbers are computed from the TeX, never typed), and the
  numbered equations whose label begins with `def:` (a definition displayed as an equation);

and reports

1. tags whose key is not in `sources.toml`;
2. tags whose label does not exist in the TeX of the source, or is not the label of a numbered
   environment or of an item of one;
3. two declarations that both carry the statement as printed of the same tag and part;
4. numbered results without a declaration that carries the statement as printed;
5. numbered results that have no label and no labelled item, which cannot be tagged.

**Statement as printed.**  A tag without third string, or with a third string in parentheses
(`"(2)"`: a part of the statement), marks the declaration that carries the statement as
printed.  Any other third string (`"general form"`, `"for functors"`) marks a variant; variants
are listed in the table and are not counted in 3 and 4.  An item label of an enumeration inside
a result (`\\item \\label[lemma]{lem:foo2}`) is the tag of that item: a result all of whose
labelled items are tagged, or whose own label is tagged, is covered.

**Kinds.**  By default 4 and 5 concern theorems, propositions, lemmas, corollaries, definitions
and lemma-definitions; `--all-kinds` includes remarks, examples, setups and the other numbered
environments.

`--table` writes the Markdown table of the tags (source, number, label, declarations) to OUT, or
to the standard output: the table that is to replace the hand-kept part of `results/COVERAGE.md`.

Exit status: 0 no problem; 1 problems (they are printed, with their counts); 2 usage or input
error.
"""
import os
import re
import subprocess
import sys
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = ["FourierMukai", "WeakApprox", "Spaces", "SpacesVerified"]
FIELDS = ["authors", "title", "arxiv", "doi", "zbmath", "version"]
RESULT_KINDS = {"theorem", "proposition", "lemma", "corollary", "definition", "lemma-definition",
                "equation"}


class InputError(Exception):
    pass


# --------------------------------------------------------------------------- sources.toml

def load_sources(text):
    try:
        data = tomllib.loads(text)
    except tomllib.TOMLDecodeError as error:
        raise InputError(f"sources.toml: {error}")
    for key, table in data.items():
        if not isinstance(table, dict):
            raise InputError(f"sources.toml: `{key}` is not a table")
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", key):
            raise InputError(f"sources.toml: the key `{key}` is not letters and digits")
        for field in FIELDS:
            if field not in table:
                raise InputError(f"sources.toml: [{key}] has no `{field}`")
        if not isinstance(table["authors"], list) or not table["authors"]:
            raise InputError(f"sources.toml: [{key}] `authors` is a non-empty list of names")
    return data


# --------------------------------------------------------------------------- TeX

class Result:
    """A numbered environment of a TeX source."""

    def __init__(self, kind, title, number, line):
        self.kind, self.title, self.number, self.line = kind, title, number, line
        self.label = None
        self.items = {}  # label of an item of a first-level enumeration -> "(k)"

    def name(self):
        return f"{self.title} {self.number}"


def strip_comment(line):
    return re.sub(r"(?<!\\)%.*", "", line)


LABEL = re.compile(r"\\label(?:\[[^\]]*\])?\{([^}]*)\}")


def tex_results(text):
    """The numbered environments of a TeX source, in order, and the set of all its labels."""
    lines = [strip_comment(line) for line in text.split("\n")]
    source = "\n".join(lines)
    envs = {}  # environment -> (counter, title)
    within = {}  # counter -> the sectioning level that resets it
    for m in re.finditer(r"\\newtheorem(\*?)\{([^}]+)\}(?:\[([^\]]+)\])?\{([^}]*)\}"
                         r"(?:\[([^\]]+)\])?", source):
        star, env, shared, title, parent = m.groups()
        if star:
            continue
        envs[env] = (shared or env, title)
        if parent:
            within[env] = parent
    for m in re.finditer(r"\\numberwithin\{([^}]+)\}\{([^}]+)\}", source):
        within[m.group(1)] = m.group(2)
    for counter, level in within.items():
        if level != "section":
            raise InputError(f"the counter `{counter}` is numbered within `{level}`: "
                             "only `section` is handled")
    counters = {counter: 0 for counter, _ in envs.values()}
    results, labels = [], set()
    section, appendix = 0, False
    current, depth, item = None, 0, 0
    equation, in_equation = 0, None  # the equation counter; the line of an open `equation`
    begin = re.compile(r"\\begin\{([^}]+)\}")
    token = re.compile(r"\\appendix\b|\\section\{|\\begin\{([^}]+)\}|\\end\{([^}]+)\}|\\item\b"
                       r"|\\setcounter\{enumi\}\{(\d+)\}|" + LABEL.pattern)
    for number, line in enumerate(lines, 1):
        for m in token.finditer(line):
            text_ = m.group(0)
            if text_.startswith("\\appendix"):
                appendix, section = True, 0
            elif text_.startswith("\\section"):
                section += 1
                for counter in counters:
                    if within.get(counter) == "section":
                        counters[counter] = 0
                if within.get("equation") == "section":
                    equation = 0
            elif text_.startswith("\\begin"):
                env = m.group(1)
                if env in envs and current is None:
                    counter, title = envs[env]
                    counters[counter] += 1
                    prefix = ""
                    if within.get(counter) == "section":
                        prefix = (chr(64 + section) if appendix else str(section)) + "."
                    current = Result(env, title, f"{prefix}{counters[counter]}", number)
                    results.append(current)
                    depth, item = 0, 0
                elif current is not None and env in ("enumerate", "itemize"):
                    depth += 1
                elif env == "equation":
                    equation += 1
                    in_equation = number
            elif text_.startswith("\\end"):
                env = m.group(2)
                if env == "equation":
                    in_equation = None
                if current is not None and env == current.kind:
                    current = None
                elif current is not None and env in ("enumerate", "itemize"):
                    depth -= 1
            elif text_.startswith("\\item"):
                if current is not None and depth == 1:
                    item += 1
            elif text_.startswith("\\setcounter"):
                if current is not None and depth == 1:
                    item = int(m.group(3))
            else:
                label = m.group(4)
                labels.add(label)
                if current is None and in_equation is not None and label.startswith("def:"):
                    # a definition displayed as a numbered equation (GL26: `def:pec`)
                    prefix = ""
                    if within.get("equation") == "section":
                        prefix = (chr(64 + section) if appendix else str(section)) + "."
                    defined = Result("equation", "Equation", f"({prefix}{equation})", in_equation)
                    defined.label = label
                    results.append(defined)
                    continue
                if current is None or re.match(r"(eq|diag|cond|fig|tab|ft)[:_]", label):
                    continue
                if depth == 0 and item == 0 and current.label is None:
                    current.label = label
                elif depth == 1 and item > 0:
                    current.items.setdefault(label, f"({item})")
    del begin
    return results, labels


# --------------------------------------------------------------------------- tags

class Tag:
    def __init__(self, key, label, part, decl):
        self.key, self.label, self.part, self.decl = key, label, part, decl

    def primary(self):
        """Does the declaration carry the statement as printed (of the result or of a part)?"""
        return self.part == "-" or bool(re.fullmatch(r"\(.*\)", self.part))

    def ident(self):
        return (self.key, self.label, self.part, self.decl)


def parse_tags(output):
    """The tags in the output of `#paper_tags`."""
    tags, lines, i = [], output.split("\n"), 0
    found = False
    while i < len(lines):
        m = re.search(r"paper tags: (\d+)\s*$", lines[i])
        i += 1
        if not m:
            continue
        found = True
        for _ in range(int(m.group(1))):
            while i < len(lines) and lines[i].startswith("  | "):
                i += 1
            fields = lines[i].split("\t") if i < len(lines) else []
            if len(fields) != 4:
                raise InputError(f"output of #paper_tags: line {i + 1} is not a tag")
            tags.append(Tag(*fields))
            i += 1
    if not found:
        raise InputError("no output of #paper_tags found")
    return tags


def built(lib):
    return os.path.exists(os.path.join(ROOT, ".lake", "build", "lib", "lean", lib + ".olean"))


def run_tags(lib):
    path = os.path.join(lib, "Tags.lean")
    if not os.path.exists(os.path.join(ROOT, path)):
        raise InputError(f"{path} does not exist")
    run = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True)
    if run.returncode != 0:
        raise InputError(f"`lake env lean {path}` failed:\n{run.stdout}{run.stderr}")
    return parse_tags(run.stdout)


# --------------------------------------------------------------------------- the checks

def check(sources, tags, tex, all_kinds=False):
    """`tex` maps a key to `(results, labels)`.  Returns the five lists of problems."""
    unknown, no_label, twice, untagged, unlabelled = [], [], [], [], []
    seen = {}
    covered = {}  # key -> set of labels (of results and of items) with a primary declaration
    for tag in tags:
        if tag.key not in sources:
            unknown.append(f"{tag.key}:{tag.label} on {tag.decl}: the key `{tag.key}` is not in "
                           "sources.toml")
            continue
        if tag.key in tex:
            results, labels = tex[tag.key]
            known = {r.label for r in results if r.label} | {l for r in results for l in r.items}
            if tag.label not in labels:
                no_label.append(f"{tag.key}:{tag.label} on {tag.decl}: no such label in the TeX")
                continue
            if tag.label not in known:
                no_label.append(f"{tag.key}:{tag.label} on {tag.decl}: the label is not that of "
                                "a numbered environment or of an item of one")
                continue
        if tag.primary():
            other = seen.setdefault((tag.key, tag.label, tag.part), tag.decl)
            if other != tag.decl:
                part = "" if tag.part == "-" else " " + tag.part
                twice.append(f"{tag.key}:{tag.label}{part}: {other} and {tag.decl}")
            covered.setdefault(tag.key, set()).add(tag.label)
    for key, (results, _) in tex.items():
        have = covered.get(key, set())
        for r in results:
            if not all_kinds and r.kind not in RESULT_KINDS:
                continue
            if r.label is None and not r.items:
                unlabelled.append(f"{key} {r.name()} (line {r.line})")
            elif not (r.label in have or (r.items and all(l in have for l in r.items))):
                missing = [f"{l} {p}" for l, p in r.items.items() if l not in have]
                detail = r.label or ""
                if r.items and missing and (r.label is None or len(missing) < len(r.items)):
                    detail = (detail + "; items without declaration: " + ", ".join(missing)
                              ).lstrip("; ")
                untagged.append(f"{key} {r.name()}: {detail}")
    return unknown, no_label, twice, untagged, unlabelled


def table(sources, tags, tex):
    """The Markdown table of the tags."""
    out = ["| Source | Result | Tag | Declarations |", "|---|---|---|---|"]

    def cell(found):
        primary = [t for t in found if t.primary()]
        variants = [t for t in found if not t.primary()]
        parts = [f"`{t.decl}`" + ("" if t.part == "-" else f" {t.part}") for t in primary]
        parts += [f"`{t.decl}` ({t.part})" for t in variants]
        return "; ".join(parts)

    for key in sources:
        mine = [t for t in tags if t.key == key]
        if key in tex:
            for r in tex[key][0]:
                rows = [(r.label, "")] if r.label else []
                rows += [(label, " " + part) for label, part in r.items.items()]
                for label, part in rows:
                    found = sorted((t for t in mine if t.label == label), key=Tag.ident)
                    if found:
                        out.append(f"| {key} | {r.name()}{part} | `{key}:{label}` | "
                                   f"{cell(found)} |")
        else:
            for label in sorted({t.label for t in mine}):
                found = sorted((t for t in mine if t.label == label), key=Tag.ident)
                out.append(f"| {key} | {label} | `{key}:{label}` | {cell(found)} |")
    return "\n".join(out) + "\n"


# --------------------------------------------------------------------------- self-test

SELF_TEX = r"""
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{lemma-definition}[theorem]{Lemma-Definition}
\newtheorem*{ack}{Acknowledgments}
\section{One}
\begin{theorem}\label{thm:a} % \label{thm:commented}
  \begin{equation}\label{eq:one} x \end{equation}
\end{theorem}
\begin{remark}\label{rem:r} \end{remark}
\section{Two}
\begin{lemma}\hfill
  \begin{enumerate}
    \item \label[lemma]{lem:b1} first
    \item \label[lemma]{lem:b2} second
      \begin{enumerate} \item \label{lem:nested} \end{enumerate}
  \end{enumerate}
\end{lemma}
\begin{lemma}
  \label{lem:c}
  \begin{enumerate} \item \label{lem:c1} x \end{enumerate}
  \begin{enumerate} \setcounter{enumi}{3} \item \label{lem:c4} y \end{enumerate}
\end{lemma}
\begin{lemma} no label \end{lemma}
\begin{ack} thanks \end{ack}
\appendix
\section{App}
\begin{lemma-definition}\label{def:d} \end{lemma-definition}
"""


def self_test():
    failures = 0

    def expect(name, got, want):
        nonlocal failures
        if got != want:
            failures += 1
            print(f"FAIL {name}: got {got!r}, expected {want!r}")

    results, labels = tex_results(SELF_TEX)
    expect("numbers", [(r.title, r.number, r.label) for r in results],
           [("Theorem", "1.1", "thm:a"), ("Remark", "1.2", "rem:r"), ("Lemma", "2.1", None),
            ("Lemma", "2.2", "lem:c"), ("Lemma", "2.3", None),
            ("Lemma-Definition", "A.1", "def:d")])
    expect("items", [r.items for r in results[2:4]],
           [{"lem:b1": "(1)", "lem:b2": "(2)"}, {"lem:c1": "(1)", "lem:c4": "(4)"}])
    expect("comment", "thm:commented" in labels, False)
    expect("equation label", "eq:one" in labels and results[0].label == "thm:a", True)
    sources = load_sources('[P]\nauthors = ["A"]\ntitle = "T"\narxiv = ""\ndoi = ""\n'
                           'zbmath = ""\nversion = ""\ntex = "x.tex"\n'
                           '[Q]\nauthors = ["B"]\ntitle = "U"\narxiv = ""\ndoi = ""\n'
                           'zbmath = ""\nversion = ""\n')
    tex = {"P": (results, labels)}
    out = ("x.lean:1:0: info: paper tags: 7\n"
           "P\tdef:d\t-\tN.d\nP\tlem:b1\t-\tN.b1\nP\tlem:c\t(1)\tN.c1\n"
           "P\tlem:c\tgeneral form\tN.cg\nP\tthm:a\t-\tN.a\n  | docstring\n"
           "P\tthm:a\tfor rings\tN.a'\nQ\t2.10\t-\tN.q\n")
    tags = parse_tags(out)
    expect("parse", [t.ident() for t in tags][:2],
           [("P", "def:d", "-", "N.d"), ("P", "lem:b1", "-", "N.b1")])
    expect("clean", check(sources, tags, tex),
           ([], [], [], ["P Lemma 2.1: items without declaration: lem:b2 (2)"],
            ["P Lemma 2.3 (line 25)"]))
    expect("all kinds", check(sources, tags, tex, True)[3],
           ["P Remark 1.2: rem:r", "P Lemma 2.1: items without declaration: lem:b2 (2)"])
    bad = tags + [Tag("R", "x", "-", "N.r"), Tag("P", "lem:zzz", "-", "N.z"),
                  Tag("P", "eq:one", "-", "N.e"), Tag("P", "thm:a", "-", "N.a2"),
                  Tag("P", "lem:c", "general form", "N.cg2")]
    unknown, no_label, twice, _, _ = check(sources, bad, tex)
    expect("unknown key", len(unknown), 1)
    expect("no label", [s.split(" on ")[0] for s in no_label], ["P:lem:zzz", "P:eq:one"])
    expect("twice", twice, ["P:thm:a: N.a and N.a2"])
    rows = table(sources, tags, tex).split("\n")
    expect("table", rows[2:5],
           ["| P | Theorem 1.1 | `P:thm:a` | `N.a`; `N.a'` (for rings) |",
            "| P | Lemma 2.1 (1) | `P:lem:b1` | `N.b1` |",
            "| P | Lemma 2.2 | `P:lem:c` | `N.c1` (1); `N.cg` (general form) |"])
    expect("table, no TeX", rows[-2], "| Q | 2.10 | `Q:2.10` | `N.q` |")
    for name, text in [("bad toml", "[P]\nauthors = []\n"), ("missing field", '[P]\ntitle = "T"\n')]:
        try:
            load_sources(text)
            expect(name, "accepted", "InputError")
        except InputError:
            pass
    cases = 13
    print(f"tags --self-test: {cases - failures}/{cases} cases pass")
    return 1 if failures else 0


# --------------------------------------------------------------------------- main

def main(argv):
    args = argv[1:]
    if args == ["--self-test"]:
        return self_test()
    libs, tags_file, all_kinds, want_table, out = None, None, False, False, None
    try:
        while args:
            arg = args.pop(0)
            if arg == "--libs":
                libs = args.pop(0).split(",")
            elif arg == "--tags-file":
                tags_file = args.pop(0)
            elif arg == "--all-kinds":
                all_kinds = True
            elif arg == "--table":
                want_table = True
                if args and not args[0].startswith("--"):
                    out = args.pop(0)
            else:
                raise IndexError
    except IndexError:
        print(__doc__)
        return 2
    try:
        with open(os.path.join(ROOT, "sources.toml"), encoding="utf-8") as f:
            sources = load_sources(f.read())
        tex = {}
        for key, source in sources.items():
            if source.get("tex"):
                with open(os.path.join(ROOT, source["tex"]), encoding="utf-8") as f:
                    tex[key] = tex_results(f.read())
        if tags_file:
            with open(tags_file, encoding="utf-8") as f:
                tags = parse_tags(f.read())
            read = [tags_file]
        else:
            read = libs if libs is not None else [lib for lib in LIBS if built(lib)]
            if not read:
                raise InputError("no library is built")
            tags = [tag for lib in read for tag in run_tags(lib)]
    except (InputError, OSError) as error:
        print(f"tags: {error}")
        return 2
    tags = list({tag.ident(): tag for tag in tags}.values())
    tags.sort(key=Tag.ident)
    if want_table:
        text = table(sources, tags, tex)
        if out:
            with open(out, "w", encoding="utf-8") as f:
                f.write(text)
        else:
            sys.stdout.write(text)
    problems = check(sources, tags, tex, all_kinds)
    titles = ["tags whose key is not in sources.toml",
              "tags whose label is not the label of a numbered result",
              "two declarations with the statement as printed",
              "numbered results without a declaration",
              "numbered results without a label (cannot be tagged)"]
    report = sys.stderr if want_table and not out else sys.stdout
    for title, items in zip(titles, problems):
        if items:
            print(f"{title} ({len(items)}):", file=report)
            for item in items:
                print(f"  {item}", file=report)
    numbered = sum(len(results) for results, _ in tex.values())
    print(f"tags: {len(tags)} tag(s) from {', '.join(read)}; {len(sources)} source(s), "
          f"{numbered} numbered environment(s) in {len(tex)} TeX source(s); "
          + ", ".join(f"{len(items)} {word}" for word, items in
                      zip(["unknown key", "bad label", "duplicate", "untagged", "unlabelled"],
                          problems)), file=report)
    return 1 if any(problems) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
