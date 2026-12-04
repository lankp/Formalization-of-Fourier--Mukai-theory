#!/usr/bin/env python3
"""Compare two statement baselines modulo a rename table (CLAUDE.md, principle 7).

    scripts/check_renames.py [--allow-new] <table.tsv> <old-baseline> <new-baseline>
    scripts/check_renames.py --self-test

A baseline is the output of `scripts/check_statements.sh --update`: one *entry* per `#check`
(`@Name : type`, or `Name : type`) and per `#print axioms` (`'Name' depends on axioms: [...]`),
each possibly spread over several lines (continuation lines are indented).

The table has one `old<TAB>new` pair of fully qualified names per line (`#` starts a comment).

The baselines agree modulo the table when the entries correspond one to one, the name of each
old entry being renamed by the table, and corresponding entries have

* the same axioms (as sets), and
* the same statement, token by token, where an identifier of the old statement may differ from
  the new one only by
    - a table rename of the whole identifier, or of a namespace prefix of it (the structure
      `Foo` renamed to `Bar` also renames `Foo.mk`, `Foo.field`, ...);
    - a table rename seen through dot notation: `x.old` against `x.new` when the table renames
      some `Ns.old` to `Ns'.new` (the pretty-printer writes `Ns.old x` as `x.old`; such
      tokens are counted and reported, since the receiver's type is not checked);
    - the names of the universe variables (compared after renumbering them in order of first
      occurrence in the entry, so `Type u_1` with `Category.{u_2, u_1}` agrees with `Type u`
      with `Category.{v, u}`).

Line breaks and indentation are ignored: a longer name moves the pretty-printer's breaks.
Nothing else is ignored.  In particular a dropped or weakened hypothesis, a changed binder, a
reordered argument, a new axiom, a missing entry and (without `--allow-new`) an entry that is
only in the new baseline all fail.

Exit status: 0 the baselines agree modulo the table; 1 they differ; 2 usage or input error.
"""
import re
import sys

IDENT = r"[^\W\d][\w'!?✝]*(?:\.[^\W\d][\w'!?✝]*)*"
TOKEN = re.compile(r"@?" + IDENT + r"|\d+|\S", re.UNICODE)
IDENT_RE = re.compile(r"@?" + IDENT + r"\Z", re.UNICODE)
LEVEL_WORDS = {"max", "imax"}


class InputError(Exception):
    """A malformed table or baseline."""


# --------------------------------------------------------------------------- the table

def load_table(lines):
    """The rename table as a dictionary `old -> new`."""
    table = {}
    for number, line in enumerate(lines, 1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = line.split()
        if len(fields) != 2:
            raise InputError(f"table line {number}: expected `old<TAB>new`, got {line!r}")
        old, new = fields
        if not (IDENT_RE.match(old) and IDENT_RE.match(new)) or "@" in old + new:
            raise InputError(f"table line {number}: not a pair of names: {line!r}")
        if old in table:
            raise InputError(f"table line {number}: {old} is renamed twice")
        table[old] = new
    targets = {}
    for old, new in table.items():
        if new in targets:
            raise InputError(f"{targets[new]} and {old} are both renamed to {new}")
        targets[new] = old
    return table


def rename_name(name, table):
    """`name` renamed by the table: the longest renamed namespace prefix is replaced."""
    parts = name.split(".")
    for k in range(len(parts), 0, -1):
        head = ".".join(parts[:k])
        if head in table:
            return ".".join([table[head]] + parts[k:])
    return name


# --------------------------------------------------------------------------- baselines

def parse_baseline(text, label):
    """The entries of a baseline: a dictionary `(kind, name) -> content`.

    `kind` is `axioms` (content: the set of axioms) or `type@` / `type` (content: the list of
    tokens of the statement, for `#check @name` / `#check name`)."""
    blocks = []
    for line in text.splitlines():
        if not line.strip():
            continue
        if line[0].isspace():
            if not blocks:
                raise InputError(f"{label}: starts with a continuation line")
            blocks[-1] += " " + line.strip()
        else:
            blocks.append(line.strip())
    entries = {}
    for block in blocks:
        m = re.match(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)\Z",
                     block)
        if m:
            axioms = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
            key, content = ("axioms", m.group(1)), axioms
        else:
            m = re.match(r"(@?)(" + IDENT + r") : (.*)\Z", block, re.UNICODE)
            if not m:
                raise InputError(f"{label}: cannot read the entry {block[:100]!r}")
            key, content = ("type" + m.group(1), m.group(2)), TOKEN.findall(m.group(3))
        if key in entries:
            raise InputError(f"{label}: two entries for {key[1]} ({key[0]})")
        entries[key] = content
    return entries


def canonical_universes(tokens):
    """`tokens` with the universe variables renumbered `u#1, u#2, ...` in order of first
    occurrence, and the list of their names in that order.  Universe variables are read in
    `.{...}` and after `Type` / `Sort`."""
    positions = []
    i, n = 0, len(tokens)
    while i < n:
        tok = tokens[i]
        if tok == "." and i + 1 < n and tokens[i + 1] == "{":
            j = i + 2
            while j < n and tokens[j] != "}":
                positions.append(j)
                j += 1
            i = j
        elif tok in ("Type", "Sort") and i + 1 < n:
            if tokens[i + 1] == "(":
                depth, j = 1, i + 2
                while j < n and depth:
                    depth += {"(": 1, ")": -1}.get(tokens[j], 0)
                    if depth:
                        positions.append(j)
                    j += 1
                i = j - 1
            elif IDENT_RE.match(tokens[i + 1]) and "." not in tokens[i + 1]:
                positions.append(i + 1)
                i += 1
        i += 1
    names, out = {}, list(tokens)
    for p in positions:
        tok = tokens[p]
        if IDENT_RE.match(tok) and tok not in LEVEL_WORDS:
            out[p] = names.setdefault(tok, f"u#{len(names) + 1}")
    return out, list(names)


def explain(old, new, table, last_components):
    """Why the old token may become the new one: `None` (it may not), `"same"`, `"rename"`
    or `"dot"`."""
    if old == new:
        return "same"
    if not (IDENT_RE.match(old) and IDENT_RE.match(new)):
        return None
    if old.startswith("@") != new.startswith("@"):
        return None
    old, new = old.lstrip("@"), new.lstrip("@")
    if rename_name(old, table) == new:
        return "rename"
    a, b = old.split("."), new.split(".")
    if len(a) == len(b) and len(a) > 1 and a[0] == b[0]:
        if all(x == y or (x, y) in last_components for x, y in zip(a[1:], b[1:])):
            return "dot"
    return None


# --------------------------------------------------------------------------- comparison

def compare(table, old_text, new_text, allow_new=False):
    """`(ok, report_lines)`."""
    old = parse_baseline(old_text, "old baseline")
    new = parse_baseline(new_text, "new baseline")
    last_components = {(o.split(".")[-1], n.split(".")[-1]) for o, n in table.items()}
    problems, used, dots, universes = [], set(), [], 0

    for kept in sorted(n for (_, n) in old if n in table.values() and n not in table):
        problems.append(f"the table renames {next(o for o, t in table.items() if t == kept)} "
                        f"to {kept}, which is already an entry of the old baseline")

    matched = set()
    for (kind, name), content in old.items():
        target = rename_name(name, table)
        if target != name:
            used.add(name)
        key = (kind, target)
        if key not in new:
            problems.append(f"{name} ({kind}): no entry {target} in the new baseline")
            continue
        matched.add(key)
        other = new[key]
        if kind == "axioms":
            if content != other:
                gained, lost = sorted(other - content), sorted(content - other)
                problems.append(f"{target}: axioms differ"
                                + (f"; new: {', '.join(gained)}" if gained else "")
                                + (f"; no longer used: {', '.join(lost)}" if lost else ""))
            continue
        (a, names_a), (b, names_b) = canonical_universes(content), canonical_universes(other)
        universes += names_a != names_b
        if len(a) != len(b):
            i = next((i for i, (x, y) in enumerate(zip(a, b))
                      if explain(x, y, table, last_components) is None), min(len(a), len(b)))
            problems.append(f"{target}: statements differ ({len(a)} tokens against {len(b)}), "
                            f"first at token {i}:\n    old: … {' '.join(a[max(0, i - 8):i + 8])}"
                            f"\n    new: … {' '.join(b[max(0, i - 8):i + 8])}")
            continue
        for i, (x, y) in enumerate(zip(a, b)):
            why = explain(x, y, table, last_components)
            if why is None:
                problems.append(f"{target}: statements differ at token {i}: `{x}` against `{y}`"
                                f"\n    old: … {' '.join(a[max(0, i - 8):i + 8])}"
                                f"\n    new: … {' '.join(b[max(0, i - 8):i + 8])}")
                break
            if why == "dot":
                dots.append((target, x, y))
    extra = sorted(n for (k, n) in new if (k, n) not in matched)
    if extra and not allow_new:
        problems.append("entries only in the new baseline: " + ", ".join(sorted(set(extra))))

    report = list(problems)
    for target, x, y in dots:
        report.append(f"note: {target}: `{x}` against `{y}` accepted as dot notation")
    if extra and allow_new:
        report.append("note: entries only in the new baseline (allowed): "
                      + ", ".join(sorted(set(extra))))
    verdict = "DIFFER" if problems else "agree"
    report.append(f"check_renames: baselines {verdict} modulo {len(table)} rename(s): "
                  f"{len(old)} entries, {len(used)} renamed, {len(dots)} dot-notation token(s), "
                  f"universe names renumbered in {universes} entr{'y' if universes == 1 else 'ies'}")
    return not problems, report


# --------------------------------------------------------------------------- self-test

SELF_TABLE = """\
# old	new
Demo.twist_equiv	Demo.isEquivalence_twist
Demo.Data	Demo.EvaluationData
Demo.Data.G	Demo.EvaluationData.functor
"""

SELF_OLD = """\
@Demo.twist_equiv : ∀ {C : Type u_1} [inst : CategoryTheory.Category.{u_2, u_1} C] (D : Demo.Data C) (d : ℤ),
  d ≠ 0 →
    (∀ (F : C), CategoryTheory.IsIso (D.ev.app F)) → D.G.IsEquivalence
Demo.unchanged : ∀ (n : ℕ), n + 0 = n
Demo.first : ∀ (n : ℕ), 0 < n →
  n ≠ 0
Demo.second : ∀ (n : ℕ), 1 < n →
  n ≠ 1
'Demo.twist_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Demo.unchanged' does not depend on any axioms
"""

SELF_NEW = """\
Demo.unchanged : ∀ (n : ℕ), n + 0 = n
@Demo.isEquivalence_twist : ∀ {C : Type u} [inst : CategoryTheory.Category.{v, u} C]
  (D : Demo.EvaluationData C) (d : ℤ),
  d ≠ 0 → (∀ (F : C), CategoryTheory.IsIso (D.ev.app F)) → D.functor.IsEquivalence
Demo.first : ∀ (n : ℕ), 0 < n →
  n ≠ 0
Demo.second : ∀ (n : ℕ), 1 < n →
  n ≠ 1
'Demo.unchanged' does not depend on any axioms
'Demo.isEquivalence_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
"""

SELF_CASES = [
    ("pure renaming, re-wrapped lines, universe names, dot notation", SELF_NEW, True),
    ("a weakened hypothesis (`d ≠ 0 →` dropped)", SELF_NEW.replace("d ≠ 0 → ", ""), False),
    ("a new axiom", SELF_NEW.replace("Quot.sound]", "Quot.sound, Demo.newAxiom]"), False),
    ("a hypothesis changed in place (`d ≠ 0` to `d = 0`)",
     SELF_NEW.replace("d ≠ 0", "d = 0"), False),
    ("two conclusions exchanged between entries (the same lines, as a set)",
     SELF_NEW.replace("  n ≠ 0", "  n ≠ 2").replace("  n ≠ 1", "  n ≠ 0")
     .replace("  n ≠ 2", "  n ≠ 1"), False),
    ("a rename that is not in the table", SELF_NEW.replace("D.ev.app", "D.eval.app"), False),
    ("a universe identified with another", SELF_NEW.replace("{v, u}", "{u, u}"), False),
    ("an entry dropped", "\n".join(SELF_NEW.splitlines()[1:]) + "\n", False),
    ("an entry added", SELF_NEW + "'Demo.extra' does not depend on any axioms\n", False),
]


def self_test():
    table = load_table(SELF_TABLE.splitlines())
    failures = 0
    for description, new_text, expected in SELF_CASES:
        ok, report = compare(table, SELF_OLD, new_text)
        good = ok == expected
        failures += not good
        print(f"[{'ok' if good else 'WRONG'}] {'accepts' if ok else 'rejects'}: {description}")
        if not ok:
            print("       " + report[0].replace("\n", "\n       "))
    print(f"check_renames --self-test: {len(SELF_CASES) - failures}/{len(SELF_CASES)} cases "
          f"behave as expected")
    return 1 if failures else 0


def main(argv):
    args = argv[1:]
    if args == ["--self-test"]:
        return self_test()
    allow_new = "--allow-new" in args
    args = [a for a in args if a != "--allow-new"]
    if len(args) != 3:
        print(__doc__)
        return 2
    try:
        with open(args[0], encoding="utf-8") as f:
            table = load_table(f.read().splitlines())
        with open(args[1], encoding="utf-8") as f:
            old_text = f.read()
        with open(args[2], encoding="utf-8") as f:
            new_text = f.read()
        ok, report = compare(table, old_text, new_text, allow_new)
    except (InputError, OSError) as error:
        print(f"check_renames: {error}")
        return 2
    print("\n".join(report))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
