#!/usr/bin/env python3
"""Apply a rename table (CLAUDE.md, principle 7) to source files.

    scripts/apply_renames.py [--dry-run] [--short] <table.tsv> [path ...]

The table is the one `scripts/check_renames.py` reads: `old<TAB>new`, fully qualified names.
Without paths, every tracked `.lean` file is treated; give Markdown files explicitly.

An identifier (code, docstrings and comments alike) is rewritten when it is

* an old name, or a name in the namespace of an old name (`Old.field` when `Old` is renamed);
* an old name with leading namespaces dropped, as written inside `namespace` / after `open`,
  provided old and new name agree on the dropped namespaces and at least two components
  remain (`EvaluationData.exists_decomp` for `RelativeFM.SphericalTwist.EvaluationData.…`).

With `--short`, one remaining component is enough (`exists_decomp`), and so is dot notation
(`D.exists_decomp`): use it only on the files of the directory being renamed, and read the
diff, since a short name can denote something else.  A short name that the table renames
differently in two namespaces is left alone.

After applying a table, build: what the substitution missed is an unknown identifier.
"""
import re
import subprocess
import sys

from check_renames import IDENT, InputError, load_table, rename_name

TOKEN = re.compile(r"(?<![\w.'!?✝@])(@?)(" + IDENT + r")", re.UNICODE)


def short_forms(table, short):
    """`(old components, new components)` for the old names with leading namespaces dropped."""
    forms, ambiguous = {}, set()
    for old, new in table.items():
        o, n = old.split("."), new.split(".")
        common = 0
        while common < min(len(o), len(n)) - 1 and o[common] == n[common]:
            common += 1
        for drop in range(1, common + 1):
            if len(o) - drop >= (1 if short else 2):
                key, value = tuple(o[drop:]), tuple(n[drop:])
                if forms.setdefault(key, value) != value:
                    ambiguous.add(key)
    for key in ambiguous:  # the same short name in two namespaces, renamed differently
        del forms[key]
    return forms


def rewrite(name, table, forms, short):
    renamed = rename_name(name, table)
    if renamed != name:
        return renamed
    parts = tuple(name.split("."))
    for k in range(len(parts), 0, -1):
        if parts[:k] in forms:
            return ".".join(forms[parts[:k]] + parts[k:])
    if short and len(parts) > 1:
        # dot notation: `x.old` for a renamed `Ns.old`
        last = {}
        for o, n in table.items():
            last.setdefault(o.split(".")[-1], set()).add(n.split(".")[-1])
        last = {o: next(iter(ns)) for o, ns in last.items() if len(ns) == 1}
        if any(p in last for p in parts[1:]):
            return ".".join((parts[0],) + tuple(last.get(p, p) for p in parts[1:]))
    return name


def main(argv):
    args = argv[1:]
    dry, short = "--dry-run" in args, "--short" in args
    args = [a for a in args if a not in ("--dry-run", "--short")]
    if not args:
        print(__doc__)
        return 2
    try:
        with open(args[0], encoding="utf-8") as f:
            table = load_table(f.read().splitlines())
    except (InputError, OSError) as error:
        print(f"apply_renames: {error}")
        return 2
    paths = args[1:] or subprocess.run(["git", "ls-files", "*.lean"], check=True,
                                       capture_output=True, text=True).stdout.split()
    forms = short_forms(table, short)
    total = 0
    for path in paths:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        count = 0

        def substitute(m):
            nonlocal count
            new = rewrite(m.group(2), table, forms, short)
            count += new != m.group(2)
            return m.group(1) + new

        result = TOKEN.sub(substitute, text)
        if count:
            total += count
            print(f"{path}: {count} identifier(s)")
            if not dry:
                with open(path, "w", encoding="utf-8") as f:
                    f.write(result)
    print(f"apply_renames: {total} identifier(s) in {len(paths)} file(s)"
          + (" (dry run)" if dry else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
