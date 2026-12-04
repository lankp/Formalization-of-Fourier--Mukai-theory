#!/usr/bin/env python3
"""Source checks of `scripts/verify_all.sh` (steps 5 and 6).

    python3 scripts/verify_sources.py scan      forbidden constructs in the Lean sources
    python3 scripts/verify_sources.py inputs    the `…Input`/`…Statement : Prop` of `Spaces`

`scan` reports, outside comments and docstrings, every `sorry`, `admit`, `axiom` declaration,
`native_decide`, `unsafe`, and `set_option` of `autoImplicit`, `relaxedAutoImplicit` or
`maxSynthPendingDepth`, in the four libraries and the three statement-check files.

`inputs` lists every `def …Input : Prop` and `def …Statement : Prop` of `Spaces`, with the
declaration of `Spaces` or `SpacesVerified` that proves it (a `theorem`, `lemma`, `def` or
`instance` whose conclusion is that proposition), or, failing one, the place `results/COVERAGE.md`
or `results/TODO.md` lists it as open.  A proposition that is neither is reported.

Both exit 1 when something is reported (for `inputs`: an unaccounted proposition).
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = ('FourierMukai', 'WeakApprox', 'Spaces', 'SpacesVerified')
EXTRA = ('StatementCheck.lean', 'StatementCheckSpaces.lean', 'StatementCheckVerified.lean')
FORBIDDEN = re.compile(
    r'\bsorry\b|\badmit\b|^\s*(?:private\s+|protected\s+)?axiom\s|\bnative_decide\b|\bunsafe\b'
    r'|set_option\s+(?:autoImplicit|relaxedAutoImplicit|maxSynthPendingDepth)\b', re.M)
DEF = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:protected\s+)?def\s+"
                 r"([\w.']*(?:Input|Statement))\b", re.M)
DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:private\s+|protected\s+)?"
                  r"(theorem|lemma|def|abbrev|instance)\s+([\w.'«»]*)", re.M)


def lean_files(dirs):
    for d in dirs:
        for base, _, names in os.walk(os.path.join(ROOT, d)):
            for n in sorted(names):
                if n.endswith('.lean'):
                    yield os.path.relpath(os.path.join(base, n), ROOT)


def strip(text):
    """The text with comments, docstrings and string literals blanked (newlines kept)."""
    out, i, n = [], 0, len(text)
    blank = lambda s: re.sub(r'[^\n]', ' ', s)
    while i < n:
        if text.startswith('/-', i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith('/-', j):
                    depth, j = depth + 1, j + 2
                elif text.startswith('-/', j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            out.append(blank(text[i:j])); i = j
        elif text.startswith('--', i):
            j = text.find('\n', i); j = n if j < 0 else j
            out.append(blank(text[i:j])); i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out.append(blank(text[i:j + 1])); i = j + 1
        else:
            out.append(text[i]); i += 1
    return ''.join(out)


def scan():
    hits = []
    for f in list(lean_files(LIBS)) + [e for e in EXTRA if os.path.exists(os.path.join(ROOT, e))]:
        code = strip(open(os.path.join(ROOT, f), encoding='utf8').read())
        for m in FORBIDDEN.finditer(code):
            line = code.count('\n', 0, m.start()) + 1
            hits.append(f'{f}:{line}: {m.group().strip()}')
    for h in hits:
        print(h)
    print(f'scan: {len(hits)} forbidden construct(s)')
    return 1 if hits else 0


def assign(code, start):
    """The position of the `:=` that ends the signature beginning at `start` (outside brackets),
    or -1."""
    depth = 0
    for i in range(start, len(code) - 1):
        c = code[i]
        if c in '([{⦃':
            depth += 1
        elif c in ')]}⦄':
            depth -= 1
        elif c == ':' and code[i + 1] == '=' and depth == 0:
            return i
    return -1


def conclusion(sig):
    """The part of a declaration signature after its last top-level `:`."""
    depth, last = 0, -1
    for i, c in enumerate(sig):
        if c in '([{⦃':
            depth += 1
        elif c in ')]}⦄':
            depth -= 1
        elif c == ':' and depth == 0 and sig[i + 1:i + 2] != '=':
            last = i
    return sig[last + 1:] if last >= 0 else ''


def inputs():
    props = []
    for f in lean_files(('Spaces',)):
        code = strip(open(os.path.join(ROOT, f), encoding='utf8').read())
        for m in DEF.finditer(code):
            sig = code[m.end():assign(code, m.end())]
            if conclusion(sig).strip() == 'Prop':
                props.append((m.group(1).split('.')[-1], f, code.count('\n', 0, m.start()) + 1))
    proofs = {}
    for f in lean_files(('Spaces', 'SpacesVerified')):
        code = strip(open(os.path.join(ROOT, f), encoding='utf8').read())
        for m in DECL.finditer(code):
            stop = assign(code, m.end())
            nxt = DECL.search(code, m.end())
            if stop < 0 or (nxt and nxt.start() < stop):
                continue
            sig = code[m.end():stop]
            for name in set(re.findall(r"[\w']+(?:Input|Statement)\b", conclusion(sig))):
                # A proof is conditional when its hypotheses name another input or statement.
                others = set(re.findall(r"[\w']+(?:Input|Statement)\b", sig)) - {name}
                proofs.setdefault(name, []).append((
                    not others, f.startswith('SpacesVerified'),
                    f'{m.group(2)} ({f}:{code.count(chr(10), 0, m.start()) + 1})'))
    listed = {}
    for doc in ('results/COVERAGE.md', 'results/TODO.md'):
        for n, line in enumerate(open(os.path.join(ROOT, doc), encoding='utf8'), 1):
            for name in re.findall(r"[\w']+(?:Input|Statement)\b", line):
                listed.setdefault(name, f'{doc}:{n}')
    proved, open_, missing = [], [], []
    for name, f, line in props:
        best = max(proofs.get(name, []), default=None)
        if best and best[0]:
            proved.append(f'{name} ({f}:{line}) — proved by {best[2]}')
        elif name in listed:
            via = f'; conditional proof {best[2]}' if best else ''
            open_.append(f'{name} ({f}:{line}) — open, listed at {listed[name]}{via}')
        else:
            via = f' (only conditional proofs, e.g. {best[2]})' if best else ''
            missing.append(f'{name} ({f}:{line}) — neither proved nor listed as open{via}')
    for title, rows in (('proved', proved), ('open', open_), ('unaccounted', missing)):
        print(f'## {title}: {len(rows)}')
        for r in rows:
            print('  ' + r)
    print(f'inputs: {len(props)} propositions, {len(proved)} proved, {len(open_)} open, '
          f'{len(missing)} unaccounted')
    return 1 if missing else 0


if __name__ == '__main__':
    sys.exit({'scan': scan, 'inputs': inputs}[sys.argv[1]]())
