#!/usr/bin/env bash
# End-to-end verification of the repository: the seven steps of CLAUDE.md
# ("Verification before anything is called proved") as one command.
#
#   scripts/verify_all.sh            FourierMukai, WeakApprox, StatementCheck, Spaces (+ Spaces.Audit)
#   scripts/verify_all.sh --full     also SpacesVerified (needs the full AxiomMath build: the verifier)
#   scripts/verify_all.sh --ci       the default library only (FourierMukai, WeakApprox,
#                                    StatementCheck): what CI runs; Spaces is too large for CI
#   scripts/verify_all.sh --clean    first remove this repository's build outputs (.lake/build)
#                                    and fetch Mathlib's cache, so that everything is rebuilt
#   scripts/verify_all.sh --help     this text
#
# Steps (one row each in the summary table):
#   1  build      `lake build`, `lake build Spaces Spaces.Audit`, with --full `lake build SpacesVerified`
#   2  errors     no `error` line in any build, audit or statement-check output
#   3  axioms     every flattened `#print axioms` of FourierMukai/Audit.lean, Spaces/Audit.lean and
#                 of the statement checks (the SpacesVerified pins with --full) is within
#                 {propext, Classical.choice, Quot.sound}; no sorryAx
#   3  sources    no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or override of
#                 autoImplicit, relaxedAutoImplicit, maxSynthPendingDepth, outside comments and
#                 strings (scripts/verify_sources.py scan)
#   4  statements scripts/check_statements.sh (default, --spaces; --verified with --full)
#   5  tags       scripts/tags.py on the built libraries: no unknown key, bad label, duplicate or
#                 unlabelled result; with --full also 0 untagged (every numbered result of the
#                 manuscripts has its declaration with the statement as printed)
#   5  inputs     with --full: every `…Input`/`…Statement : Prop` of Spaces is proved or listed
#                 as open (scripts/verify_sources.py inputs)
#   5  docs       scripts/check_docs.py (links, paths, TODO.md and PROGRESS.md up to date)
#
# Logs go to $LOGDIR (default: a fresh temporary directory).  With --full the summary is also
# written to results/VERIFICATION_RUN.md.  Exit status: 0 if every step passes, 1 otherwise,
# 2 on a usage error.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

usage() { sed -n '2,/^set -uo/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; }
FULL=0; CI=0; CLEAN=0
for a in "$@"; do
  case "$a" in
    --full) FULL=1 ;;
    --ci) CI=1 ;;
    --clean) CLEAN=1 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "verify_all: unknown option $a" >&2; usage >&2; exit 2 ;;
  esac
done
if [ $FULL = 1 ] && [ $CI = 1 ]; then echo "verify_all: --full and --ci exclude each other" >&2; exit 2; fi
MODE="$([ $FULL = 1 ] && echo full || ([ $CI = 1 ] && echo ci || echo default))"
LOGDIR="${LOGDIR:-$(mktemp -d)}"; mkdir -p "$LOGDIR"
OK='(propext|Classical\.choice|Quot\.sound)'
ROWS=(); FAILED=0
row() { ROWS+=("$1|$2|$3|$4"); [ "$3" = FAIL ] && FAILED=1; echo "== $1 $2: $3 — $4"; }
# Error lines of Lake (`error: …`) and of Lean (`file:l:c: error: …`).
errors() { grep -cE '^error|^[^ ]+:[0-9]+:[0-9]+: error' "$1"; }
# Flattened `#print axioms` lines: one "'decl' depends on axioms: [...]" per line.
axiom_lines() { tr '\n' ' ' < "$1" | grep -oE "'[^[]+' depends on axioms: \[[^]]*\]"; }
bad_axioms() { axiom_lines "$1" | grep -vE "\[$OK(, *$OK)*\]$" | wc -l; }

COMMIT=$(git rev-parse HEAD); DIRTY=$(git status --porcelain --untracked-files=no | wc -l)
echo "verify_all ($MODE): commit ${COMMIT:0:7}, $DIRTY modified tracked file(s), logs in $LOGDIR"
{
  echo "commit $COMMIT (tracked files modified: $DIRTY)"
  echo "date $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "lean-toolchain $(cat lean-toolchain)"; lean --version; lake --version
  python3 -c 'import json; [print(p["name"], p["rev"]) for p in json.load(open("lake-manifest.json"))["packages"]]'
} > "$LOGDIR/revisions.txt" 2>&1

# 1. Build.
if [ $CLEAN = 1 ]; then
  rm -rf .lake/build
  lake exe cache get > "$LOGDIR/cache.log" 2>&1
fi
BUILDS=("default:" "Spaces:Spaces Spaces.Audit" "SpacesVerified:SpacesVerified")
S=PASS; N=""; LOGS=()
for b in "${BUILDS[@]}"; do
  name=${b%%:*}; targets=${b#*:}
  [ "$name" = Spaces ] && [ $CI = 1 ] && continue
  [ "$name" = SpacesVerified ] && [ $FULL = 0 ] && continue
  log="$LOGDIR/build-$name.log"; LOGS+=("$log")
  # shellcheck disable=SC2086
  lake build $targets > "$log" 2>&1; e=$?
  [ $e -ne 0 ] && S=FAIL
  jobs=$(grep -oE '[0-9]+ jobs' "$log" | tail -1)
  N="$N${N:+; }lake build${targets:+ $targets}: exit $e, ${jobs:-no job count}"
done
row 1 build $S "$N"

# 4 (before 3, whose axiom check reads its outputs). Statement checks.
S=PASS; N=""; MODES=("" --spaces --verified)
for m in "${MODES[@]}"; do
  [ "$m" = --spaces ] && [ $CI = 1 ] && continue
  [ "$m" = --verified ] && [ $FULL = 0 ] && continue
  log="$LOGDIR/statements${m:-}.log"; LOGS+=("$log")
  if TMPDIR="$LOGDIR" scripts/check_statements.sh $m > "$log" 2>&1; then r=identical
  else S=FAIL; r=DIFFERS; fi
  N="$N${N:+; }${m:-default}: $r"
done
ROW4=("$S" "$N")

# 3. Axioms of the audits and of the statement checks.
AUDITS=(FourierMukai/Audit.lean); [ $CI = 0 ] && AUDITS+=(Spaces/Audit.lean)
S=PASS; N=""; TOTAL=0
for f in "${AUDITS[@]}"; do
  out="$LOGDIR/audit-$(dirname "$f").out"; LOGS+=("$out")
  lake env lean "$f" > "$out" 2>&1 || S=FAIL
done
for out in "$LOGDIR"/audit-*.out "$LOGDIR"/statement-check-*.out; do
  [ -f "$out" ] || continue
  n=$(axiom_lines "$out" | wc -l); b=$(bad_axioms "$out"); s=$(grep -c sorryAx "$out")
  [ "$n" -eq 0 ] || [ "$b" -ne 0 ] || [ "$s" -ne 0 ] && S=FAIL
  TOTAL=$((TOTAL + n))
  N="$N${N:+; }$(basename "$out" .out): $n declarations, $b outside the three axioms, $s sorryAx"
done
ROW3=("$S" "$N")

# 2. Errors anywhere.
E=0; for l in "${LOGS[@]}" "$LOGDIR"/statement-check-*.out; do
  [ -f "$l" ] && E=$((E + $(errors "$l")))
done
row 2 errors "$([ $E -eq 0 ] && echo PASS || echo FAIL)" "$E error line(s) in ${#LOGS[@]} log(s)"
row 3 axioms "${ROW3[0]}" "${ROW3[1]}"
python3 -I -B scripts/verify_sources.py scan > "$LOGDIR/sources-scan.txt" 2>&1 && S=PASS || S=FAIL
row 3 sources $S "$(tail -1 "$LOGDIR/sources-scan.txt")"
row 4 statements "${ROW4[0]}" "${ROW4[1]}"

# 5. Tags, inputs, documents.
LIBS=FourierMukai,WeakApprox; [ $CI = 0 ] && LIBS=$LIBS,Spaces; [ $FULL = 1 ] && LIBS=$LIBS,SpacesVerified
python3 -I -B scripts/tags.py --libs "$LIBS" > "$LOGDIR/tags.txt" 2>&1; e=$?
SUMMARY=$(grep '^tags:' "$LOGDIR/tags.txt" | tail -1)
count() { echo "$SUMMARY" | grep -oE "[0-9]+ $1" | grep -oE '^[0-9]+'; }
if [ -z "$SUMMARY" ]; then S=FAIL; SUMMARY="$(tail -1 "$LOGDIR/tags.txt")"
elif [ $FULL = 1 ]; then [ $e -eq 0 ] && S=PASS || S=FAIL
else
  S=PASS
  for k in "unknown key" "bad label" duplicate unlabelled; do [ "$(count "$k")" != 0 ] && S=FAIL; done
  SUMMARY="$SUMMARY (untagged: the results proved in libraries not built here)"
fi
row 5 tags $S "${SUMMARY#tags: }"
if [ $FULL = 1 ]; then
  python3 -I -B scripts/verify_sources.py inputs > "$LOGDIR/inputs.txt" 2>&1 && S=PASS || S=FAIL
  row 5 inputs $S "$(tail -1 "$LOGDIR/inputs.txt")"
fi
python3 -I -B scripts/check_docs.py > "$LOGDIR/docs.txt" 2>&1 && S=PASS || S=FAIL
row 5 docs $S "$(tail -1 "$LOGDIR/docs.txt")"

# Summary.
table() {
  echo "| step | check | result | counts |"
  echo "|---|---|---|---|"
  for r in "${ROWS[@]}"; do IFS='|' read -r a b c d <<< "$r"; echo "| $a | $b | $c | $d |"; done
}
echo; table
if [ $FULL = 1 ]; then
  {
    echo "# Verification run"
    echo
    echo "Written by \`scripts/verify_all.sh --full\`; do not edit by hand."
    echo "Procedure: [\`VERIFICATION.md\`](VERIFICATION.md), \"End-to-end run\"."
    echo
    echo "Commit \`$COMMIT\`, $(grep '^date' "$LOGDIR/revisions.txt" | cut -d' ' -f2)."
    echo
    table
    echo
    echo "## Versions"
    echo; echo '```'; cat "$LOGDIR/revisions.txt"; echo '```'
    echo
    echo "## Open inputs and statements"
    echo; echo '```'; sed -n '/^## open/,$p' "$LOGDIR/inputs.txt"; echo '```'
  } > results/VERIFICATION_RUN.md
fi
echo
echo "verify_all ($MODE): $([ $FAILED = 0 ] && echo PASS || echo FAIL); logs in $LOGDIR"
exit $FAILED
