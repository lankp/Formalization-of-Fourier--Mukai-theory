# Verification

What is checked before a result counts as proved, and where each check runs.

## Libraries

| library | contents | build | where it runs |
|---|---|---|---|
| default (`FourierMukai`, `WeakApprox`, `StatementCheck`) | categorical results, LP26 §§2–4 and Theorem 1.1, the older affine and interface layers | `lake build` (~4 min with the Mathlib cache) | every session, CI |
| `Spaces` | algebraic spaces on AxiomMath's **definitions** (`scripts/axiommath/spaces-imports.txt`); every AxiomMath theorem used is a tagged hypothesis (`…Input : Prop`, AxiomMath's statement verbatim, with its Stacks tag) | `lake build Spaces` (~6 700 AxiomMath modules; more than an hour the first time) | every session |
| `SpacesVerified` | discharges each tagged hypothesis by the AxiomMath theorem it names, so the `Spaces` results hold with nothing assumed | `lake build SpacesVerified` (~19 000 AxiomMath modules, ~12 h, peak ~25 GB: 16 GB swap, `vm.max_map_count=262144`; the Proj/Chart/Twist cluster with `LEAN_NUM_THREADS=1`) | the sessions that keep the full AxiomMath build (the persistent verifier) |

Toolchain: Lean and Mathlib `v4.35.0`; AxiomMath/Stacks pinned at `f56a316`.  The project
compiles with `autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`.

## The seven checks (CLAUDE.md)

A result is proved only after all of:

1. its module compiles, exit 0;
2. no `error` in the output;
3. no `sorryAx`; the flattened `#print axioms` sets (`Spaces/Audit.lean`, `FourierMukai/Audit.lean`)
   are within `propext`, `Classical.choice`, `Quot.sound`;
4. the statement is read against the manuscript (`manuscripts/`) and the proof is read;
5. **non-vacuity**: every hypothesis-carrying notion is shown satisfiable by an example;
6. the whole project builds;
7. the pinned statements still match (below).

Workers run them on their branch; the orchestrator re-runs 1–3 and 5–7 on the merge (for
`SpacesVerified`, the full build of the persistent verifier is the check of record) and does
step 4 itself.

## Pinned statements

`scripts/check_statements.sh` re-elaborates a file of `#check`s and `#print axioms` and compares
it with a recorded baseline, so a weakened statement or a new axiom fails even when every proof
compiles.  Only the orchestrator re-records a baseline (`--update`): for additions it has
checked, and for renames once `scripts/check_renames.py` shows that the new baseline is the old
one under the rename table.

| command | file | baseline | pinned |
|---|---|---|---|
| `scripts/check_statements.sh` | `StatementCheck.lean` | `results/statement-baseline.txt` | 18 |
| `scripts/check_statements.sh --spaces` | `StatementCheckSpaces.lean` | `results/statement-baseline-spaces.txt` | 15 |
| `scripts/check_statements.sh --verified` | `StatementCheckVerified.lean` | `results/statement-baseline-verified.txt` | 668 |

## End-to-end run

`scripts/verify_all.sh` runs the seven steps of `CLAUDE.md` ("Verification before anything is
called proved") as one command, prints one summary table (step, check, result, counts) and exits
non-zero if any check fails; the logs stay in `$LOGDIR`.  Three scopes:

* `scripts/verify_all.sh`: `FourierMukai`, `WeakApprox`, `StatementCheck` and `Spaces` (with
  `Spaces.Audit`); every session with the `Spaces` build can run it;
* `scripts/verify_all.sh --full`: also `SpacesVerified`, on a machine with the full AxiomMath
  build (the verifier); it writes the table to `results/VERIFICATION_RUN.md`;
* `scripts/verify_all.sh --ci`: the default library only, as CI runs it (`Spaces` is too large
  for CI).

`--clean` first removes `.lake/build` (all of this repository's oleans, ileans, traces and IR)
and fetches Mathlib's cache, so that the libraries are rebuilt from scratch; `.lake/packages`
(Mathlib's oleans, AxiomMath's oleans built by Lake at the pinned revision, rebuilt by Lake if a
trace does not match) is reused.  The checks:

1. **build**: `lake build`, `lake build Spaces Spaces.Audit`, with `--full` `lake build
   SpacesVerified`; the commit, `lean-toolchain`, the Lean and Lake versions and every revision
   of `lake-manifest.json` are recorded;
2. **errors**: no error line in any build, audit or statement-check output;
3. **axioms**: `FourierMukai/Audit.lean` and `Spaces/Audit.lean` are elaborated, and every
   flattened `#print axioms` of them and of the statement checks (with `--full`, the
   `SpacesVerified` pins of `StatementCheckVerified.lean`) is within `propext`,
   `Classical.choice`, `Quot.sound`, with no `sorryAx`; **sources**: no `sorry`, `admit`,
   `axiom`, `native_decide`, `unsafe` or `set_option` of `autoImplicit`, `relaxedAutoImplicit`,
   `maxSynthPendingDepth` outside comments and strings (`scripts/verify_sources.py scan`);
4. **statements**: `scripts/check_statements.sh` (default and `--spaces`; `--verified` with
   `--full`) regenerates the statement baselines into `$LOGDIR` and requires them identical to
   `results/statement-baseline*.txt`;
5. **tags**: `scripts/tags.py` on the libraries built: no unknown key, bad label, duplicate or
   unlabelled result, and with `--full` no untagged result either (every numbered result of
   GL26 and LP26 has its declaration with the statement as printed); **inputs** (with `--full`):
   every `def …Input : Prop` and `def …Statement : Prop` of `Spaces` is proved, unconditionally,
   by a named declaration of `Spaces` or `SpacesVerified`, or is listed as open in
   `COVERAGE.md`/`TODO.md` (`scripts/verify_sources.py inputs`); **docs**: `check_docs.py`
   (links, paths, `TODO.md` and `PROGRESS.md` up to date).

The step numbers are those of `CLAUDE.md`; reading the proofs and the statements against the
manuscripts (step 4 there) and non-vacuity (step 5) are not mechanical, and are done at each
merge.

## CI

`ci/ci.yml` is the source of the installed `.github/workflows/ci.yml` (from `name: CI`
onwards); the maintainer installs it, since the agents' GitHub connection cannot write
workflows.  On
every push or pull request that changes more than Markdown, `ci/`, `manuscripts/` or
`LICENSE`, it runs `lake build`, `scripts/verify_all.sh --ci`, and the self-tests of
`scripts/check_renames.py` and `scripts/tags.py`; Mathlib's linters (`runLinter`, `lint-style`)
run in two advisory steps that do not fail the job.  `Spaces` and `SpacesVerified` are too large
for CI and are checked as above.
