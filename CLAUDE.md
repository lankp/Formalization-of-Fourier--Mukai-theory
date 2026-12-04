# Instructions for agents working in this repository

Read by every Claude session that works here.  `README.md` is the public summary; this file
holds the working rules; [`docs/STYLE.md`](docs/STYLE.md) the coding style and conventions (a
hard rule).  The coordination of the work (the orchestrator's procedures, the state of the
swarm, the wave briefs) is kept outside this repository; a worker receives its brief with its
task.  If two documents disagree, fix the one that is out of date and say so in the commit
message.

## What the project is

**An open-source repository of Lean 4 formalizations in Fourier–Mukai theory and related
subjects**, which formally verifies the maintainer's work (GL26, LP26, and later preprints) and
offers a library others can use.  It is not a textbook.  The formalizations of the literature
are listed in [`docs/LITERATURE.md`](docs/LITERATURE.md).

**The manuscripts and the literature live in the library.**  Their results are not collected in
a layer of their own: each is a declaration of the library, in the directory and file of its
subject, tagged with its source (`@[paper GL26 "label"]`, `@[stacks XXXX]`; `docs/STYLE.md`).
The tags, not the file layout, map a source to the library: `results/COVERAGE.md` and
`results/TODO.md` are generated from them.

**Standard**: Mathlib's quality throughout, as set out in `docs/STYLE.md`.

**Dependency: Mathlib only.**  The AxiomMath code the library uses is adapted into
`FourierMukai/Stacks/` with attribution (`README.md`, "Attribution"); until that is done,
AxiomMath/Stacks (commit `f56a316`) is a build dependency.  Everything else is proved here.

**State**: every numbered result of GL26 and LP26 has a tagged Lean declaration, and
`scripts/verify_all.sh --full` passes.  The code does not yet meet `docs/STYLE.md` or the
architecture below; the refactor that brings it there (waves A–C) is planned by the
orchestrator.

## Architecture

```
FourierMukai/                      the library (namespaces as in Mathlib)
  ForMathlib/                      general results at Mathlib's paths and in its namespaces
  Stacks/                          foundations adapted from AxiomMath, at its paths, with attribution
  AlgebraicSpace/                  derived categories, base change, duality, relatively perfect
                                   objects over algebraic spaces, by subject
  IntegralTransform/               kernels, integral transforms, their adjoints, equivalences,
                                   base change and loci
  Examples/                        examples and non-vacuity instances
FourierMukaiTest/                  statement pins, the axiom audit
docs/                              STYLE.md, LITERATURE.md, the coverage map, verification
manuscripts/  sources.toml  scripts/  ci/
```

* Two libraries: `FourierMukai` and `FourierMukaiTest`.  No library split by dependency, no
  directory named after a paper or a section of one, files named by subject.
* Declarations live in mathematical namespaces as in Mathlib (`CategoryTheory.Triangulated.…`,
  `AlgebraicGeometry.AlgebraicSpace.…`), not in a project namespace.
* The results of a manuscript or of the literature live where their subject does, each tagged
  with its source; no directory, file or namespace is named after a source.
* The current code is in `FourierMukai/`, `WeakApprox/`, `Spaces/`, `SpacesVerified/` and the
  `StatementCheck*.lean` files; wave A moves it into this tree and deletes the older layer
  `FourierMukai/Scheme/`.

## Working principles

1. **Waves target direct tasks.**  Each task is a named list of results or directories with the
   files it may touch.  No exploratory or open-ended tasks; a task that finds its target blocked
   reports the precise obstacle at once and takes the next item.
2. **Nothing is assumed except the dependency.**  Whatever a proof needs that Mathlib lacks is
   formalized here, whatever its source (a step a manuscript leaves to the reader, a Stacks tag,
   a result of another paper), citing the source in the docstring.  Every item formalized from
   the literature is listed in `docs/LITERATURE.md`.
3. **Ask.**  If a step of a manuscript is unclear or a statement looks wrong, send the precise
   question to the orchestrator, who asks the maintainer (the author).  Do not guess.
4. **Decide effectively and efficiently.**  Route work to the session that already has the right
   build; prefer the shortest correct route; report a dead end quickly instead of working around
   it.
5. **Clean code and architecture.**  One directory per subject, small modules, no duplicated
   definitions (reuse, do not redefine), no dead code, no scratch files.  Refactor duplication
   when found.
6. **Write for publication.**  The repository is public.  Every result of a source keeps a
   stable identifier (its tag), docstrings read as mathematics for a human reader, names are
   descriptive, and `COVERAGE.md` stays an exact map from results to declarations.
7. **Generality.**  The library states each result in the generality that fits it (Mathlib's
   practice: the weakest natural hypotheses, the general setting, Mathlib's normal forms), not
   in a manuscript's wording.  The tagged declaration of a manuscript's result is that
   statement when it implies the printed one, or else a corollary next to it in the same file.
   A statement is not generalized beyond what the library uses or what comes for free.

## Manuscripts

`manuscripts/GL26/` and `manuscripts/LP26/` (`main.tex`, `mainbib.bib`; a `main.pdf` only when the
maintainer supplies one for that version); LaTeX written for the papers follows
`manuscripts/LATEX_CONVENTIONS.md`.  Cite results by number **and** TeX label (labels are
stable).  Do not edit them: only the orchestrator replaces them with a version from the
maintainer, then re-checks `COVERAGE.md` against the new numbering.

## The site

The library is to be published at `fouriermukai.github.io`, a static site in the style of the
Stacks Project that is built at a later stage (after wave C, before the first release).  It is
generated from the repository, so that every fact has one source:

* parts are the top directories of `FourierMukai/`; chapters are subject directories; sections are
  modules, opened by their module docstrings; items are declarations: the docstring rendered as TeX,
  the Lean statement, the axioms, what it uses and what uses it, and a link to its source at the
  release commit;
* each numbered result of a manuscript has a page at its tag `<key>:<TeX label>`: the printed
  statement from `manuscripts/<key>/main.tex`, its declaration where it lives in the library,
  how the two relate, and its row of `COVERAGE.md`; each source has an index page listing its
  results in order;
* items receive permanent tags at the first release (a tags file from tag to declaration), so
  links survive renames; Stacks tags link to the Stacks Project's pages;
* a Lean script exports the declarations and a Python generator renders the pages with MathJax;
  the pages are published in the repository `fouriermukai.github.io`, to which the
  orchestrator asks the maintainer for access when the task starts.

No text of the Stacks Project (GNU FDL) is copied; the site keeps the Apache 2.0 notices and
attribution of Mathlib and AxiomMath; before it shows printed statements,
`manuscripts/README.md` states the licence of the manuscripts, which the maintainer decides.

## Building

Lean `v4.35.0`, Mathlib `v4.35.0`, AxiomMath/Stacks `f56a316` (pinned until wave C).

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get                      # Mathlib oleans
lake build                              # FourierMukai, WeakApprox, StatementCheck
lake build Spaces                       # ~6 700 AxiomMath modules, more than an hour the first time
scripts/check_statements.sh             # pinned statements (also --spaces, --verified)
scripts/verify_all.sh                   # the seven steps below end to end, with Spaces (--help)
scripts/verify_all.sh --full            # also SpacesVerified: on the full build
```

* `SpacesVerified` needs the full AxiomMath build (~19 000 modules, ~12 h, 16 GB + 16 GB swap).
  From wave A on, the merged library needs it, until wave C removes AxiomMath.
* After a container restart (`uptime`) the build needs swap and `vm.max_map_count=262144`, else
  imports fail with "failed to read file ...olean".  A session-start hook in
  `.claude/settings.json` restores both; if a build still fails that way, run `swapon
  /home/user/.swapfile; sysctl -w vm.max_map_count=262144` by hand.  One heavy build at a time
  per container.
* Do not override `autoImplicit`, `relaxedAutoImplicit`, `maxSynthPendingDepth` in a file.

## Hard rules

1. **No `sorry`, no `axiom`.**  Unfinished proofs are not committed.  An open target is a row of
   `COVERAGE.md`.
2. **Nothing is assumed** beyond the dependency.  No theorem is taken as a hypothesis: no
   `…Input` or `…Statement` premise, no result of a paper as a premise.  A result is used by its
   name.  (The existing premises, and the named hypotheses of the older layer listed in
   `results/OPEN_INPUTS.md`, are removed by wave A.)
3. **Every numbered result of a formalized manuscript is proved.**  It has a tagged declaration
   in the library, in the file of its subject, whose statement implies the printed one, in the
   form and generality that fit the library; its docstring says how it relates to the printed
   statement when they differ.  The proof need not follow the manuscript's route.  A rendering
   that is weaker than the printed statement, or false, is not accepted: the missing
   mathematics is formalized, or the precise point is put to the maintainer, and until then the
   result is an open item of `results/TODO.md`.
4. **Pinned statements change only with the orchestrator.**  The baselines in
   `results/statement-baseline*.txt` are re-recorded only by the orchestrator (after
   `scripts/check_renames.py` for a renaming task), or by the verifier for additions only.
5. **Mathlib first.**  What Mathlib has is taken from Mathlib; say so in the docstring.
6. **`docs/STYLE.md` is followed** by all new and changed code.
7. **Never write under `.github/workflows/`** (change `ci/ci.yml` and say so in the commit).
8. **Privacy.**  This repository is public.  The maintainer's private material is never
   committed or sent to a worker.  Nothing about the maintainer's account or plan, no session,
   environment or scheduled-task identifier, no claude.ai link and no model name goes into the
   repository or its commit messages; a commit message ends with the `Co-Authored-By` line
   only (no `Claude-Session` line).  Coordination stays outside this repository.

## Verification before anything is called proved

1. the module compiles from the repository root, exit 0;
2. no `error` in the output, and no linter warning (`docs/STYLE.md`, "Linters");
3. no `sorryAx`; axioms within `propext`, `Classical.choice`, `Quot.sound` (flatten wrapped
   `depends on axioms` lines first);
4. the proof is read, and the statement is read against the manuscript (hard rule 3);
5. **non-vacuity**: every hypothesis-carrying notion is shown satisfiable (an instance, or the
   zero object where meaningful).  Compactness is `RelativeWeakApprox.IsCompactAb`;
6. the whole library builds;
7. the statement checks pass.

Report the outcome of each step; say which were skipped.

## Git and the swarm (no pull requests)

* **Branches.**  `main` is the only permanent branch.  Workers use the fixed branches
  `worker/1` … `worker/5`, one per worker session, each reset to `main` at the start of a task
  and reused for the next; no other branch is created.  Only the orchestrator pushes to `main`,
  after the seven steps on the merged tree; no force-push to `main` (a worker may force-push its
  own `worker/<n>`).  Releases are tags.
* A worker touches only the files its brief names (plus import lines and audits), pushes
  verified pieces as it goes (`git -c push.negotiate=true push -u origin worker/<n>`), merges
  `main` before a push that touches a baseline, and ends with a report: results, files, axioms,
  the seven steps, how each paper result relates to the printed statement, open points.  It does
  not edit `COVERAGE.md` or `manuscripts/`.
* The orchestrator, on each report: checks that the code the task added or changed meets
  `docs/STYLE.md` (its linters, and a reading against its other sections; what falls short goes
  back to the worker before the merge), merges, verifies, reads statements against the manuscript,
  updates `COVERAGE.md` by TeX label (`scripts/coverage_row.py`), regenerates `TODO.md`
  (`scripts/todo.py`) and `PROGRESS.md` (`scripts/progress.py`), pushes `main`, and gives the
  worker its next task.  **Every Markdown file is brought up to date after each finished task**,
  merged or not (`README.md`, this file, `docs/`, `results/`), and information that is
  outdated, repeated or no longer needed is removed.  `python3 scripts/check_docs.py` must
  report no problem.
* **Usage.**  At most six sessions work at once, the verifier included; a session stopped by a
  usage limit waits and is resumed after the reset.
* **Documentation describes the current state only**, in the present tense: no history, no
  dates of decisions, no account of what changed (git keeps that).  Before a new wave, every
  Markdown file matches the merged tree.
