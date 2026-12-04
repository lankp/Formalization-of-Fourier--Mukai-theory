# Fourier–Mukai theory in Lean 4

An open-source repository of Lean 4 formalizations in Fourier–Mukai theory and related subjects:
derived categories of algebraic spaces, relative Fourier–Mukai transforms, base change and
duality, and the triangulated-category theory they rest on.  It formally verifies research
papers in these subjects and offers a library that others can use to formalize their own work.

The formalizations of the literature, with where to find them, are listed in
[`docs/LITERATURE.md`](docs/LITERATURE.md).  At present the repository formalizes, in full,

> **GL26**: Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory for
> algebraic spaces*, arXiv:2609.01298, and
>
> **LP26**: Pat Lank and Bregje Pauwels, *Gluing weak approximability along recollements*,
> arXiv:2610.22161,

together with what their proofs need from other works.  No `sorry`; every result depends only on
the axioms `propext`, `Classical.choice`, `Quot.sound`.

## Dependency

**Mathlib** ([`v4.35.0`](https://github.com/leanprover-community/mathlib4)) only.  What a proof
needs beyond Mathlib is proved here, and no theorem is taken as a hypothesis.

The foundations on algebraic spaces come from the AxiomMath formalization of the Stacks Project
and are being adapted into this repository (`FourierMukai/Stacks/`); until that is done,
[AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) (commit `f56a316`) is also a build
dependency.

## Attribution

* **The Stacks Project** (<https://stacks.math.columbia.edu>, the Stacks project authors, GNU Free
  Documentation License) is the source of the foundational statements and of their tags: every
  Stacks result formalized or used here carries its tag (`@[stacks XXXX]`).  Its text is not
  copied.
* **AxiomMath/Stacks** (<https://github.com/AxiomMath/Stacks>, Axiom Math: Kenny Lau, Brian
  Nugent, Ashvin A. Swaminathan, Yunzhou Xie, with AxiomProver; Apache 2.0) is the Lean
  formalization of the Stacks Project on which the foundations rest.  Code adapted from it keeps
  its tags, states its origin and changes in its module docstring, and is listed in a root
  `NOTICE` file (`docs/STYLE.md`, "Adapted code").
* **Mathlib** (<https://github.com/leanprover-community/mathlib4>, the Mathlib community,
  Apache 2.0).

## Architecture

```
FourierMukai/                      the library (namespaces as in Mathlib)
  ForMathlib/                      general results at Mathlib's paths: adjunctions and mates,
                                   triangulated categories, generators, t-structures,
                                   weak approximation
  Stacks/                          foundations adapted from AxiomMath/Stacks, with attribution
  AlgebraicSpace/                  derived categories of algebraic spaces, base change, duality,
                                   relatively perfect objects, by subject
  IntegralTransform/               kernels, integral transforms, adjoints, equivalences,
                                   base change and the Fourier–Mukai loci
  Examples/                        examples and non-vacuity instances
FourierMukaiTest/                  statement pins, axiom audit
docs/                              style guide, literature, coverage map, verification
manuscripts/                       the TeX sources of the formalized manuscripts
sources.toml, scripts/, ci/
```

The library states each result in the generality that fits it.  The results of the manuscripts
and of the literature are spread through it by subject, each tagged with its source
(`@[paper GL26 "label"]`, `@[stacks XXXX]`); `results/COVERAGE.md` maps every numbered result to
its declaration.  Declarations live in Mathlib's namespaces, files are named by
subject, and the code follows Mathlib's style guide, naming conventions and documentation
requirements ([`docs/STYLE.md`](docs/STYLE.md)).

The code is being moved into this layout and brought to that standard.  Until then it is in the
libraries `FourierMukai` (categorical results and an older layer `FourierMukai/Scheme/`, to be
removed), `WeakApprox` (LP26 §§2–4), `Spaces` (algebraic spaces on AxiomMath's definitions) and
`SpacesVerified` (with every AxiomMath theorem `Spaces` uses proved from AxiomMath), with the
statement checks in `StatementCheck*.lean`.

## Checking

A result counts as proved after seven checks: it compiles, no error, no `sorryAx`, only the
three axioms above, the proof is read and its statement read against the manuscript, its
hypotheses are shown satisfiable, and the whole project builds.  Headline statements are
pinned, so a changed statement fails:

```bash
scripts/check_statements.sh              # 18 declarations (Mathlib only)
scripts/check_statements.sh --spaces     # 15 declarations (algebraic spaces)
scripts/check_statements.sh --verified   # 668 declarations (with every AxiomMath input proved)
```

`scripts/verify_all.sh` checks the whole tree at once: the libraries built, the axiom audits,
the pinned statements, a scan for forbidden constructs, the tags against the manuscripts'
labels, every AxiomMath input proved, and the generated documents.  Its full run passes
([`results/VERIFICATION_RUN.md`](results/VERIFICATION_RUN.md)); the CI runs its default-library
part on every push.  Details: [`results/VERIFICATION.md`](results/VERIFICATION.md).

## Building

Lean and Mathlib `v4.35.0`; AxiomMath/Stacks at `f56a316`.

```bash
lake exe cache get          # Mathlib
lake build                  # FourierMukai, WeakApprox (no AxiomMath)
lake build Spaces           # algebraic spaces (~6 700 AxiomMath modules, more than an hour the first time)
lake build SpacesVerified   # every AxiomMath input proved (~19 000 AxiomMath modules, ~12 h, 16 GB + 16 GB swap)
```

## How the work is produced

By AI agents, checked before anything is merged: a coordinating Claude Code session splits the
work into tasks, worker sessions carry out each task on its own branch, and the coordinator
re-runs the checks and reads each statement against the paper before merging into `main`.

## Licence

Apache 2.0; see [`LICENSE`](LICENSE).
