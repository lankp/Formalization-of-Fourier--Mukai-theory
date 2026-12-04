# Policy: what this repository takes from AxiomMath/Stacks

**Rule.**  The only dependency is Mathlib (`CLAUDE.md`, "What the project is").  The AxiomMath
code the library uses is adapted into `FourierMukai/Stacks/` with attribution (`docs/STYLE.md`,
"Adapted code"), Mathlib first; no theorem is taken as a hypothesis (`CLAUDE.md`, hard rule 2).
This file describes how the current code uses AxiomMath/Stacks, the Axiom Math formalization of
the Stacks Project, until the refactor replaces it: wave A removes the tagged inputs below and
merges `Spaces` with `SpacesVerified`; wave C adapts the AxiomMath code used and removes the
dependency.

## AxiomMath as a Lake dependency

AxiomMath/Stacks is required in `lakefile.toml`, pinned at
`f56a316ddf7a930906d88b78d6f9a2668cffd0cf` (Lean/Mathlib `v4.35.0`, the same dependency
revisions as this repository).  Nothing is copied from it.  The default targets (`lake build`:
`FourierMukai`, `WeakApprox`, `StatementCheck`) do not import it; two libraries do:

* **`Spaces`** (directory `Spaces/`) imports the AxiomMath modules listed in
  `scripts/axiommath/spaces-imports.txt`: AxiomMath's definitions (algebraic spaces, the small
  étale site, `D(𝒪_X)`, `D_QCoh`, `Lf^*`, `Rf_*`, `⊗^L`, `Perf`, support) and the theorems
  that come with a small closure.  The closure has about 6 750 AxiomMath modules and does not
  contain `StacksFrontier.RingTheory.MilnorPatching.Relative`, the module that needs the most
  memory.  An AxiomMath **theorem** outside it is a **tagged input**: a `def …Input : Prop` in
  `Spaces/AxiomMathInputs.lean` or in the `Inputs.lean` of an area (`Spaces/<Area>/Inputs.lean`,
  `Spaces/Supported/DetectingInputs.lean`), whose docstring gives the Stacks tag, the AxiomMath
  declaration and its file, and whose statement is AxiomMath's verbatim (same binders, same
  hypotheses, same conclusion; an AxiomMath definition from a module outside the list is written
  out by its body, and the docstring says so).  A theorem of `Spaces` that uses the input takes
  it as a hypothesis.
* **`SpacesVerified`** (directory `SpacesVerified/`) imports the AxiomMath theorems themselves
  and proves every tagged input from the declaration it names (`SpacesVerified/Discharge.lean`
  and the files of each area).  The results over algebraic spaces are stated there
  unconditionally, with `#print axioms` within `propext`, `Classical.choice`, `Quot.sound`.  It
  also holds the results whose proof needs an AxiomMath module outside the reach of `Spaces`.
  Its AxiomMath closure has about 19 000 modules, `MilnorPatching.Relative` included; the build
  and its memory set-up are in `README.md` and `CLAUDE.md` ("Building").  Only sessions that
  keep the full AxiomMath build run it.

A module is added to `spaces-imports.txt` only after its closure is checked with
`python3 -I scripts/axiommath/closure.py <AxiomMath checkout> <Module>` (Lake's checkout is
`.lake/packages/Stacks`): the closure of `Spaces` stays small and free of
`MilnorPatching.Relative`; otherwise the theorem is a tagged input.

## How a use is marked

1. **The tagged input** is the machine-readable mark: the theorem that uses an AxiomMath result
   takes its `…Input` as a hypothesis, so the dependency is visible in its type, not only in a
   comment.
2. **The discharge** in `SpacesVerified` names the same AxiomMath declaration.
3. **Module docstrings**: a file whose mathematics rests on a Stacks tag says so in its header,
   with the tag number and the AxiomMath declaration.

A tag named in prose alone is not a mark.  The named inputs of the older layers
(`FourierMukai/Scheme/`, `FourierMukai/Prelim/`) are recorded in `results/OPEN_INPUTS.md`.  The
namespace `RelativeFM.StacksInterface` holds `Tag09SN` (`FourierMukai/Prelim/Stacks09SN.lean`),
discharged from AxiomMath by `Spaces.Stacks.tag09SN` (`Spaces/Stacks/Tags.lean`), and the
theorem `koszulDetectionInput` (`FourierMukai/Scheme/IdealNeemanM1.lean`).

The Stacks tags the papers cite, with the AxiomMath declarations for each, are in
[`AXIOMMATH_TAGS.md`](AXIOMMATH_TAGS.md); the map from the papers' notions to AxiomMath's
definitions, with a fidelity verdict for each, is [`AXIOMMATH_MAP.md`](AXIOMMATH_MAP.md).

## If an AxiomMath theorem becomes importable in `Spaces`

When an AxiomMath theorem enters the closure of `Spaces` (a smaller module, or AxiomMath in
Mathlib), its input is replaced by the theorem and the consumers lose the hypothesis.  The
change is mechanical because each input is AxiomMath's statement verbatim: no proof in `Spaces`
depends on how an AxiomMath theorem is proved, only on its statement.
