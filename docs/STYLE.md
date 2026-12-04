# Coding style and conventions

This file is a hard rule (`CLAUDE.md`, hard rule 6): all new and changed Lean code follows it.
The standard is Mathlib's, and Mathlib's own pages are the authority:

* the style guide, <https://mathlib.org/contribute/style.html>;
* the naming conventions, <https://mathlib.org/contribute/naming.html>;
* the documentation requirements, <https://mathlib.org/contribute/doc.html>.

This file summarizes what matters most here and adds the project's own conventions.  Where it is
silent, Mathlib's pages decide; where code and this file disagree, the code is changed.

## Files

* **Header**, exactly (the year is the year the file is created):

  ```lean
  /-
  Copyright (c) 2026 Pat Lank. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Pat Lank
  -/
  module

  public import Mathlib.CategoryTheory.Triangulated.Basic

  import Mathlib.CategoryTheory.Adjunction.Basic
  ```

  Every file is a module: `module` on its own line after the header, a blank line, the
  `public import`s, a blank line, the `import`s, each block alphabetical, `meta` imports first in
  their block.  Keep imports minimal (`#min_imports`).  Definitions whose bodies other files
  unfold go in an `@[expose] public section`, as in Mathlib.
* **Module docstring**, after the imports and one blank line, delimited by `/-!` and `-/` on
  their own lines: a title (`# …`), a summary, then the sections that apply, in this order:
  `## Main definitions`, `## Main results`, `## Notation`, `## Implementation notes`,
  `## References`, `## Tags`.  List items continue with a two-space indent.
* **File names** are `UpperCamelCase` and name the subject (`RelativelyPerfect.lean`), never a
  result number, a section, a paper or a task (`Lemma91.lean`, `AppendixA/`, `LP26/` in the
  library, `…M1.lean` are not allowed).
* **Layout** (`CLAUDE.md`, "Architecture"): general results in `FourierMukai/ForMathlib/` at the
  path Mathlib would give them; adapted AxiomMath code in `FourierMukai/Stacks/` at AxiomMath's
  path; the rest of the library by subject, the results of the manuscripts and of the literature
  included, which have no directory of their own.  One subject per file; split files that grow past
  a few hundred lines.
* A new module goes into its root import file, with an `#print axioms` line in the audit file of
  `FourierMukaiTest`; headline results are pinned in the statement checks.

## Namespaces

Declarations live in the namespaces Mathlib would use for their subject
(`CategoryTheory.Triangulated`, `CategoryTheory.Adjunction`, `AlgebraicGeometry.AlgebraicSpace`,
…), so that dot notation works; there is no project namespace.  A name that would clash with
Mathlib is a sign of duplication: use Mathlib's declaration.  The results of a manuscript live
in the namespace of their subject; no namespace is named after a source.

## Naming

Mathlib's naming conventions, in particular:

* proofs and theorems in `snake_case`; `Prop`s and `Type`s (structures, classes, inductives) in
  `UpperCamelCase`; other terms (definitions, functions) in `lowerCamelCase`; an
  `UpperCamelCase` name inside a `snake_case` one is written in `lowerCamelCase`; acronyms are
  written as a group (`LE`, `le`);
* a function is named like its value; a theorem is named after its statement, conclusion first,
  hypotheses after `_of_` (`isPerfect_of_isRelativelyPerfect`), with Mathlib's abbreviations
  (`le`, `lt`, `ne`, `inj`, `comp`, `map`, `iff`, …);
* predicates are prefixes (`isCompact_iff…`), except Mathlib's suffix predicates (`_injective`,
  `_surjective`, `_mono`, …); structural lemmas follow Mathlib (`ext`, `ext_iff`, `_inj`,
  `_injective`, `induction_on`, `recOn`);
* `Prop`-valued assumptions are classes or definitions named `IsFoo`;
* no name carries a result number, a paper, a task or a status: no `lemma_9_1`, `Theorem15`,
  `…M1`, `…Statement`, `…Input`, `…_holds`, `…_unconditional`, `…Paper`, `…Rest`.

## Statements and definitions

* **No theorem as a hypothesis** (`CLAUDE.md`, hard rule 2): a result is used by its name; a
  hypothesis is a mathematical assumption (an object, a property, an instance).  Hypotheses are
  not bundled into structures (`…Data`, `…Datum`, `…Hypotheses`); use separate arguments, or a
  class when the assumption is a property that instance search should find.
* **Generality** (`CLAUDE.md`, principle 7): the weakest natural hypotheses, typeclass
  assumptions as in Mathlib, the general setting; no unused hypothesis (the `unusedArguments`
  linter).
* Arguments left of the colon when the proof would introduce them; binder types written
  explicitly; the return type of every declaration given.
* Hypotheses are not conjunctions, and in most cases not disjunctions; a conjunction is two
  theorems (a private conjunction lemma may serve both).  Use `≠` in hypotheses and `<` in
  conclusions where both are possible; use Mathlib's normal forms.
* `def` by default (semireducible); `abbrev` only for a genuine abbreviation whose unfolding is
  intended, with the reason in its docstring; a `structure` wrapper when the API is sealed.
  `irreducible_def` only with a documented profiling need.
* `instance` and structure values with `where`; named instances `instFoo…`.  Each field of a
  `structure` or `class` has a docstring.
* Attributes where Mathlib would put them: `@[simp]`, `@[ext]`, `@[simps]`, `@[reassoc]`,
  `@[to_additive]`, `@[to_dual]`.
* Mathlib first (`CLAUDE.md`, hard rule 5): never redefine what Mathlib has; never define the
  same notion twice in this repository.

## Proofs

* `:= by` at the end of the statement line, never `by` alone on a line; the statement's
  continuation lines indented 4 spaces, the proof 2; one tactic per line, except short
  sequences of one idea (`cases h; simp`); focusing dots `·` for new goals; `<;>` either on one
  line or with the next tactic indented.
* Short declarations: aim for at most 30 lines; the linter's hard limit is 200 non-comment lines.
  Split long proofs at natural intermediate statements.
* No blank lines inside a declaration; a short comment explains a step instead.
* Terminal `simp` is not squeezed; a non-terminal `simp` is `simp only [...]` (the `flexible`
  linter).  No `erw`, and no `rfl` after `simp`/`rw` to force unfolding: add the missing API
  lemma instead.
* `fun x ↦ …` (not `λ`); `<|` and `|>` (not `$`); a space after `←` in `rw`/`simp`.
* `calc`: relations aligned, `_` left-justified.
* No `set_option maxHeartbeats` without a comment stating why; no `set_option` overriding
  `autoImplicit`, `relaxedAutoImplicit` or `maxSynthPendingDepth`; no `sorry`, `axiom`, `admit`.
* Avoid `nonrec`; avoid numeric projections (`.1`, `.2`) except on `Prod`, `And`, `Iff`,
  `Sigma`.

## Documentation

* Every definition, structure, class, named instance and main theorem has a docstring (`/-- … -/`,
  continuation lines not indented), written as mathematics for a human reader: what the
  declaration states or constructs, not how the proof goes.
* References: `[Key]` with the key registered in `sources.toml` (it plays the role of Mathlib's
  `docs/references.bib`); precise citations ("[GL26, Lemma 2.21]").  Stacks Project results carry `@[stacks XXXX]` (Mathlib's attribute);
  text of the Stacks Project (GFDL) is not copied into docstrings.
* LaTeX and Markdown as in Mathlib: code in backticks, mathematics in `$…$`.

## Tags of results from the literature

* Every result of a source carries a tag on its declaration, as Mathlib tags Stacks results:
  `@[paper GL26 "lem:left_adjoint"]`, optionally with a third string for a part or a variant
  (`"(2)"`, `"general form"`).  The tag of a result is `<key>:<TeX label>`; a source without TeX
  labels is tagged by number (`@[paper ST01 "2.10"]`).
* Exactly one declaration per tag (and part) is the paper's result, in the file of its subject:
  the library's statement itself when it implies the printed one, or else a corollary next to
  it.  Its docstring begins with the number and label (`**Lemma 7.4** (`lem:morph_adj`)`) and
  says how it relates to the printed statement when they differ.  General forms may carry the
  same tag with a variant string.
* The sources are registered in `sources.toml` (key, authors, title, arXiv identifier, DOI,
  zbMATH number, the version formalized, the path of its TeX if it is in `manuscripts/`).
  `scripts/tags.py` checks the tags against the manuscripts' labels and generates the tables;
  numbers are read from the manuscripts, never typed.

## Adapted code (attribution)

Code adapted from AxiomMath/Stacks lives in `FourierMukai/Stacks/`, keeps its `@[stacks]` tags,
and is brought to this file's standard.  Its module docstring has the line

> Adapted from AxiomMath/Stacks, `StacksFrontier.…` (commit `f56a316`), Apache 2.0; changes: …

stating briefly what changed, and the root file `NOTICE` names AxiomMath/Stacks
(<https://github.com/AxiomMath/Stacks>; Kenny Lau, Brian Nugent, Ashvin A. Swaminathan,
Yunzhou Xie) and the commit.  Mathlib's version of a notion replaces AxiomMath's wherever one
exists.

## Deprecation

Until the first release, renamed or removed declarations need no deprecated alias.  From the
first release on, Mathlib's rule applies: `@[deprecated (since := "YYYY-MM-DD")] alias old := new`,
or `@[deprecated "…" (since := …)]` with a message when there is no direct replacement.

## Linters

Code is finished when it builds with no warning and passes:

* `lake build`: the syntax linters of Mathlib's standard set (line length 100, header, flexible
  tactics, unused variables, …);
* `lake exe runLinter`: the environment linters (`docBlame`, `unusedArguments`, `simpNF`,
  `defLemma`, …);
* `lake exe lint-style`: the text-based style linters (Unicode allow-list, …).
