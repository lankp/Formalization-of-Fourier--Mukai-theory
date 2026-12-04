/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Statements.Notions
import Spaces.Statements.Main
import Spaces.Statements.Inputs
import Spaces.Statements.NonVacuity

/-!
# GL26's headline results stated over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), current
manuscript.  The headline results are stated as `Prop`s over the algebraic-space layer
(`Spaces/`, on AxiomMath/Stacks' definitions), with the paper's hypotheses, in namespace
`RelativeFM.Spaces.Statements`.  They are *targets*: nothing here proves them.

* `Spaces/Statements/Notions.lean`: the vocabulary (Noetherian, proper, flat, finite type,
  quasi-affine; `|X|`, closed points, representatives; the cube of Setup 2.20, `L(t')^*K`,
  `Φ_{L(t')^*K}`; "fully faithful / an equivalence on `D_qc`, `D^b_coh`"; `fm(K)`, `FM(K)`).
* `Spaces/Statements/Main.lean`: the statements.
* `Spaces/Statements/Inputs.lean`, `Spaces/Statements/NonVacuity.lean`: non-vacuity of every
  hypothesis (CLAUDE.md step 5), with five tagged AxiomMath inputs used only there.

Each statement takes the base `(B, S, hS)` explicitly and `hZ : B.Contains (⊤_ Scheme)` (needed
by AxiomMath's notion of Noetherian algebraic space; always satisfied, AxiomMath's
`BigFppfSite.contains_terminal`).  GL26's base algebraic space is `S'`.

## The statements

* Theorem 1.2 (= Thm 12.9; `fm` clause = Thm 12.3 + Cor 12.4) — TeX label: `thm:fm_locus`; Lean
  name: `FMLociIsOpenAndBaseChangeStatement`; gap: none
* Theorem 12.9 — TeX label: `thm:fm_locus_weak_approx`; Lean name:
  `FMLocusIsOpenAndBaseChangeStatement`; gap: none
* Corollary 12.4 — TeX label: `cor:deform`; Lean name: `FMLociBaseChangeStatement`; gap: none
* Theorem 1.3 (= Props 6.2 + 6.8) — TeX label: `thm:stacky_all_coincide`; Lean name:
  `IsRelativelyPerfectTFAEStatement`; gap: none
* Theorem 1.6 — TeX label: `introthm:descent_ascent`; Lean name:
  `DescentAscentClosedFibresTFAEStatement`; gap: none
* Theorem 10.13 — TeX label: `thm:descent_ascent`; Lean name: `DescentAscentTFAEStatement`; gap:
  none
* Corollary 6.18 — TeX label: `cor:noetherian_base_change_for_relative_perfectness`; Lean name:
  `IsRelPerfOverBaseChangeKernelStatement`; gap: none
* Lemma 12.2 — TeX label: `lem:independence_for_rep_with_ff_or_eq`; Lean name:
  `FibreRepresentativeIndependenceStatement`; gap: none
* Theorem 12.3 — TeX label: `thm:openness_for_equivalence_fullfaithful_dbcoh`; Lean name:
  `FMLociIsOpenStatement`; gap: none
* Theorem 1.7 (= Prop 11.4) — TeX label: `thm:elliptic_fibration_autoequivalence`; Lean name:
  `EllipticFibrationAutoequivalenceStatement` (`Spaces/Elliptic/Statement.lean`); gap: none

"none" means: hypotheses and conclusion as in the manuscript, read through the conventions of
`Notions.lean` (AxiomMath's model of `|X|` and of its representatives; "on `D_qc`" and "on
`D^b_coh`" as restriction to full subcategories; Setup 2.20's unused `T` dropped where a result
does not mention it).  Each statement's docstring repeats its reading.
-/
