/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Locus.Proposition128
import Spaces.Dbcoh.NonVacuity
import Spaces.Conservative.NonVacuity

/-!
# Non-vacuity of the statements of `Spaces/Locus/` (GL26 Proposition 12.8)

CLAUDE.md, verification step 5: every hypothesis-carrying notion of `Spaces/Locus/` is
satisfiable.

* **Proposition 12.8** (`isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd`,
  `prop:relatively_perfect_locus`): its hypotheses are
  those of Setup 2.20, satisfiable by `Statements.setup_hypotheses_satisfiable` (the base space of
  an affine locally Noetherian scheme, identity morphisms), with the zero kernel
  `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`; for it both loci are all of `|S'|`
  (`isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd_nonVacuity`), so the loci are not empty for
  trivial reasons.
* **Lemma 6.7** (`PerfectLocusIsOpenStatement`, a premise): its hypotheses hold for `E = 0` on every
  Noetherian algebraic space, and then the set in its conclusion is all of `|X|`
  (`perfectFibreLocus_of_isZero`).
* `openSubspace W hW`: every algebraic space has the open subset `W = |X|`
  (`nonVacuity_openSubspace`).
* `isCompactGeneratorQc_pull`: an identity is quasi-affine
  (`Conservative.isQuasiAffineHom_of_isIso`), and `D_qc` of a quasi-compact quasi-separated space
  has a compact generator (`BoxGeneration.exists_isCompactGeneratorQc`).
* `QuasiPerfectRest.isQuasiPerfect_of_compactGenerator`: `E = 0` satisfies its hypothesis for
  every compact generator, `Rf_*(0 ⊗^L G) ≅ 0` being perfect.

The statements `Properness.PerfOfTensorPointBoundedStatement`,
`Dbcoh.PerfOfFibreBoundedSomeClosedStatement`, `Conservative.QuasiAffinePushConservativeStatement`,
`PerfectLocusIsOpenStatement` are GL26 results proved in `SpacesVerified`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Locus

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Proposition 12.8**: a zero kernel lies in `D^b_coh(Y₁ ×_{S'} Y₂)` and both
of its relatively perfect loci are all of `|S'|`. -/
theorem isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd_nonVacuity {S' Y₁ Y₂ : AlgebraicSpaces B S
    hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) :
    DbCoh _ K ∧ relPerfLocusFst f₁ f₂ K = Set.univ ∧ relPerfLocusSnd f₁ f₂ K = Set.univ := by
  refine ⟨DbCoh_of_isZero hK, Set.eq_univ_of_forall fun p => ?_, Set.eq_univ_of_forall fun p => ?_⟩
  · obtain ⟨x, hx⟩ := Perfectness.exists_represents p
    exact ⟨x, hx, (nonVacuity_isRelPerfOver_of_baseChangeKernel f₁ f₂ x.hom hK).2.1⟩
  · obtain ⟨x, hx⟩ := Perfectness.exists_represents p
    exact ⟨x, hx, (nonVacuity_isRelPerfOver_of_baseChangeKernel f₁ f₂ x.hom hK).2.2⟩

/-- **Non-vacuity of Lemma 6.7**: for `M ≅ 0` (which lies in `D^b_coh`) the derived fibre is
perfect at every point. -/
theorem perfectFibreLocus_of_isZero {Y : AlgebraicSpaces B S hS} {M : D B S hS Y}
    (hM : IsZero M) : DbCoh Y M ∧ perfectFibreLocus M = Set.univ := by
  refine ⟨DbCoh_of_isZero hM, Set.eq_univ_of_forall fun q => ?_⟩
  obtain ⟨s, hs⟩ := Perfectness.exists_represents q
  exact ⟨s, hs, Perf_of_isZero (isZero_pull_obj _ hM)⟩

/-- **Non-vacuity of `openSubspace`**: the whole space is the open subspace with point set
`|X|`. -/
theorem nonVacuity_openSubspace (X : AlgebraicSpaces B S hS) :
    Set.range (ptsMap (openSubspaceι (Set.univ : Set (Pts X)) isOpen_univ)) = Set.univ :=
  range_ptsMap_openSubspaceι _ _

end RelativeFM.Spaces.Locus
