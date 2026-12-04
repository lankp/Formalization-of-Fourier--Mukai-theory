/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Equivalences.Compact
import Spaces.Equivalences.BoundedBelow
import Spaces.Equivalences.PseudoCoherent
import Spaces.Equivalences.Remark26
import Spaces.Equivalences.Remark27
import Spaces.Statements.NonVacuity

/-!
# Non-vacuity of the statements of `Spaces/Equivalences/` (GL26 Remarks 2.6, 2.7)

CLAUDE.md, verification step 5: every hypothesis-carrying notion of `Spaces/Equivalences/` is
satisfiable.

* `homBoundedBelow P`, `homologicallyFinite P` (`Intrinsic.lean`): a zero object has both
  properties (`homBoundedBelow_of_isZero`, `homologicallyFinite_of_isZero`).
* `genAisle G`, `approximable G P` (`Approximable.lean`): a zero object lies in `genAisle G`
  (`genAisle_of_isZero`) and every object of `P` is approximable by `P` modulo the aisle of `G`
  (`approximable_of_mem`).  The two hypotheses of `approximable_iff_minusC` on a `t`-structure
  (`G ∈ t^{≤ b}`, `genCoaisle G ⊆ t^{≥ A}`) hold for the standard `t`-structure of
  `D_{qc,|X|}(X)` and a compact generator `G`, `X` quasi-compact quasi-separated (the proof of
  `approximable_iff_isPseudoCoherent_univ`); the functors of `approximable_map_iff` include the
  identity.
* A compact generator of `D_qc(X)` exists for `X` quasi-compact quasi-separated
  (`BoxGeneration.exists_isCompactGeneratorQc`), so the hypotheses of
  `approximable_iff_isPseudoCoherent` and `isCompactGeneratorQc_map` are satisfiable.
* "`Φ` restricts to an equivalence `P → Q`" (`Statements.IsEquivalenceOn`), "`Φ` is an equivalence",
  "`Φ` commutes with shifts", "`Φ` is exact", "`Φ` preserves coproducts": the identity functor of
  `D_qc(Y)` (`Statements.isEquivalenceOn_id`; Mathlib's instances for `𝟭`).  So the hypotheses of
  `isEquivalenceOn_perf_of_isEquivalence`, `isEquivalence_of_isEquivalenceOn_perf`,
  `isEquivalenceOn_dminusCoh_of_isEquivalence`, `isEquivalenceOn_dbCoh_of_dminusCoh`,
  `isEquivalenceOn_perf_of_dbCoh` and `isEquivalenceOn_tfae` hold for `Y₁ = Y₂` Noetherian and
  `Φ = 𝟭` (`nonVacuity_isEquivalenceOn_tfae`); Noetherian algebraic spaces exist
  (`Statements.setup_hypotheses_satisfiable`).
* `homologicallyFinite_of_perf`, `perf_of_homologicallyFinite` (`Perfect.lean`): a zero object is
  perfect, lies in `D^b_coh` and is homologically finite (`homologicallyFinite_of_isZero`).
* **Remark 2.7** (`isRelPerfOver_of_isEquivalenceOn`): proper morphisms of Noetherian algebraic
  spaces exist (identities), the zero kernel lies in `D^-_coh` (`DminusCoh_of_isZero`), and "`Φ_K`
  induces an equivalence on `𝒮`" is satisfiable as a notion (`Statements.isEquivalenceOn_id`); no
  kernel inducing an equivalence is constructed here (as for
  `Openness.isRelPerfOver_of_isEquivalenceOn_dqc`).  Its premises are GL26 Remark 2.6, Corollary 1.4
  and Lemma 6.1.
* `FieldDualStatement` (a premise): representatives of points exist
  (`Perfectness.exists_represents`), and for a zero object `N` of `D_qc(Spec k)` the hypothesis
  "every `N ⟶ 𝒪[n]` is zero" holds, as does the conclusion (`nonVacuity_fieldDual`).  The premises
  `Dbcoh.PerfOfFibreBoundedSomeClosedStatement` and `Properness.ClosedPointResidueStatement` are
  proved in `SpacesVerified`.
* The premise `Dbcoh.ExistsIsGEIffHomShiftEqZeroStatement` is GL26 Lemma 6.1 (proved,
  `Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

section Categorical

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]

/-- A zero object is bounded below relative to every `P`. -/
theorem homBoundedBelow_of_isZero (P : ObjectProperty C) {X : C} (hX : IsZero X) :
    homBoundedBelow P X :=
  fun _ _ => ⟨0, fun _ _ g => hX.eq_of_tgt g 0⟩

/-- A zero object is homologically finite relative to every `P`. -/
theorem homologicallyFinite_of_isZero (P : ObjectProperty C) {E : C} (hE : IsZero E) :
    homologicallyFinite P E :=
  fun _ _ => ⟨0, fun t _ g => ((shiftFunctor C t).map_isZero hE).eq_of_src g 0⟩

end Categorical

section Triangulated

open CategoryTheory.Pretriangulated
open scoped ZeroObject

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- A zero object lies in `genAisle G`. -/
theorem genAisle_of_isZero (G : C) {F : C} (hF : IsZero F) : genAisle G F :=
  fun _ _ f => hF.eq_of_src f 0

/-- An object of `P` is approximable by `P` modulo the aisle of every `G` (the triangle
`E → E → 0 → E[1]`). -/
theorem approximable_of_mem (G : C) {P : ObjectProperty C} {E : C} (hE : P E) :
    approximable G P E := fun n =>
  ⟨E, 0, 𝟙 E, 0, 0, contractible_distinguished E, hE,
    genAisle_of_isZero G ((shiftFunctor C (-n)).map_isZero (isZero_zero C))⟩

end Triangulated

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Remark 2.6**: the identity functor of `D_qc(Y)` is an equivalence and
restricts to an equivalence on `D^-_coh`, `D^b_coh` and `Perf`. -/
theorem nonVacuity_isEquivalenceOn_tfae (Y : AlgebraicSpaces B S hS) :
    (𝟭 (Dqc Y).FullSubcategory).IsEquivalence ∧
      IsEquivalenceOn (fun A : (Dqc Y).FullSubcategory => DminusCoh Y A.obj)
        (fun A : (Dqc Y).FullSubcategory => DminusCoh Y A.obj) (𝟭 _) ∧
      IsEquivalenceOn (fun A : (Dqc Y).FullSubcategory => DbCoh Y A.obj)
        (fun A : (Dqc Y).FullSubcategory => DbCoh Y A.obj) (𝟭 _) ∧
      IsEquivalenceOn (fun A : (Dqc Y).FullSubcategory => Perf Y A.obj)
        (fun A : (Dqc Y).FullSubcategory => Perf Y A.obj) (𝟭 _) :=
  ⟨inferInstance, isEquivalenceOn_id _, isEquivalenceOn_id _, isEquivalenceOn_id _⟩

/-- **Non-vacuity of `FieldDualStatement`**: for a zero object `N` of `D(𝒪_{Spec k})`, `N` lies in
`D_qc`, every morphism `N ⟶ 𝒪[n]` is zero and `H^{-n}(N) = 0`. -/
theorem nonVacuity_fieldDual {X : AlgebraicSpaces B S hS} (x : Representative X)
    {N : D B S hS x.space} (hN : IsZero N) (n : ℤ) :
    Dqc x.space N ∧ (∀ g : N ⟶ (BoxGeneration.unitD x.space)⟦n⟧, g = 0) ∧
      IsZero ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS x.space.1 x.space.2) (-n)).obj N) :=
  ⟨Dqc_of_isZero hN, fun g => hN.eq_of_src g 0,
    (DerivedCategory.homologyFunctor _ (-n)).map_isZero hN⟩

end RelativeFM.Spaces.Equivalences
