/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Tags.Attribute
import Spaces.Mates.CommShiftTwoRestriction
import Spaces.Mates.MonoidalClosed
import Spaces.Mates.Qcqs
import Spaces.QuasiPerfectRest.Proposition512

/-!
# Lemma 2.13: `D_qc(X)` is a closed `Δ`-category

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`): "For each `X ∈ Sp`, set
`X^* = X_* = D_qc(X)`, which is a closed `Δ`-category with product `⊗` and internal Hom
`𝐑𝓗om(E, -)`."

In Lipman, *Notes on derived functors and Grothendieck duality*, (3.6.7)(c), a *monoidal
`Δ`-category* is a `Δ`-category (a triangulated category) that is a symmetric monoidal category
whose product `⊗` is a `Δ`-functor of two variables in the sense of (2.4.3): `⊗(-, B)` and
`⊗(A, -)` are `Δ`-functors, with isomorphisms `θ₁ : TA ⊗ B ≅ T(A ⊗ B)` and
`θ₂ : A ⊗ TB ≅ T(A ⊗ B)`, natural in the other variable, such that the two composites
`TA ⊗ TB ⟶ TT(A ⊗ B)` (`θ₁` then `θ₂`, and `θ₂` then `θ₁`) are negatives of each other.  It is
*closed* when `- ⊗ B` has a right adjoint `[B, -]` (Definition 3.5.1).  No compatibility of the
associativity, unit and symmetry isomorphisms, or of the internal Hom, with `T` is required.

## Main definitions

* `tensorCommShift₂`: `⊗^L` on `D(𝒪_X)` is a `Δ`-functor of two variables (Mathlib's
  `Functor.CommShift₂Int`): AxiomMath's `DerivedTensorProduct.commShift₂` (Stacks 06YU);
* `tensorQcCommShift₂`: the same for the product of the monoidal category `D_qc(X)`, restricted
  along the inclusion (`Functor.CommShift₂.ofPostcompInt`).

## Main results

* `closedDeltaCategory_dqc`: **Lemma 2.13**, "closed `Δ`-category": for `X ∈ Sp`, `D_qc(X)` is a
  triangulated category (Stacks 06UQ), symmetric monoidal with product `⊗^L` (`symmetricDqc`),
  whose product is a `Δ`-functor of two variables (`tensorQcCommShift₂`, with `⊗(A, -)` and
  `⊗(-, B)` triangulated), and closed (`monoidalClosedDqcOfQcqs`, internal Hom `𝐑𝓗om(E, -)` of
  Lemma 2.11).

The rest of Lemma 2.13 (the adjoint pair `(^*, _*)` of monoidal `Δ`-pseudofunctors of Lipman
(3.6.10)) is `Mates.dqcPullPushData` (`Spaces/Mates/Qcqs.lean`), `lemma_2_13_delta_*`
(`Spaces/Mates/DeltaQc.lean`) and `dqcPullPushData_isMonoidal`
(`Spaces/Mates/MonoidalPseudofunctor.lean`).

## Rendering

Mathlib's `Functor.CommShift₂Int` gives the commutation isomorphisms with the shift by every
`n ∈ ℤ` in each variable, natural in the other variable, which for two shifts `p`, `q` commute up
to the sign `(-1) ^ (p * q)`; for `p = q = 1` this is the anticommutation of Lipman (2.4.3).  A
`Δ`-functor is a functor commuting with the shifts (Mathlib's `Functor.CommShift`, determined by
the shift by `1`) and triangulated (`Functor.IsTriangulated`).

## Inputs

`Spaces.Tag08F5Input` (Stacks 08F5), `Spaces.Tag06UQInput` (Stacks 06UQ),
`Spaces.Tag0CR4Input` (Stacks 0CR4, the coherator of Lemma 2.11).

## Non-vacuity

The structures exist for every quasi-compact quasi-separated algebraic space.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D(𝒪_X)` -/

section D

variable (X : AlgebraicSpaces B S hS)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the product on `D(𝒪_X)`: `⊗^L` is a
`Δ`-functor of two variables (Lipman (2.4.3)), with Mathlib's sign `(-1) ^ (p * q)`
(AxiomMath's `DerivedTensorProduct.commShift₂`). -/
@[instance_reducible]
def tensorCommShift₂ : (tensor X).CommShift₂Int :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift₂

/-- The shift structure of `M ⊗^L -` read off `tensorCommShift₂` is that of
`QuasiPerfectRest.tensorObj_commShift`. -/
theorem tensorCommShift₂_commShiftObj (M : D B S hS X) :
    (tensorCommShift₂ X).commShiftObj M = tensorObj_commShift M :=
  rfl

/-- The shift structure of `- ⊗^L E` read off `tensorCommShift₂` is that of
`QuasiPerfectRest.tensorFlipObj_commShift`. -/
theorem tensorCommShift₂_commShiftFlipObj (E : D B S hS X) :
    (tensorCommShift₂ X).commShiftFlipObj E = tensorFlipObj_commShift E :=
  rfl

end D

/-! ### `D_qc(X)` -/

section Dqc

variable (h08F5 : Tag08F5Input B S hS) {X : AlgebraicSpaces B S hS} [(Dqc X).IsTriangulated]

/-- The product of `D_qc(X)` followed by the inclusion is `⊗^L` on the included objects. -/
def tensorQcCompιIso :
    letI := monoidalDqc X h08F5
    curriedTensor (Dqc X).FullSubcategory ⋙ (Functor.whiskeringRight _ _ _).obj (Dqc X).ι ≅
      (Dqc X).ι ⋙ tensor X ⋙ (Functor.whiskeringLeft _ _ _).obj (Dqc X).ι :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun _ ↦ NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the product on `D_qc(X)`: the product of the
monoidal category `D_qc(X)` (`monoidalDqc`) is a `Δ`-functor of two variables, with the sign
`(-1) ^ (p * q)` (Lipman (2.4.3)): `tensorCommShift₂` restricted along the fully faithful
inclusion `D_qc(X) ⥤ D(𝒪_X)` (`Functor.CommShift₂.ofPostcompInt`). -/
@[instance_reducible]
def tensorQcCommShift₂ :
    letI := monoidalDqc X h08F5
    (curriedTensor (Dqc X).FullSubcategory).CommShift₂Int :=
  letI := monoidalDqc X h08F5
  letI := tensorCommShift₂ X
  Functor.CommShift₂.ofPostcompInt (tensorQcCompιIso h08F5)

/-- The shift structure of `A ⊗^L -` on `D_qc(X)` read off `tensorQcCommShift₂` is that of
`QuasiPerfectRest.tensorQc_commShift`. -/
theorem tensorQcCommShift₂_commShiftObj (A : (Dqc X).FullSubcategory) :
    (tensorQcCommShift₂ h08F5).commShiftObj A = tensorQc_commShift h08F5 A :=
  rfl

/-- The shift structure of `- ⊗^L B` on `D_qc(X)` read off `tensorQcCommShift₂` is that of
`QuasiPerfectRest.tensorQcRight_commShift`. -/
theorem tensorQcCommShift₂_commShiftFlipObj (B' : (Dqc X).FullSubcategory) :
    (tensorQcCommShift₂ h08F5).commShiftFlipObj B' = tensorQcRight_commShift h08F5 B' :=
  rfl

end Dqc

/-! ### Lemma 2.13, "closed `Δ`-category" -/

variable (h08F5 : Tag08F5Input B S hS) (h06 : Tag06UQInput B S hS) (h0CR4 : Tag0CR4Input B S hS)

include h0CR4 in
/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), "closed `Δ`-category": for a quasi-compact
quasi-separated algebraic space `X` (`X ∈ Sp`), `D_qc(X)` is a closed `Δ`-category in the sense of
Lipman (3.6.7)(c) and Definition 3.5.1, with product `⊗^L` and internal Hom `𝐑𝓗om(E, -)`:
* it is a triangulated category (Stacks 06UQ, the instance `Dqc_isTriangulated`);
* it is symmetric monoidal with product `⊗^L` (`monoidalDqc`, `symmetricDqc`; Stacks 0FPT, 08F5);
* `⊗^L` is a `Δ`-functor of two variables (Lipman (2.4.3)): it commutes with the shifts in both
  variables with the sign `(-1) ^ (p * q)` (`tensorQcCommShift₂`), and `A ⊗^L -` and `- ⊗^L B`
  are triangulated;
* it is closed: `- ⊗^L E` has the right adjoint `𝐑𝓗om(E, -)` of Lemma 2.11
  (`monoidalClosedDqcOfQcqs`). -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(closed Δ-category)"]
theorem closedDeltaCategory_dqc {hZ : B.Contains (⊤_ Scheme.{u})} (X : Sp B S hS hZ) :
    letI := Dqc_isTriangulated h06 X.obj
    letI := monoidalDqc X.obj h08F5
    letI := tensorQcCommShift₂ h08F5 (X := X.obj)
    Nonempty (SymmetricCategory (Dqc X.obj).FullSubcategory) ∧
      (∀ A, ((curriedTensor (Dqc X.obj).FullSubcategory).obj A).IsTriangulated) ∧
      (∀ B', ((curriedTensor (Dqc X.obj).FullSubcategory).flip.obj B').IsTriangulated) ∧
      Nonempty (MonoidalClosed (Dqc X.obj).FullSubcategory) :=
  letI := Dqc_isTriangulated h06 X.obj
  ⟨⟨symmetricDqc X.obj h08F5⟩, fun A ↦ tensorQc_isTriangulated h08F5 A,
    fun B' ↦ tensorQcRight_isTriangulated h08F5 B',
    ⟨monoidalClosedDqcOfQcqs h08F5 h0CR4 hZ X.obj X.property.1 X.property.2⟩⟩

end RelativeFM.Spaces.Mates
