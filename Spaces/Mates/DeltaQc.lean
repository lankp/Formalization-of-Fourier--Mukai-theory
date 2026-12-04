/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.Delta
import Spaces.Mates.ShiftRestrict

/-!
# Lemma 2.13, `Δ`, on `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), **Lemma
2.13** (`lem:spacey_Lipman_Hashimoto`): on the category `Sp` of quasi-compact quasi-separated
algebraic spaces, `(^*, _*)` on `D_qc` is an adjoint pair of monoidal `Δ`-pseudofunctors.  This file
proves the `Δ` part for the adjoint pair of pseudofunctors `dqcPullPushData`
(`Spaces/Mates/Qcqs.lean`), on `D_qc`.

## Results

`D_qc(X) ⊆ D(𝒪_X)` is a triangulated subcategory (Stacks 06UQ, `Spaces.Tag06UQInput`), so `D_qc(X)`
(Mathlib's `ObjectProperty.FullSubcategory`) carries the shift and the triangulated structure of a
triangulated subcategory, and the restrictions of `Lf^*`, `Rf_*` commute with the shifts
(`ObjectProperty.commShiftLift`).  For morphisms `f : X ⟶ Y`, `g : Y ⟶ Z` of `Sp`, with
`R := dqcRestriction hZ h08F4 h08FA` (so that `R.pull f`, `R.push f`, `R.adj f`, `R.pullComp f g`,
`R.pullId X`, `(dqc …).pushComp f g`, `(dqc …).pushId X` are the fields of `dqcPullPushData`, by
`dqcPullPushData_fields_eq`):

* `dqcRestriction_pull_isTriangulated`, `dqcRestriction_push_isTriangulated`: `Lf^*` and `Rf_*` on
  `D_qc` are triangulated functors;
* `dqcRestriction_adj_commShift`: the adjunction `Lf^* ⊣ Rf_*` on `D_qc` is compatible with the
  shifts (its unit and counit are morphisms of `Δ`-functors);
* `dqcRestriction_pullComp_hom_commShift`, `dqcRestriction_pullId_hom_commShift`: `d_{f,g}` (Stacks
  0D6D) and `L(𝟙)^* ≅ 𝟭` on `D_qc` commute with the shifts;
* `dqc_pushComp_hom_commShift`, `dqc_pushId_hom_commShift`: `c_{f,g}` (Stacks 0D6E) and
  `R(𝟙)_* ≅ 𝟭` on `D_qc` commute with the shifts.

Together with `dqcPullPushData` this is: `(^*, _*)` is an adjoint pair of `Δ`-pseudofunctors on `Sp`
with values the `Δ`-categories `D_qc(X)`.  **Not rendered**: the monoidal part of the lemma (see
`Spaces/Mates/Qcqs.lean`).

The statements are written with the functors `R.pull f`, `R.push f` (rather than
`(dqcPullPushData …).pull f`, which is the same functor by definition) because Lean finds the shift
structures on the former by instance search.

## Proof

`DeltaRes`: for any restriction `R` of the pullback pseudofunctor of algebraic spaces to
subcategories stable under the shift, the restricted structure isomorphisms and the restricted
unit have the components of those on `D(𝒪)`, which commute with the shifts
(`Spaces/Mates/Delta.lean`, `delta_adj`); so they commute with the shifts
(`Spaces/Mates/ShiftRestrict.lean`).  The restricted `c_{f,g}` is the conjugate of the restricted
`d_{f,g}` (`commShift_conjugateEquiv`).

## Assumptions

`Spaces.Tag08F4Input`, `Spaces.Tag08FAInput` (as for `dqcPullPushData`) and `Spaces.Tag06UQInput`
(Stacks 06UQ): AxiomMath theorems (`Spaces/AxiomMathInputs.lean`).  Nothing else.

## Non-vacuity

The only hypotheses are the three tagged inputs.  `Sp hZ` is inhabited over an affine, locally
Noetherian base (`Spaces/Mates/NonVacuity.lean`, `nonempty_sp`), and the statements apply to
`f = g = 𝟙`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.Mates

/- `pullPseudofunctor` is a `def` (see its docstring); the proofs of this file read its components
through instance search, so it is reducible here. -/
set_option allowUnsafeReducibility true in
attribute [local reducible] RelativeFM.Spaces.BaseChange.pullPseudofunctor

open RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Restrictions of the pullback pseudofunctor to subcategories stable under the shift -/

namespace DeltaRes

variable {W : ObjectProperty (AlgebraicSpaces B S hS)}
  (R : (pullPseudofunctor B S hS).Restriction W)
  [∀ X : AlgebraicSpaces B S hS, (R.prop X).IsStableUnderShift ℤ]
  {X Y Z : W.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The restriction of `d_{f,g}` commutes with the shifts. -/
theorem pullComp : NatTrans.CommShift (R.pullComp f g).hom ℤ := by
  have := delta_pullComp f.hom g.hom
  exact commShift_res_to_comp (R.prop X.obj) (R.prop Y.obj) (R.prop Z.obj) _ _ _
    (BaseChange.pullComp B S hS f.hom g.hom).hom _ fun _ => rfl

/-- The restriction of `L(𝟙)^* ≅ 𝟭` commutes with the shifts. -/
theorem pullId (X : W.FullSubcategory) : NatTrans.CommShift (R.pullId X).hom ℤ := by
  have := delta_pullId X.obj
  exact commShift_res_to_id (R.prop X.obj) _ ((canon B S hS).idIso X.obj).hom _ fun _ => rfl

/-- The restricted adjunction `Lf^* ⊣ Rf_*` is compatible with the shifts. -/
theorem adj : (R.adj f).CommShift ℤ := by
  have := delta_adj f.hom
  have : NatTrans.CommShift (pullPushAdj f.hom).unit ℤ := Adjunction.CommShift.commShift_unit
  exact Adjunction.CommShift.mk' _ _
    (commShift_res_unit (R.prop Y.obj) (R.prop X.obj) _ _ (pullPushAdj f.hom).unit _
      fun _ => rfl)

/-- The restriction of `c_{f,g}` (the conjugate of the restriction of `d_{f,g}`) commutes with
the shifts. -/
theorem pushComp :
    NatTrans.CommShift ((R.restrict.pushComp f g).hom : R.push (f ≫ g) ⟶ R.push f ⋙ R.push g)
      ℤ := by
  have := adj R f
  have := adj R g
  have := adj R (f ≫ g)
  have := pullComp R f g
  exact commShift_conjugateEquiv (R.adj (f ≫ g)) ((R.adj g).comp (R.adj f)) (R.pullComp f g).inv

/-- The restriction of `R(𝟙)_* ≅ 𝟭` commutes with the shifts. -/
theorem pushId (X : W.FullSubcategory) :
    NatTrans.CommShift ((R.restrict.pushId X).hom :
      R.push (𝟙 X) ⟶ 𝟭 (R.prop X.obj).FullSubcategory) ℤ := by
  have := adj R (𝟙 X)
  have := pullId R X
  exact commShift_conjugateEquiv (R.adj (𝟙 X)) Adjunction.id (R.pullId X).inv

end DeltaRes

namespace DeltaRes

variable {W : ObjectProperty (AlgebraicSpaces B S hS)}
  (R : (pullPseudofunctor B S hS).Restriction W)
  [∀ X : AlgebraicSpaces B S hS, (R.prop X).IsTriangulated]
  {X Y : W.FullSubcategory} (f : X ⟶ Y)

/-- The restriction of `Lf^*` to triangulated subcategories is a triangulated functor. -/
theorem pull_isTriangulated : (R.pull f).IsTriangulated := by
  have := delta_pull f.hom
  infer_instance

/-- The restriction of `Rf_*` to triangulated subcategories is a triangulated functor. -/
theorem push_isTriangulated : (R.push f).IsTriangulated := by
  have := delta_push f.hom
  infer_instance

end DeltaRes

/-! ### Lemma 2.13, `Δ`, on `D_qc` of quasi-compact quasi-separated algebraic spaces -/

variable (hZ : B.Contains (⊤_ Scheme.{u})) (h08F4 : Tag08F4Input B S hS)
  (h08FA : Tag08FAInput B S hS)

/-- `D_qc(X)` is a triangulated subcategory of `D(𝒪_X)` (Stacks 06UQ), in the spelling of the
restriction data `dqcRestriction`. -/
theorem dqcRestriction_isTriangulated (h06UQ : Tag06UQInput B S hS)
    (X : AlgebraicSpaces B S hS) :
    ((dqcRestriction hZ h08F4 h08FA).prop X).IsTriangulated :=
  Dqc_isTriangulated h06UQ X

section Dqc

variable (h06UQ : Tag06UQInput B S hS) {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `Lf^* : D_qc(Y) ⥤ D_qc(X)` is a
triangulated functor.  Inputs: Stacks 08F4, 08FA (1), 06UQ. -/
theorem dqcRestriction_pull_isTriangulated :
    haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
    ((dqcRestriction hZ h08F4 h08FA).pull f).IsTriangulated :=
  haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
  DeltaRes.pull_isTriangulated _ f

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `Rf_* : D_qc(X) ⥤ D_qc(Y)` is a
triangulated functor, for `f` a morphism of `Sp`.  Inputs: Stacks 08F4, 08FA (1), 06UQ. -/
theorem dqcRestriction_push_isTriangulated :
    haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
    ((dqcRestriction hZ h08F4 h08FA).push f).IsTriangulated :=
  haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
  DeltaRes.push_isTriangulated _ f

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: the adjunction `Lf^* ⊣ Rf_*` on `D_qc`
is compatible with the shifts.  Inputs: Stacks 08F4, 08FA (1), 06UQ. -/
theorem dqcRestriction_adj_commShift :
    haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
    ((dqcRestriction hZ h08F4 h08FA).adj f).CommShift ℤ :=
  haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
  DeltaRes.adj _ f

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `d_{f,g} : L(f ≫ g)^* ≅ Lf^* Lg^*`
(Stacks 0D6D) on `D_qc` is an isomorphism of `Δ`-functors.  Inputs: Stacks 08F4, 08FA (1),
06UQ. -/
theorem dqcRestriction_pullComp_hom_commShift :
    haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
    NatTrans.CommShift ((dqcRestriction hZ h08F4 h08FA).pullComp f g).hom ℤ :=
  haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
  DeltaRes.pullComp _ f g

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `L(𝟙)^* ≅ 𝟭` on `D_qc` is an isomorphism
of `Δ`-functors.  Inputs: Stacks 08F4, 08FA (1), 06UQ. -/
theorem dqcRestriction_pullId_hom_commShift (X : Sp B S hS hZ) :
    haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
    NatTrans.CommShift ((dqcRestriction hZ h08F4 h08FA).pullId X).hom ℤ :=
  haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
  DeltaRes.pullId _ X

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*`
(Stacks 0D6E) on `D_qc` is an isomorphism of `Δ`-functors.  Inputs: Stacks 08F4, 08FA (1),
06UQ. -/
theorem dqc_pushComp_hom_commShift :
    haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
    NatTrans.CommShift (((dqc hZ h08F4 h08FA).pushComp f g).hom :
      (dqcRestriction hZ h08F4 h08FA).push (f ≫ g) ⟶
        (dqcRestriction hZ h08F4 h08FA).push f ⋙ (dqcRestriction hZ h08F4 h08FA).push g) ℤ :=
  haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
  DeltaRes.pushComp _ f g

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `R(𝟙)_* ≅ 𝟭` on `D_qc` is an isomorphism
of `Δ`-functors.  Inputs: Stacks 08F4, 08FA (1), 06UQ. -/
theorem dqc_pushId_hom_commShift (X : Sp B S hS hZ) :
    haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
    NatTrans.CommShift (((dqc hZ h08F4 h08FA).pushId X).hom :
      (dqcRestriction hZ h08F4 h08FA).push (𝟙 X) ⟶ 𝟭 (Dqc X.obj).FullSubcategory) ℤ :=
  haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
  DeltaRes.pushId _ X

/-- The functors and transformations in the statements of this file are the fields of
`dqcPullPushData` (all equalities hold by definition). -/
theorem dqcPullPushData_fields_eq :
    (dqcPullPushData hZ h08F4 h08FA).pull f = (dqcRestriction hZ h08F4 h08FA).pull f ∧
    (dqcPullPushData hZ h08F4 h08FA).push f = (dqcRestriction hZ h08F4 h08FA).push f ∧
    (dqcPullPushData hZ h08F4 h08FA).adj f = (dqcRestriction hZ h08F4 h08FA).adj f ∧
    (dqcPullPushData hZ h08F4 h08FA).pullComp f g = (dqcRestriction hZ h08F4 h08FA).pullComp f g ∧
    (dqcPullPushData hZ h08F4 h08FA).pullId X = (dqcRestriction hZ h08F4 h08FA).pullId X ∧
    (dqcPullPushData hZ h08F4 h08FA).pushComp f g = (dqc hZ h08F4 h08FA).pushComp f g ∧
    (dqcPullPushData hZ h08F4 h08FA).pushId X = (dqc hZ h08F4 h08FA).pushId X :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Dqc

end RelativeFM.Spaces.Mates
