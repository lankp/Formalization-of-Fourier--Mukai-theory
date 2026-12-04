/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Points.Residual
import Spaces.Points.ClosedPoints
import Spaces.Dbcoh.Reflecting
import StacksFrontier.AlgebraicGeometry.Spaces.FlatFieldCover
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Cancellation

/-!
# Two representatives of one point

Used in GL26 §10 and §12 (proofs of Theorem 10.13, `thm:descent_ascent`, (4) ⇒ (3), and of
Lemma 12.2, `lem:independence_for_rep_with_ff_or_eq`): "there exist a field `ℓ` and a commutative
diagram" `Spec ℓ ⟶ Spec k`, `Spec ℓ ⟶ Spec k'` over two representatives of one point, whose
arrows are affine and faithfully flat.

## Main results

* `exists_common_representative`: two representatives of one point are dominated by a third
  (Stacks 03BT);
* `isQuasiAffineHom_fieldMap`, `isFlatHom_fieldMap`, `isSurjective_fieldMap`: a morphism
  `Spec ℓ ⟶ Spec k` of field spectra over `X` is quasi-affine (Stacks 09TF), flat and surjective.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Points

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {X : AlgebraicSpaces B S hS}

/-- The morphism `Spec ℓ ⟶ Spec k` of algebraic spaces given by a morphism of the site between
the objects of two representatives. -/
abbrev fieldMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) : r.space ⟶ x.space :=
  ObjectProperty.homMk (yoneda.map a)

/-- **Two representatives of one point are dominated by a third** (Stacks 03BT): if
`t : Spec k ⟶ X` and `h : Spec k' ⟶ X` represent the same point, there are a field `ℓ` and
`b : Spec ℓ ⟶ Spec k`, `a : Spec ℓ ⟶ Spec k'` with `t ∘ b = h ∘ a`. -/
theorem exists_common_representative (x y : Representative X) (h : x.point = y.point) :
    ∃ (r : Representative X) (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1)
      (b : r.siteObject B S hS X.1 ⟶ y.siteObject B S hS X.1),
      fieldMap a ≫ x.hom = r.hom ∧ fieldMap b ≫ y.hom = r.hom := by
  obtain ⟨r, ⟨a, ha⟩, ⟨b, hb⟩⟩ := (FieldValuedPoint.class_eq_class_iff B S hS X.1 x y).1 h
  refine ⟨r, a, b, ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩
  · change yoneda.map a ≫ yonedaEquiv.symm x.value = yonedaEquiv.symm r.value
    rw [← ha]
    exact (yonedaEquiv_symm_map a.op x.value).symm
  · change yoneda.map b ≫ yonedaEquiv.symm y.value = yonedaEquiv.symm r.value
    rw [← hb]
    exact (yonedaEquiv_symm_map b.op y.value).symm

variable (hZ : B.Contains (⊤_ Scheme.{u}))

include hZ in
/-- A morphism `Spec ℓ ⟶ Spec k` of field spectra is quasi-affine: it is a representative of a
point of the quasi-separated space `Spec k`, hence affine (Stacks 09TF,
`Representative.isQuasiAffineHom_hom`). -/
theorem isQuasiAffineHom_fieldMap (hqs : Supported.AffineQuasiSeparatedInput B S hS)
    {x r : Representative X} (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) :
    IsQuasiAffineHom (fieldMap a) := by
  have h := Representative.isQuasiAffineHom_hom (isNoetherianSpace_space hqs hZ x).2.1
    (ofHom (hk := r.contained) (σ := r.toBase) (fieldMap a))
  rwa [hom_ofHom] at h

/-- A morphism `Spec ℓ ⟶ Spec k` of field spectra is flat (every module over a field is
flat). -/
theorem isFlatHom_fieldMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) : IsFlatHom (fieldMap a) :=
  isFlat_yoneda_map B S hS a
    (flat_of_isField_stalk _ fun _ => isField_stalk_Spec_field x.carrier _)

/-- A morphism `Spec ℓ ⟶ Spec k` of field spectra is surjective on points. -/
theorem isSurjective_fieldMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) :
    IsSurjective B S hS (fieldMap a).hom :=
  ptsMap_fieldSpace_surjective (fieldMap a)

end RelativeFM.Spaces.Points
