/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WeakApprox.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import FourierMukai.Tags.Attribute

/-!
# Lemma 3.1(1): `⟨H⟩^[a,b]` and its closure properties

Lemma 3.1(1) of

  P. Lank, B. Pauwels, *Gluing weak approximability along recollements*:
`⟨H⟩^[a,b] = smd(Coprod(H[a,b]))` is the smallest strictly full subcategory of `T`
containing `H[a,b]` and closed under small coproducts, extensions and direct
summands.

Two pieces of Mathlib infrastructure are proved here on the way, and are reusable
independently of the paper:

* the retract closure of a class closed under `Discrete J`-colimits is closed under
  them (`ObjectProperty.retractClosure.IsClosedUnderColimitsOfShape`);
* the retract closure of a class closed under extensions is closed under
  extensions (`ObjectProperty.retractClosure_isTriangulatedClosed₂`).

The six items of the lemma are stated for the `envelope` of `WeakApprox/Basic.lean`.

## Main results

* `RelativeWeakApprox.envelope_isClosedUnderColimitsOfShape_discrete`: Lemma 3.1(1) , coproduct
  part.
* `RelativeWeakApprox.envelope_isTriangulatedClosed₂`: Lemma 3.1(1) , extension part.
* `RelativeWeakApprox.envelope_isStableUnderRetracts`: Lemma 3.1(1) , direct-summand part.
* `RelativeWeakApprox.envelope_isClosedUnderIsomorphisms`: Lemma 3.1(1): the envelope is strictly
  full.
* `RelativeWeakApprox.shiftInterval_le_envelope`: Lemma 3.1(1): the envelope contains `H[a,b]`.
* `RelativeWeakApprox.envelope_le_of_shiftInterval_le`: Lemma 3.1(1) , minimality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

section

universe u v w

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C]

/-- The coproduct of a family of retracts of objects satisfying `P` is a
retract of the coproduct of those objects. -/
lemma prop_coproduct_retractClosure (P : ObjectProperty C) {J : Type w}
    (F : J → C) [HasCoproduct F] [HasCoproducts.{w} C]
    [P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hF : ∀ j, P.retractClosure (F j)) : P.retractClosure (∐ F) := by
  choose G hG hr using hF
  let r (j : J) : Retract (F j) (G j) := (hr j).some
  let i : (∐ F) ⟶ (∐ G) := Sigma.desc fun j => (r j).i ≫ Sigma.ι G j
  let s : (∐ G) ⟶ (∐ F) := Sigma.desc fun j => (r j).r ≫ Sigma.ι F j
  refine ⟨∐ G, P.prop_colimit (Discrete.functor G) (fun j => hG j.as), ⟨i, s, ?_⟩⟩
  apply Sigma.hom_ext
  intro j
  simp [i, s, Category.assoc]

/-- Retract closure preserves closure under coproducts indexed by `Discrete J`. -/
lemma prop_colimit_retractClosure (P : ObjectProperty C) {J : Type w}
    [HasCoproducts.{w} C] (F : Discrete J ⥤ C) [HasColimit F]
    [P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hF : ∀ j, P.retractClosure (F.obj j)) : P.retractClosure (colimit F) := by
  let f : J → C := fun j => F.obj ⟨j⟩
  have hf : ∀ j, P.retractClosure (f j) := fun j => hF ⟨j⟩
  exact P.retractClosure.prop_of_iso (HasColimit.isoOfNatIso Discrete.natIsoFunctor).symm
    (prop_coproduct_retractClosure P f hf)

instance (P : ObjectProperty C) (J : Type w) [HasCoproducts.{w} C]
    [P.IsClosedUnderColimitsOfShape (Discrete J)] :
    P.retractClosure.IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨hX⟩
    let := hX.hasColimit
    exact P.retractClosure.prop_of_iso
      ((colimit.isColimit hX.diag).coconePointUniqueUpToIso hX.isColimit)
      (prop_colimit_retractClosure P hX.diag hX.prop_diag_obj)

end CategoryTheory.ObjectProperty

end

namespace RelativeWeakApprox

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

variable {C : Type u} [Category.{v} C]


section RetractClosure

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Retract closure preserves closure under extensions in a pretriangulated category. -/
instance retractClosure_isTriangulatedClosed₂ (P : ObjectProperty C)
    [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms] :
    P.retractClosure.IsTriangulatedClosed₂ := by
  apply ObjectProperty.IsTriangulatedClosed₂.mk'
  intro T hT h₁ h₃
  have hE : ObjectProperty.extensionProduct P.retractClosure P.retractClosure T.obj₂ :=
    ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, h₁, h₃⟩
  have hR : (ObjectProperty.extensionProduct P P).retractClosure T.obj₂ :=
    ObjectProperty.extensionProduct_retractClosure_retractClosure_le P P T.obj₂ hE
  have hPP : ObjectProperty.extensionProduct P P ≤ P :=
    ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ (le_refl P) (le_refl P)
  exact ObjectProperty.monotone_retractClosure hPP T.obj₂ hR

end RetractClosure

section Envelope

variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)** (`lem:closures1`), coproduct part. -/
@[paper LP26 "lem:closures1" "(coproducts)"]
theorem envelope_isClosedUnderColimitsOfShape_discrete [HasCoproducts.{v} C] (J : Type v) :
    (envelope H a b).IsClosedUnderColimitsOfShape (Discrete J) := by
  unfold envelope
  infer_instance

/-- **Lemma 3.1(1)** (`lem:closures1`), extension part. -/
@[paper LP26 "lem:closures1" "(extensions)"]
theorem envelope_isTriangulatedClosed₂ : (envelope H a b).IsTriangulatedClosed₂ := by
  unfold envelope
  infer_instance

/-- **Lemma 3.1(1)** (`lem:closures1`), direct-summand part. -/
@[paper LP26 "lem:closures1" "(direct summands)"]
theorem envelope_isStableUnderRetracts : (envelope H a b).IsStableUnderRetracts := by
  unfold envelope
  infer_instance

/-- **Lemma 3.1(1)** (`lem:closures1`): the envelope is strictly full. -/
@[paper LP26 "lem:closures1" "(strictly full)"]
theorem envelope_isClosedUnderIsomorphisms : (envelope H a b).IsClosedUnderIsomorphisms := by
  unfold envelope
  infer_instance

/-- **Lemma 3.1(1)** (`lem:closures1`): the envelope contains `H[a,b]`. -/
@[paper LP26 "lem:closures1" "(contains H[a,b])"]
theorem shiftInterval_le_envelope : shiftInterval H a b ≤ envelope H a b := fun X hX =>
  ObjectProperty.le_retractClosure _ X (Coprod.of_mem X hX)

/-- **Lemma 3.1(1)** (`lem:closures1`), minimality. -/
@[paper LP26 "lem:closures1" "(smallest)"]
theorem envelope_le_of_shiftInterval_le {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [∀ (J : Type v), Q.IsClosedUnderColimitsOfShape (Discrete J)]
    [Q.IsTriangulatedClosed₂] [Q.IsStableUnderRetracts]
    (hQ : shiftInterval H a b ≤ Q) : envelope H a b ≤ Q := by
  rw [envelope, ObjectProperty.retractClosure_le_iff]
  exact Coprod.le hQ

end Envelope

end RelativeWeakApprox
