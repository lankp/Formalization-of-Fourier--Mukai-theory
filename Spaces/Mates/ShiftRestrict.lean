/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Restriction to full subcategories stable under the shift, and commutation with shifts

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`), the `Δ` part on `D_qc`: the categorical step from
`D(𝒪)` to the full subcategories `D_qc`.  Mathlib only; nothing is assumed.

For full subcategories `P.FullSubcategory` given by object properties stable under the shift
(`ObjectProperty.IsStableUnderShift`), Mathlib gives the shift on `P.FullSubcategory`, the
commutation of `P.ι` with the shifts, and the commutation of a lift `P.lift F hF` with the shifts
when `F` commutes with them (`ObjectProperty.commShiftLift`).  This file adds: a natural
transformation between (composites of) lifted functors whose components are those of a natural
transformation `τ` of the ambient functors commutes with the shifts if `τ` does.

* `commShift_res_to_comp`: for `τ : K ⟶ G ⋙ F` (the shape of `d_{f,g}`, `c_{f,g}`);
* `commShift_res_to_id`: for `τ : K ⟶ 𝟭` (the shape of the unit isomorphisms of the
  pseudofunctors);
* `commShift_res_unit`: for `τ : 𝟭 ⟶ G ⋙ F` (the shape of the unit of an adjunction).

## Non-vacuity

The hypotheses are type classes of Mathlib and equations between components; they are used at
instances in `Spaces/Mates/DeltaQc.lean` (`D_qc ⊆ D(𝒪)` for algebraic spaces).
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Category

namespace RelativeFM.Spaces.Mates

variable {A₁ A₂ A₃ : Type*} [Category A₁] [Category A₂] [Category A₃]
  {M : Type*} [AddMonoid M] [HasShift A₁ M] [HasShift A₂ M] [HasShift A₃ M]
  (P₁ : ObjectProperty A₁) (P₂ : ObjectProperty A₂) (P₃ : ObjectProperty A₃)
  [P₁.IsStableUnderShift M] [P₂.IsStableUnderShift M] [P₃.IsStableUnderShift M]

section Comp

variable {G : A₃ ⥤ A₂} {F : A₂ ⥤ A₁} [G.CommShift M] [F.CommShift M]
  (hG : ∀ E : P₃.FullSubcategory, P₂ ((P₃.ι ⋙ G).obj E))
  (hF : ∀ E : P₂.FullSubcategory, P₁ ((P₂.ι ⋙ F).obj E))

/-- The composite of two lifted functors, followed by the inclusion, is the composite of the
ambient functors preceded by the inclusion (all components are identities). -/
def liftCompLiftιIso :
    (P₂.lift (P₃.ι ⋙ G) hG ⋙ P₁.lift (P₂.ι ⋙ F) hF) ⋙ P₁.ι ≅ P₃.ι ⋙ G ⋙ F :=
  associator _ _ _ ≪≫ isoWhiskerLeft _ (P₁.liftCompιIso (P₂.ι ⋙ F) hF) ≪≫
    (associator _ _ _).symm ≪≫ isoWhiskerRight (P₂.liftCompιIso (P₃.ι ⋙ G) hG) F ≪≫
    associator _ _ _

@[simp]
lemma liftCompLiftιIso_hom_app (E : P₃.FullSubcategory) :
    (liftCompLiftιIso P₁ P₂ P₃ hG hF).hom.app E = 𝟙 _ := by
  simp [liftCompLiftιIso, ObjectProperty.liftCompιIso]

@[simp]
lemma liftCompLiftιIso_inv_app (E : P₃.FullSubcategory) :
    (liftCompLiftιIso P₁ P₂ P₃ hG hF).inv.app E = 𝟙 _ := by
  simp [liftCompLiftιIso, ObjectProperty.liftCompιIso]

instance commShift_liftCompLiftιIso_hom :
    NatTrans.CommShift (liftCompLiftιIso P₁ P₂ P₃ hG hF).hom M := by
  dsimp only [liftCompLiftιIso, Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    Iso.symm_hom]
  infer_instance

/-- A natural transformation `K' ⟶ G' ⋙ F'` of lifted functors whose components are those of
`τ : K ⟶ G ⋙ F` commutes with the shifts if `τ` does. -/
theorem commShift_res_to_comp {K : A₃ ⥤ A₁} [K.CommShift M]
    (hK : ∀ E : P₃.FullSubcategory, P₁ ((P₃.ι ⋙ K).obj E))
    (τ : K ⟶ G ⋙ F) [NatTrans.CommShift τ M]
    (τ' : P₁.lift (P₃.ι ⋙ K) hK ⟶ P₂.lift (P₃.ι ⋙ G) hG ⋙ P₁.lift (P₂.ι ⋙ F) hF)
    (h : ∀ E, (τ'.app E).hom = τ.app E.obj) : NatTrans.CommShift τ' M := by
  have e : whiskerRight τ' P₁.ι =
      (P₁.liftCompιIso (P₃.ι ⋙ K) hK).hom ≫ whiskerLeft P₃.ι τ ≫
        (liftCompLiftιIso P₁ P₂ P₃ hG hF).inv := by
    ext E
    simp [h, ObjectProperty.liftCompιIso]
  exact NatTrans.CommShift.of_comp_faithful P₁.ι (by rw [e]; infer_instance)

end Comp

section Id

variable {K : A₁ ⥤ A₁} [K.CommShift M]
  (hK : ∀ E : P₁.FullSubcategory, P₁ ((P₁.ι ⋙ K).obj E))

/-- A natural transformation `K' ⟶ 𝟭` from a lifted endofunctor whose components are those of
`τ : K ⟶ 𝟭` commutes with the shifts if `τ` does. -/
theorem commShift_res_to_id (τ : K ⟶ 𝟭 A₁) [NatTrans.CommShift τ M]
    (τ' : P₁.lift (P₁.ι ⋙ K) hK ⟶ 𝟭 P₁.FullSubcategory)
    (h : ∀ E, (τ'.app E).hom = τ.app E.obj) : NatTrans.CommShift τ' M := by
  have e : whiskerRight τ' P₁.ι =
      (P₁.liftCompιIso (P₁.ι ⋙ K) hK).hom ≫ whiskerLeft P₁.ι τ ≫
        (rightUnitor P₁.ι).hom ≫ (leftUnitor P₁.ι).inv := by
    ext E
    simp [h, ObjectProperty.liftCompιIso]
  exact NatTrans.CommShift.of_comp_faithful P₁.ι (by rw [e]; infer_instance)

end Id

section Unit

variable {G : A₁ ⥤ A₂} {F : A₂ ⥤ A₁} [G.CommShift M] [F.CommShift M]
  (hG : ∀ E : P₁.FullSubcategory, P₂ ((P₁.ι ⋙ G).obj E))
  (hF : ∀ E : P₂.FullSubcategory, P₁ ((P₂.ι ⋙ F).obj E))

/-- A natural transformation `𝟭 ⟶ G' ⋙ F'` to a composite of lifted functors whose components
are those of `τ : 𝟭 ⟶ G ⋙ F` commutes with the shifts if `τ` does. -/
theorem commShift_res_unit (τ : 𝟭 A₁ ⟶ G ⋙ F) [NatTrans.CommShift τ M]
    (τ' : 𝟭 P₁.FullSubcategory ⟶ P₂.lift (P₁.ι ⋙ G) hG ⋙ P₁.lift (P₂.ι ⋙ F) hF)
    (h : ∀ E, (τ'.app E).hom = τ.app E.obj) : NatTrans.CommShift τ' M := by
  have e : whiskerRight τ' P₁.ι =
      (leftUnitor P₁.ι).hom ≫ (rightUnitor P₁.ι).inv ≫ whiskerLeft P₁.ι τ ≫
        (liftCompLiftιIso P₁ P₂ P₁ hG hF).inv := by
    ext E
    simp [h]
  exact NatTrans.CommShift.of_comp_faithful P₁.ι (by rw [e]; infer_instance)

end Unit

end RelativeFM.Spaces.Mates
