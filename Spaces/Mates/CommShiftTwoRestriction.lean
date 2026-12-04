/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Center.NegOnePow
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import StacksFrontier.CategoryTheory.Shift.DetectingCommShift

/-!
# Bifunctors commuting with the shifts, along a fully faithful functor

Let `ι : C ⥤ D` be a fully faithful additive functor between preadditive categories with shifts by
`ℤ`, commuting with the shifts.  A bifunctor `G : C ⥤ C ⥤ C` whose composite with `ι` is
isomorphic to a bifunctor `H : C ⥤ C ⥤ D` commuting with the shifts in both variables
(`Functor.CommShift₂Int`, with the sign `(-1) ^ (p * q)`) commutes with the shifts in both
variables, with the same sign (`Functor.CommShift₂.ofPostcompInt`).

This is how a `Δ`-functor of two variables restricts to a full triangulated subcategory closed
under it (Lipman, *Notes on derived functors and Grothendieck duality*, (2.4.3)); it is used for
`⊗^L` on `D_qc(X)` (`Spaces/Mates/DeltaMonoidal.lean`).

## Main definitions

* `RelativeFM.Functor.CommShift₂.ofPostcompInt`: the structure on `G`; the shift structures
  of `G.obj X` and `G.flip.obj Y` are those transported along `e` (`Functor.CommShift.ofComp`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor Category

namespace RelativeFM.Functor.CommShift₂

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  {ι : C ⥤ D} [ι.Full] [ι.Faithful] [ι.Additive] [ι.CommShift ℤ]
  {G : C ⥤ C ⥤ C} {H : C ⥤ C ⥤ D} [H.CommShift₂Int]
  (e : G ⋙ (whiskeringRight C C D).obj ι ≅ H)

/-- The component `G.obj X ⋙ ι ≅ H.obj X` of `e`. -/
abbrev postcompObjIso (X : C) : G.obj X ⋙ ι ≅ H.obj X := e.app X

/-- The isomorphism `G.flip.obj Y ⋙ ι ≅ H.flip.obj Y` given by the components of `e`. -/
@[simps!]
def postcompFlipIso (Y : C) : G.flip.obj Y ⋙ ι ≅ H.flip.obj Y :=
  NatIso.ofComponents (fun X ↦ (e.app X).app Y) fun f ↦ congr_app (e.hom.naturality f) Y

/-- **A bifunctor whose composite with a fully faithful shift-compatible functor commutes with
the shifts in both variables does so itself**: for `e : G ⋙ ι ≅ H` with `H` a
`Functor.CommShift₂Int` bifunctor, the shift structures of `G.obj X` and `G.flip.obj Y` are those
transported along `e` (`Functor.CommShift.ofComp`), and the sign condition of `H` reflects
to `G`. -/
@[instance_reducible]
def ofPostcompInt : G.CommShift₂Int where
  commShiftObj X := CommShift.ofComp (postcompObjIso e X) ℤ
  commShift_map {X X'} f := by
    let := CommShift.ofComp (postcompObjIso e X) ℤ
    let := CommShift.ofComp (postcompObjIso e X') ℤ
    have := CommShift.ofComp_compatibility (postcompObjIso e X) ℤ
    have := CommShift.ofComp_compatibility (postcompObjIso e X') ℤ
    refine NatTrans.commShift_of_whiskerRight _ ι
      (NatTrans.commShift_of_eq_conj (postcompObjIso e X) (postcompObjIso e X') (H.map f) ?_)
    ext Y
    simp
  commShiftFlipObj Y := CommShift.ofComp (postcompFlipIso e Y) ℤ
  commShift_flip_map {Y Y'} g := by
    let := CommShift.ofComp (postcompFlipIso e Y) ℤ
    let := CommShift.ofComp (postcompFlipIso e Y') ℤ
    have := CommShift.ofComp_compatibility (postcompFlipIso e Y) ℤ
    have := CommShift.ofComp_compatibility (postcompFlipIso e Y') ℤ
    refine NatTrans.commShift_of_whiskerRight _ ι
      (NatTrans.commShift_of_eq_conj (postcompFlipIso e Y) (postcompFlipIso e Y') (H.flip.map g) ?_)
    ext X
    simp
  comm X Y m n := by
    let := CommShift.ofComp (postcompObjIso e (X⟦m⟧)) ℤ
    let := CommShift.ofComp (postcompObjIso e X) ℤ
    let := CommShift.ofComp (postcompFlipIso e Y) ℤ
    let := CommShift.ofComp (postcompFlipIso e (Y⟦n⟧)) ℤ
    apply ι.map_injective
    have h := H.commShift₂_comm .int X Y m n
    have h₁ : ι.map (((G.obj (X⟦m⟧)).commShiftIso n).hom.app Y) = _ :=
      CommShift.OfComp.map_iso_hom_app (postcompObjIso e (X⟦m⟧)) n Y
    have h₂ : ι.map (((G.obj X).commShiftIso n).hom.app Y) = _ :=
      CommShift.OfComp.map_iso_hom_app (postcompObjIso e X) n Y
    have h₃ : ι.map (((G.flip.obj Y).commShiftIso m).hom.app X) = _ :=
      CommShift.OfComp.map_iso_hom_app (postcompFlipIso e Y) m X
    have h₄ : ι.map (((G.flip.obj (Y⟦n⟧)).commShiftIso m).hom.app X) = _ :=
      CommShift.OfComp.map_iso_hom_app (postcompFlipIso e (Y⟦n⟧)) m X
    have hs : ∀ {A B : C} (f : A ⟶ B) (k : ℤ), ι.map (f⟦k⟧') =
        (ι.commShiftIso k).hom.app A ≫ (ι.map f)⟦k⟧' ≫ (ι.commShiftIso k).inv.app B := by
      intro A B f k
      rw [← CategoryTheory.Functor.commShiftIso_hom_naturality_assoc]
      simp
    have hcC : ∀ (Z : C), (shiftComm Z m n).inv = (shiftFunctorComm C n m).hom.app Z := fun Z => by
      simp only [shiftComm, Iso.app_inv]
      rw [← Iso.symm_hom, shiftFunctorComm_symm]
    have hcD : ∀ (Z : D), (shiftComm Z m n).inv = (shiftFunctorComm D n m).hom.app Z := fun Z => by
      simp only [shiftComm, Iso.app_inv]
      rw [← Iso.symm_hom, shiftFunctorComm_symm]
    rw [hcD] at h
    rw [hcC, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      ι.map_shiftFunctorComm_hom_app]
    simp only [CategoryTheory.Functor.map_comp, h₁, h₂, h₃, h₄, hs, postcompObjIso,
      postcompFlipIso_hom_app, postcompFlipIso_inv_app, CatCenter.app_neg_one_zpow,
      CommShift₂Setup.int_ε, Units.smul_def, CategoryTheory.Functor.map_zsmul,
      CategoryTheory.Functor.map_id, Category.assoc, Iso.app_hom, Iso.app_inv,
      CategoryTheory.Functor.comp_obj, Iso.inv_hom_id_app_assoc,
      CategoryTheory.Functor.flip_obj_obj] at h ⊢
    have hee : ∀ (Z W : C), (e.inv.app Z).app W ≫ (e.hom.app Z).app W = 𝟙 _ := fun Z W => by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app,
        NatTrans.id_app]
    have hee' : ∀ (F : D ⥤ D) (Z W : C) {T : D} (g : F.obj ((H.obj Z).obj W) ⟶ T),
        F.map ((e.inv.app Z).app W) ≫ F.map ((e.hom.app Z).app W) ≫ g = g := fun F Z W T g => by
      rw [← F.map_comp_assoc, hee, F.map_id, Category.id_comp]
    have hI : ∀ (F : D ⥤ D) {P Q : C ⥤ D} (i : P ≅ Q) (A : C) {T : D} (g : F.obj (Q.obj A) ⟶ T),
        F.map (i.inv.app A) ≫ F.map (i.hom.app A) ≫ g = g := fun F P Q i A T g => by
      rw [← F.map_comp_assoc, Iso.inv_hom_id_app, F.map_id, Category.id_comp]
    have hnat : ∀ {A B : D} (f : A ⟶ B) {T : D} (g : _ ⟶ T),
        (shiftFunctor D m).map ((shiftFunctor D n).map f) ≫ (shiftFunctorComm D n m).hom.app B ≫ g =
          (shiftFunctorComm D n m).hom.app A ≫ (shiftFunctor D n).map ((shiftFunctor D m).map f) ≫
            g := fun f T g => by
      simpa using (shiftFunctorComm D n m).hom.naturality_assoc f g
    simp only [hee', hI, reassoc_of% h, hnat,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.id_comp, Category.comp_id]

end RelativeFM.Functor.CommShift₂
