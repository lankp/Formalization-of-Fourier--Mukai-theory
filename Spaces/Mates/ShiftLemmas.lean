/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Natural transformations that commute with shifts: three criteria

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`), the `Δ` part: the categorical lemmas used in
`Spaces/Mates/Delta.lean` to show that the isomorphisms `d_{f,g}` (Stacks 0D6D) and `c_{f,g}`
(Stacks 0D6E) are morphisms of `Δ`-functors.  Mathlib only; nothing is assumed.

* `commShift_of_whiskerLeft_essSurj`: a natural transformation `τ : G₁ ⟶ G₂` commutes with the
  shifts as soon as its restriction `L ◁ τ` along an essentially surjective functor `L` that
  commutes with the shifts does.
* `commShift_of_isLeftDerivedFunctor`: the dual of Mathlib's
  `NatTrans.CommShift.of_isRightDerivedFunctor`.  If `LF₂` is a left derived functor of `F₂`
  with counit `α₂`, and `τ' : LF₁ ⟶ LF₂` lies over `τ : F₁ ⟶ F₂` (i.e.
  `L ◁ τ' ≫ α₂ = α₁ ≫ τ`), where `α₁`, `α₂`, `τ` commute with the shifts, then `τ'` commutes
  with the shifts.  The commutation isomorphisms of the functors are arbitrary: only the
  compatibility of `α₁`, `α₂` with them is used.
* `commShift_conjugateEquiv`: the conjugate (Mathlib's `conjugateEquiv`) of a natural
  transformation that commutes with the shifts, with respect to adjunctions that are compatible
  with the shifts (`Adjunction.CommShift`), commutes with the shifts.
* `commShift_mapHomotopyCategory`, `commShift_mapHomotopyCategoryCompIso`: the natural
  transformations induced on homotopy categories of cochain complexes commute with the shifts
  (Mathlib has the statements for categories of cochain complexes).

## Non-vacuity

The hypotheses are type classes of Mathlib, used at instances in `Spaces/Mates/Delta.lean`
(the derived pullbacks of algebraic spaces).
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Category

namespace RelativeFM.Spaces.Mates

section EssSurj

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] [HasShift E A]
  (L : C ⥤ D) [L.CommShift A] [L.EssSurj]
  {G₁ G₂ : D ⥤ E} [G₁.CommShift A] [G₂.CommShift A] (τ : G₁ ⟶ G₂)

/-- A natural transformation commutes with the shifts if its restriction along an essentially
surjective functor that commutes with the shifts does. -/
theorem commShift_of_whiskerLeft_essSurj [NatTrans.CommShift (whiskerLeft L τ) A] :
    NatTrans.CommShift τ A where
  shift_comm a := by
    have key : ∀ Y : C, (G₁.commShiftIso a).hom.app (L.obj Y) ≫ (τ.app (L.obj Y))⟦a⟧' =
        τ.app ((L.obj Y)⟦a⟧) ≫ (G₂.commShiftIso a).hom.app (L.obj Y) := by
      intro Y
      have h := NatTrans.shift_app_comm (whiskerLeft L τ) a Y
      simp only [Functor.commShiftIso_comp_hom_app, whiskerLeft_app, comp_obj, assoc] at h
      rw [← cancel_epi (G₁.map ((L.commShiftIso a).hom.app Y)), h]
      exact (τ.naturality_assoc ((L.commShiftIso a).hom.app Y) _).symm
    ext X
    let e := L.objObjPreimageIso X
    have n₁ := (G₁.commShiftIso a).hom.naturality e.hom
    have n₂ := (G₂.commShiftIso a).hom.naturality e.hom
    have n₃ := τ.naturality (e.hom⟦a⟧')
    have n₄ := τ.naturality e.hom
    simp only [comp_obj, Functor.comp_map] at n₁ n₂
    simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, comp_obj]
    rw [← cancel_epi (G₁.map (e.hom⟦a⟧')), reassoc_of% n₁, ← Functor.map_comp, n₄,
      Functor.map_comp, reassoc_of% (key _), reassoc_of% n₃, n₂]

end EssSurj

section LeftDerived

variable {C D H : Type*} [Category C] [Category D] [Category H]
  {LF₁ LF₂ : D ⥤ H} {F₁ F₂ : C ⥤ H} {L : C ⥤ D}
  (α₁ : L ⋙ LF₁ ⟶ F₁) (α₂ : L ⋙ LF₂ ⟶ F₂) (τ : F₁ ⟶ F₂)
  (W : MorphismProperty C) [L.IsLocalization W] [LF₂.IsLeftDerivedFunctor α₂ W]
  {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A] [HasShift H A]
  [L.CommShift A] [F₁.CommShift A] [F₂.CommShift A] [LF₁.CommShift A] [LF₂.CommShift A]
  [NatTrans.CommShift α₁ A] [NatTrans.CommShift α₂ A]

include W in
/-- The dual of Mathlib's `NatTrans.CommShift.of_isRightDerivedFunctor`: a natural
transformation `τ' : LF₁ ⟶ LF₂` into a left derived functor, lying over a natural
transformation `τ : F₁ ⟶ F₂` that commutes with the shifts, commutes with the shifts. -/
theorem commShift_of_isLeftDerivedFunctor [NatTrans.CommShift τ A] {τ' : LF₁ ⟶ LF₂}
    (h : whiskerLeft L τ' ≫ α₂ = α₁ ≫ τ) : NatTrans.CommShift τ' A where
  shift_comm a := by
    apply (LF₂ ⋙ shiftFunctor H a).leftDerived_ext
      ((associator _ _ _).inv ≫ whiskerRight α₂ (shiftFunctor H a)) W
    ext X
    have h₁ := NatTrans.shift_app_comm α₁ a X
    have h₂ := NatTrans.shift_app_comm α₂ a X
    have h₃ := NatTrans.shift_app_comm τ a X
    have hX := NatTrans.congr_app h X
    have hX' := NatTrans.congr_app h (X⟦a⟧)
    simp only [Functor.commShiftIso_comp_hom_app, comp_obj, assoc] at h₁ h₂
    simp only [NatTrans.comp_app, whiskerLeft_app, comp_obj] at hX hX'
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, comp_obj,
      associator_inv_app, id_comp, assoc]
    rw [← Functor.map_comp, hX, Functor.map_comp,
      ← cancel_epi (LF₁.map ((L.commShiftIso a).hom.app X)), reassoc_of% h₁, h₃,
      ← reassoc_of% hX', ← h₂]
    exact (τ'.naturality_assoc ((L.commShiftIso a).hom.app X) _).symm

include W in
/-- `commShift_of_isLeftDerivedFunctor`, with the compatibility of `τ` as an explicit hypothesis
placed after the factorisation (so that `τ` can be found by unification). -/
theorem commShift_of_isLeftDerivedFunctor' {τ : F₁ ⟶ F₂} {τ' : LF₁ ⟶ LF₂}
    (h : whiskerLeft L τ' ≫ α₂ = α₁ ≫ τ) (hτ : NatTrans.CommShift τ A) :
    NatTrans.CommShift τ' A :=
  commShift_of_isLeftDerivedFunctor α₁ α₂ τ W h

end LeftDerived

section CompCounit

variable {K₁ K₂ K₃ D₁ D₂ D₃ : Type*} [Category K₁] [Category K₂] [Category K₃] [Category D₁]
  [Category D₂] [Category D₃]
  {A : Type*} [AddMonoid A] [HasShift K₁ A] [HasShift K₂ A] [HasShift K₃ A] [HasShift D₁ A]
  [HasShift D₂ A] [HasShift D₃ A]
  {Q₁ : K₁ ⥤ D₁} {Q₂ : K₂ ⥤ D₂} {Q₃ : K₃ ⥤ D₃} {Pg : K₃ ⥤ K₂} {Pf : K₂ ⥤ K₁} {Pgf : K₃ ⥤ K₁}
  {LG : D₃ ⥤ D₂} {LF : D₂ ⥤ D₁}
  [Q₁.CommShift A] [Q₂.CommShift A] [Q₃.CommShift A] [Pg.CommShift A] [Pf.CommShift A]
  [Pgf.CommShift A] [LG.CommShift A] [LF.CommShift A]
  (αg : Q₃ ⋙ LG ⟶ Pg ⋙ Q₂) (αf : Q₂ ⋙ LF ⟶ Pf ⋙ Q₁) (c : Pg ⋙ Pf ⟶ Pgf)
  [NatTrans.CommShift αg A] [NatTrans.CommShift αf A] [NatTrans.CommShift c A]

/-- The counit of a composite of derived functors (the shape of AxiomMath's
`derivedPullbackCompCounit`): `Q₃ ⋙ LG ⋙ LF ⟶ Pg ⋙ Q₂ ⋙ LF ⟶ Pg ⋙ Pf ⋙ Q₁ ⟶ Pgf ⋙ Q₁` commutes
with the shifts if its three factors do. -/
theorem commShift_compCounit_aux :
    NatTrans.CommShift (whiskerRight αg LF ≫ whiskerLeft Pg αf ≫ whiskerRight c Q₁ :
      Q₃ ⋙ LG ⋙ LF ⟶ Pgf ⋙ Q₁) A := by
  have e : (whiskerRight αg LF ≫ whiskerLeft Pg αf ≫ whiskerRight c Q₁ :
      Q₃ ⋙ LG ⋙ LF ⟶ Pgf ⋙ Q₁) =
      (associator Q₃ LG LF).inv ≫ whiskerRight αg LF ≫ (associator Pg Q₂ LF).hom ≫
        whiskerLeft Pg αf ≫ (associator Pg Pf Q₁).inv ≫ whiskerRight c Q₁ := by
    ext X
    simp
  have h : NatTrans.CommShift ((associator Q₃ LG LF).inv ≫ whiskerRight αg LF ≫
      (associator Pg Q₂ LF).hom ≫ whiskerLeft Pg αf ≫ (associator Pg Pf Q₁).inv ≫
      whiskerRight c Q₁) A := inferInstance
  exact ⟨fun a => by rw [e]; exact NatTrans.shift_comm _ a⟩

end CompCounit

section Conjugate

variable {C D : Type*} [Category C] [Category D]
  {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
  {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  [L₁.CommShift A] [L₂.CommShift A] [R₁.CommShift A] [R₂.CommShift A]
  [adj₁.CommShift A] [adj₂.CommShift A]

/-- The conjugate of a natural transformation of left adjoints that commutes with the shifts,
with respect to adjunctions compatible with the shifts, commutes with the shifts. -/
theorem commShift_conjugateEquiv (α : L₂ ⟶ L₁) [NatTrans.CommShift α A] :
    NatTrans.CommShift (conjugateEquiv adj₁ adj₂ α) A := by
  have e : conjugateEquiv adj₁ adj₂ α =
      R₁.rightUnitor.inv ≫ whiskerLeft R₁ adj₂.unit ≫
        whiskerLeft R₁ (whiskerRight α R₂) ≫ (associator _ _ _).inv ≫
        whiskerRight adj₁.counit R₂ ≫ R₂.leftUnitor.hom := by
    ext X
    simp [conjugateEquiv_apply_app]
  have : NatTrans.CommShift adj₂.unit A := Adjunction.CommShift.commShift_unit
  have : NatTrans.CommShift adj₁.counit A := Adjunction.CommShift.commShift_counit
  rw [e]
  infer_instance

end Conjugate

section Homotopy

variable {V W : Type*} [Category V] [Preadditive V] [Category W] [Preadditive W]

/-- The natural transformation induced on the homotopy categories of cochain complexes by a
natural transformation of additive functors commutes with the shifts. -/
theorem commShift_mapHomotopyCategory {F G : V ⥤ W} {_ : F.Additive} {_ : G.Additive}
    (τ : F ⟶ G) :
    NatTrans.CommShift (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)) ℤ := by
  have e : whiskerLeft (HomotopyCategory.quotient V (ComplexShape.up ℤ))
        (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)) =
      (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom ≫
        whiskerRight (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ))
          (HomotopyCategory.quotient W (ComplexShape.up ℤ)) ≫
        (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv := by
    ext K
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, comp_obj]
    exact ((id_comp _).trans (comp_id _)).symm
  have : NatTrans.CommShift (whiskerLeft (HomotopyCategory.quotient V (ComplexShape.up ℤ))
      (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ))) ℤ := by
    rw [e]
    infer_instance
  exact commShift_of_whiskerLeft_essSurj (HomotopyCategory.quotient V (ComplexShape.up ℤ)) _

/-- A natural transformation `K(𝟭) ⟶ 𝟭` of the homotopy category of cochain complexes whose
components at complexes are identities commutes with the shifts. -/
theorem commShift_mapHomotopyCategoryId {_ : (𝟭 V).Additive}
    (φ : (𝟭 V).mapHomotopyCategory (ComplexShape.up ℤ) ⟶
      𝟭 (HomotopyCategory V (ComplexShape.up ℤ)))
    (hφ : ∀ K : CochainComplex V ℤ,
      φ.app ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj K) = 𝟙 _) :
    NatTrans.CommShift φ ℤ := by
  have e : whiskerLeft (HomotopyCategory.quotient V (ComplexShape.up ℤ)) φ =
      ((𝟭 V).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom ≫
        whiskerRight (Functor.mapHomologicalComplexIdIso V (ComplexShape.up ℤ)).hom
          (HomotopyCategory.quotient V (ComplexShape.up ℤ)) ≫
        (leftUnitor _).hom ≫ (rightUnitor _).inv := by
    ext K
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, comp_obj,
      leftUnitor_hom_app, rightUnitor_inv_app, comp_id]
    rw [hφ K]
    refine Eq.trans ?_ (id_comp _).symm
    refine Eq.trans ?_ (comp_id _).symm
    exact ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_id K).symm
  have : NatTrans.CommShift (whiskerLeft (HomotopyCategory.quotient V (ComplexShape.up ℤ)) φ)
      ℤ := by
    rw [e]
    infer_instance
  exact commShift_of_whiskerLeft_essSurj (HomotopyCategory.quotient V (ComplexShape.up ℤ)) _

variable {W' : Type*} [Category W'] [Preadditive W']

/-- Mathlib's isomorphism `K(F) ⋙ K(G) ≅ K(H)` induced by `F ⋙ G ≅ H` commutes with the
shifts. -/
theorem commShift_mapHomotopyCategoryCompIso {F : V ⥤ W} {G : W ⥤ W'} {H : V ⥤ W'}
    {_ : F.Additive} {_ : G.Additive} {_ : H.Additive} (e : F ⋙ G ≅ H) :
    NatTrans.CommShift (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom ℤ := by
  have eq : whiskerLeft (HomotopyCategory.quotient V (ComplexShape.up ℤ))
        (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom =
      (associator _ _ _).inv ≫
        whiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom
          (G.mapHomotopyCategory (ComplexShape.up ℤ)) ≫
        (associator _ _ _).hom ≫
        whiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
          (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom ≫
        (associator _ _ _).inv ≫
        whiskerRight (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom
          (HomotopyCategory.quotient W' (ComplexShape.up ℤ)) ≫
        (H.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv := by
    ext K
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, comp_obj,
      associator_inv_app, associator_hom_app, id_comp]
    have h₁ : (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K = 𝟙 _ := rfl
    have h₂ : (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) = 𝟙 _ := rfl
    have h₃ : (H.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := rfl
    rw [h₁, h₂, h₃]
    refine Eq.trans ?_ (congrArg (fun t => t ≫ _)
      ((G.mapHomotopyCategory (ComplexShape.up ℤ)).map_id _)).symm
    refine Eq.trans ?_ (id_comp _).symm
    refine Eq.trans ?_ (id_comp _).symm
    exact (comp_id _).symm
  have : NatTrans.CommShift (whiskerLeft (HomotopyCategory.quotient V (ComplexShape.up ℤ))
      (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom) ℤ := by
    rw [eq]
    infer_instance
  exact commShift_of_whiskerLeft_essSurj (HomotopyCategory.quotient V (ComplexShape.up ℤ)) _

end Homotopy

end RelativeFM.Spaces.Mates
