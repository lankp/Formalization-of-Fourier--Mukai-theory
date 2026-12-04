/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.MatesCalculus

/-!
# Mates and restriction to full subcategories

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.1
(`sec:mates`).  GL26 states its results on mates for functors between the categories `D_qc`, while
the functors `Lf^*`, `Rf_*`, `⊗^L` of algebraic spaces and their 2-cells are constructed on
`D(𝒪)`.  This file is the categorical step between the two, for a square of functors with two
adjunctions as in GL26 Setup 7.1 (`setup:mates`):

* `resFunctor`: the restriction of a functor to full subcategories it preserves
  (`ObjectProperty.lift`);
* `resAdj`: the restriction of an adjunction (same unit and counit);
* `resTwoCell`: the restriction of a 2-cell `F₁ ⋙ F₂ ⟶ G₁ ⋙ G₂` of a square of functors (same
  components); `isIso_resTwoCell_iff`: it is invertible if and only if the 2-cell is invertible
  at the objects of the subcategory;
* **`mateEquiv_resTwoCell`**: the right mate (Lemma 7.2, `lem:mates_bijection`; Mathlib's
  `mateEquiv`) of the restriction of `α`, with respect to the restricted adjunctions, is the
  restriction of the right mate of `α`.

Nothing is assumed; Mathlib and `FourierMukai/Prelim/Mates.lean` (`mate_app`) only.

## Non-vacuity

No hypothesis besides the preservation of the subcategories; `⊤` (all objects) is preserved by
every functor (`mateEquiv_resTwoCell_top`).
-/

noncomputable section

namespace RelativeFM.Spaces.Mates

open CategoryTheory CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} [Category.{v₁} A]
  [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
variable {PA : ObjectProperty A} {PB : ObjectProperty B} {PC : ObjectProperty C}
  {PD : ObjectProperty D}

/-- The restriction of a functor `F : A ⥤ B` to full subcategories `PA`, `PB` with
`F(PA) ⊆ PB`. -/
abbrev resFunctor (F : A ⥤ B) (hF : ∀ X, PA X → PB (F.obj X)) :
    PA.FullSubcategory ⥤ PB.FullSubcategory :=
  PB.lift (PA.ι ⋙ F) fun X => hF X.obj X.property

@[simp] lemma resFunctor_map_hom (F : A ⥤ B) (hF : ∀ X, PA X → PB (F.obj X))
    {X Y : PA.FullSubcategory} (φ : X ⟶ Y) :
    ((resFunctor F hF).map φ).hom = F.map φ.hom := rfl

/-- The restriction of an adjunction `L ⊣ R` to full subcategories preserved by `L` and `R`: its
unit and counit are those of `L ⊣ R`. -/
def resAdj {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) (hL : ∀ X, PA X → PB (L.obj X))
    (hR : ∀ Y, PB Y → PA (R.obj Y)) : resFunctor L hL ⊣ resFunctor R hR :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X => ObjectProperty.homMk (adj.unit.app X.obj)
          naturality := fun _ _ φ => ObjectProperty.hom_ext _ (adj.unit.naturality φ.hom) }
      counit :=
        { app := fun Y => ObjectProperty.homMk (adj.counit.app Y.obj)
          naturality := fun _ _ φ => ObjectProperty.hom_ext _ (adj.counit.naturality φ.hom) }
      left_triangle := by
        ext X
        simp
      right_triangle := by
        ext Y
        simp }

@[simp] lemma resAdj_unit_app_hom {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    (hL : ∀ X, PA X → PB (L.obj X)) (hR : ∀ Y, PB Y → PA (R.obj Y)) (X : PA.FullSubcategory) :
    ((resAdj adj hL hR).unit.app X).hom = adj.unit.app X.obj := rfl

@[simp] lemma resAdj_counit_app_hom {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    (hL : ∀ X, PA X → PB (L.obj X)) (hR : ∀ Y, PB Y → PA (R.obj Y)) (Y : PB.FullSubcategory) :
    ((resAdj adj hL hR).counit.app Y).hom = adj.counit.app Y.obj := rfl

/-- The restriction of a 2-cell `α : F₁ ⋙ F₂ ⟶ G₁ ⋙ G₂` of a square of functors to full
subcategories preserved by the four functors: same components. -/
def resTwoCell {F₁ : A ⥤ B} {F₂ : B ⥤ D} {G₁ : A ⥤ C} {G₂ : C ⥤ D}
    (α : F₁ ⋙ F₂ ⟶ G₁ ⋙ G₂) (hF₁ : ∀ X, PA X → PB (F₁.obj X))
    (hF₂ : ∀ X, PB X → PD (F₂.obj X)) (hG₁ : ∀ X, PA X → PC (G₁.obj X))
    (hG₂ : ∀ X, PC X → PD (G₂.obj X)) :
    resFunctor F₁ hF₁ ⋙ resFunctor F₂ hF₂ ⟶ resFunctor G₁ hG₁ ⋙ resFunctor G₂ hG₂ where
  app X := ObjectProperty.homMk (α.app X.obj)
  naturality _ _ φ := ObjectProperty.hom_ext _ (α.naturality φ.hom)

section TwoCell

variable {F₁ : A ⥤ B} {F₂ : B ⥤ D} {G₁ : A ⥤ C} {G₂ : C ⥤ D}
  (α : F₁ ⋙ F₂ ⟶ G₁ ⋙ G₂) (hF₁ : ∀ X, PA X → PB (F₁.obj X))
  (hF₂ : ∀ X, PB X → PD (F₂.obj X)) (hG₁ : ∀ X, PA X → PC (G₁.obj X))
  (hG₂ : ∀ X, PC X → PD (G₂.obj X))

@[simp] lemma resTwoCell_app_hom (X : PA.FullSubcategory) :
    ((resTwoCell α hF₁ hF₂ hG₁ hG₂).app X).hom = α.app X.obj := rfl

/-- The restriction of a 2-cell is invertible if and only if the 2-cell is invertible at every
object of the subcategory. -/
theorem isIso_resTwoCell_iff :
    IsIso (resTwoCell α hF₁ hF₂ hG₁ hG₂) ↔ ∀ X, PA X → IsIso (α.app X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h X hX
    have := h ⟨X, hX⟩
    rw [← ObjectProperty.isIso_hom_iff] at this
    exact this
  · intro h X
    rw [← ObjectProperty.isIso_hom_iff]
    exact h X.obj X.property

end TwoCell

section Mate

variable {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : G ⋙ L₂ ⟶ L₁ ⋙ H)
  (hG : ∀ X, PA X → PC (G.obj X)) (hH : ∀ X, PB X → PD (H.obj X))
  (hL₁ : ∀ X, PA X → PB (L₁.obj X)) (hR₁ : ∀ X, PB X → PA (R₁.obj X))
  (hL₂ : ∀ X, PC X → PD (L₂.obj X)) (hR₂ : ∀ X, PD X → PC (R₂.obj X))

/-- **Mates commute with restriction to full subcategories.**  In GL26 Setup 7.1
(`setup:mates`; a square of functors `G`, `H` with adjunctions `L₁ ⊣ R₁`, `L₂ ⊣ R₂` on its two
other sides) with full subcategories preserved by the six functors, the right mate (Lemma 7.2,
`lem:mates_bijection`) of the restriction of `α : L₂ G ⟶ H L₁`, with respect to the restricted
adjunctions, is the restriction of the right mate `ᾱ : G R₁ ⟶ R₂ H`. -/
theorem mateEquiv_resTwoCell :
    mateEquiv (resAdj adj₁ hL₁ hR₁) (resAdj adj₂ hL₂ hR₂) (resTwoCell α hG hL₂ hL₁ hH) =
      resTwoCell (mateEquiv adj₁ adj₂ α) hR₁ hG hH hR₂ := by
  change mate (resAdj adj₁ hL₁ hR₁) (resAdj adj₂ hL₂ hR₂) (resTwoCell α hG hL₂ hL₁ hH) =
    resTwoCell (mate adj₁ adj₂ α) hR₁ hG hH hR₂
  ext X
  rw [mate_app, resTwoCell_app_hom, mate_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, resAdj_unit_app_hom, resFunctor_map_hom,
    resTwoCell_app_hom, resAdj_counit_app_hom]
  rfl

end Mate

/-- Non-vacuity of `mateEquiv_resTwoCell`: the subcategories of all objects. -/
theorem mateEquiv_resTwoCell_top {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A}
    {L₂ : C ⥤ D} {R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : G ⋙ L₂ ⟶ L₁ ⋙ H) :
    mateEquiv (resAdj (PA := ⊤) (PB := ⊤) adj₁ (fun _ _ => trivial) (fun _ _ => trivial))
        (resAdj (PA := ⊤) (PB := ⊤) adj₂ (fun _ _ => trivial) (fun _ _ => trivial))
        (resTwoCell α (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
          (fun _ _ => trivial)) =
      resTwoCell (mateEquiv adj₁ adj₂ α) (fun _ _ => trivial) (fun _ _ => trivial)
        (fun _ _ => trivial) (fun _ _ => trivial) :=
  mateEquiv_resTwoCell adj₁ adj₂ α _ _ _ _ _ _

end RelativeFM.Spaces.Mates
