/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.AppendixB
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# The 2-category `Trans` of categories with translation

This file formalizes, from

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*
  (GL26), Appendix B:

* **Lemma B.2** (`lem:trans_is_2-cat`): categories with translation, their 1-morphisms
  `(F, ξ)` and transnatural transformations (Definition B.1, `def:cat_with_trans`) form a
  2-category `Trans`, uniquely, such that the forgetful assignment `Trans → Cat` is a
  2-functor.
  - `Trans.TransCat` is the type of objects; `Trans.instBicategory` the bicategory structure;
    `Trans.instStrict` says that it is a *strict* bicategory (Mathlib's
    `Bicategory.Strict`: 1-cell composition is associative and unital on the nose, and the
    associators and unitors are identities);
  - `Trans.forget : StrictPseudofunctor TransCat Cat` is the forgetful 2-functor (a strict
    pseudofunctor in Mathlib's terms);
  - `Trans.forget_map₂_injective`: it is faithful on 2-morphisms;
  - `Trans.TwoCellData.eq_ofBicategory`: any choice of identity 2-cells, vertical composition,
    whiskerings, associators and unitors on these 1- and 2-cells which the forgetful map
    sends to those of `Cat` is the one of `Trans.instBicategory` (for any family of objects;
    `Trans.CatWithTranslation.twoCellData_eq_ofBicategory` for the categories with translation).
  The horizontal composite of two transnatural transformations, computed in `Cat`, is
  transnatural (`Trans.IsTransnatural.hcomp`), as in the paper's proof.
* **Lemma B.4** (`lem:equiv_transadj`), with condition (5) stated as "`(F, ξ) ⊣ (G, ζ)` is an
  adjunction in the 2-category `Trans` (Mathlib's `Bicategory.Adjunction`) whose unit and counit
  are `η` and `ε`": `Trans.CatWithTranslation.areMates_tfae` for categories with translation (the
  statement of the paper), `Trans.areMates_tfae` for arbitrary endofunctors.
  `Trans.isTransAdjunction_iff` shows that the unit/counit rendering `Trans.IsTransAdjunction`
  of `Prelim/AppendixB.lean` is equivalent to (5).
* **Definition B.3** (`def:transadjunction`): `Trans.CatWithTranslation.Transadjunction`,
  `Trans.CatWithTranslation.Transequivalence` (`Trans.Transadjunction`, `Trans.Transequivalence`
  for arbitrary endofunctors).
* Lemma B.5(1) restated with adjunctions in `Trans`:
  `Trans.CatWithTranslation.existsUnique_isAdjunctionInTrans`.

* The 2-category of the statement of Lemma B.2, whose objects have an autoequivalence as
  translation (Definition B.1(1)): `Trans.CatWithTranslation`, with
  `Trans.CatWithTranslation.instBicategory`, `instStrict`, `forget` and
  `forget_map₂_injective`; it is the full sub-bicategory of `Trans.instBicategory`.

## Implementation notes
* Objects are bundled at fixed universe levels: `TransCat.{v, u}` has underlying category in
  `Cat.{v, u}`.  Accordingly `Trans.areMates_tfae` is stated for categories `C C' : Type u` with
  morphisms in `Type v`; the universe-polymorphic form of conditions (1)–(4) and of the
  unit/counit rendering of (5) is `Trans.areMates_tfae_isTransAdjunction` (`Prelim/AppendixB.lean`).
* "Uniquely" is stated as `Trans.TwoCellData.eq_ofBicategory`: the 1-cells, their composition and
  identities, and the 2-cells are fixed by Definition B.1; we show that the remaining data
  of a bicategory (identity 2-cells, vertical composition, whiskerings, associators,
  unitors) is determined by asking the forgetful map to send it to the corresponding data
  of `Cat`, which is the paper's argument (faithfulness on 2-morphisms).
-/

@[expose] public section

universe v u v₁ v₂ v₃ u₁ u₂ u₃

namespace RelativeFM

namespace Trans

open CategoryTheory Category Functor Bicategory

set_option linter.checkUnivs false in
/-- An object of the 2-category `Trans` (GL26, Definition B.1(1), `def:cat_with_trans`): a
category `base` with a translation endofunctor `T`, in the generality of the remark after
Lemma B.5.  The objects of the paper, with `T` an autoequivalence, are
`CatWithTranslation`. -/
@[paper GL26 "def:cat_with_trans" "(1), with an arbitrary endofunctor"]
structure TransCat where
  /-- The underlying category. -/
  base : Cat.{v, u}
  /-- The translation. -/
  T : base ⥤ base

/-- **Definition B.1(2)** (`def:cat_with_trans`): a 1-morphism `(F, ξ) : (C, T) → (C', T')` of
categories with translation is a functor `F` with `ξ : T ⋙ F ≅ F ⋙ T'` (the paper's
`ξ : FT ≅ T'F`). -/
@[ext, paper GL26 "def:cat_with_trans" "(2)"]
structure Hom (X Y : TransCat.{v, u}) : Type (max u v) where
  /-- The underlying functor. -/
  F : X.base ⥤ Y.base
  /-- The translation compatibility isomorphism. -/
  ξ : X.T ⋙ F ≅ F ⋙ Y.T

/-- A 2-morphism of `Trans` (GL26, Definition B.1(5)): a transnatural transformation. -/
@[ext]
structure Hom₂ {X Y : TransCat.{v, u}} (f g : Hom X Y) : Type (max u v) where
  /-- The underlying natural transformation. -/
  τ : f.F ⟶ g.F
  transnat : IsTransnatural f.ξ g.ξ τ

/-! ### Transnaturality of the operations of `Cat` -/

section transnat

variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
  {T : C ⥤ C} {T' : C' ⥤ C'} {T'' : C'' ⥤ C''}

lemma IsTransnatural.id {F : C ⥤ C'} (ξ : T ⋙ F ≅ F ⋙ T') : IsTransnatural ξ ξ (𝟙 F) := by
  intro c; simp

lemma IsTransnatural.comp {F G H : C ⥤ C'} {ξ : T ⋙ F ≅ F ⋙ T'} {ζ : T ⋙ G ≅ G ⋙ T'}
    {θ : T ⋙ H ≅ H ⋙ T'} {α : F ⟶ G} {β : G ⟶ H} (hα : IsTransnatural ξ ζ α)
    (hβ : IsTransnatural ζ θ β) : IsTransnatural ξ θ (α ≫ β) := by
  intro c
  simp only [NatTrans.comp_app, assoc, T'.map_comp]
  rw [hβ c, reassoc_of% (hα c)]

lemma IsTransnatural.whiskerLeft {F : C ⥤ C'} (ξ : T ⋙ F ≅ F ⋙ T') {G H : C' ⥤ C''}
    {ζ : T' ⋙ G ≅ G ⋙ T''} {θ : T' ⋙ H ≅ H ⋙ T''} {β : G ⟶ H} (hβ : IsTransnatural ζ θ β) :
    IsTransnatural (compIso ξ ζ) (compIso ξ θ) (Functor.whiskerLeft F β) := by
  intro c
  simp only [Functor.whiskerLeft_app, compIso_hom_app]
  rw [← β.naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [hβ (F.obj c)]
  simp

lemma IsTransnatural.whiskerRight {F G : C ⥤ C'} {ξ : T ⋙ F ≅ F ⋙ T'}
    {ζ : T ⋙ G ≅ G ⋙ T'} {α : F ⟶ G} (hα : IsTransnatural ξ ζ α) {H : C' ⥤ C''}
    (θ : T' ⋙ H ≅ H ⋙ T'') :
    IsTransnatural (compIso ξ θ) (compIso ζ θ) (Functor.whiskerRight α H) := by
  intro c
  have hn := θ.hom.naturality (α.app c)
  dsimp at hn
  simp only [Functor.whiskerRight_app, compIso_hom_app, assoc]
  rw [← H.map_comp_assoc, hα c, H.map_comp, assoc, hn]

/-- The horizontal composite (computed in `Cat`) of two transnatural transformations is
transnatural: the key step of the proof of **Lemma B.2** (`lem:trans_is_2-cat`), done in
the manuscript by pasting the two transnaturality squares and the interchange law. -/
lemma IsTransnatural.hcomp {F F' : C ⥤ C'} {ξ : T ⋙ F ≅ F ⋙ T'} {ξ' : T ⋙ F' ≅ F' ⋙ T'}
    {G G' : C' ⥤ C''} {ζ : T' ⋙ G ≅ G ⋙ T''} {ζ' : T' ⋙ G' ≅ G' ⋙ T''}
    {α : F ⟶ F'} {β : G ⟶ G'} (hα : IsTransnatural ξ ξ' α) (hβ : IsTransnatural ζ ζ' β) :
    IsTransnatural (compIso ξ ζ) (compIso ξ' ζ') (NatTrans.hcomp α β) := by
  have h : NatTrans.hcomp α β = Functor.whiskerRight α G ≫ Functor.whiskerLeft F' β := by
    ext c
    exact (β.naturality (α.app c)).symm
  rw [h]
  exact (hα.whiskerRight ζ).comp (IsTransnatural.whiskerLeft ξ' hβ)

end transnat

/-! ### The bicategory -/

/-- The identity 1-morphism `1_{(C,T)} = (1_C, 1_T)` (GL26, Definition B.1(3)). -/
def Hom.id (X : TransCat.{v, u}) : Hom X X := ⟨𝟭 _, idIso X.T⟩

/-- The composite `(G, ζ)(F, ξ) = (GF, ζ_F · Gξ)` (GL26, Definition B.1(4)). -/
def Hom.comp {X Y Z : TransCat.{v, u}} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨f.F ⋙ g.F, compIso f.ξ g.ξ⟩

instance : CategoryStruct.{max u v} TransCat.{v, u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

@[simp] lemma id_F (X : TransCat.{v, u}) : (𝟙 X : X ⟶ X).F = 𝟭 _ := rfl
@[simp] lemma id_ξ (X : TransCat.{v, u}) : (𝟙 X : X ⟶ X).ξ = idIso X.T := rfl
@[simp] lemma comp_F {X Y Z : TransCat.{v, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).F = f.F ⋙ g.F := rfl
@[simp] lemma comp_ξ {X Y Z : TransCat.{v, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).ξ = compIso f.ξ g.ξ := rfl

/-- 2-morphisms compose vertically as in `Cat`. -/
instance homCategory (X Y : TransCat.{v, u}) : Category.{max u v} (X ⟶ Y) where
  Hom f g := Hom₂ f g
  id f := ⟨𝟙 f.F, IsTransnatural.id f.ξ⟩
  comp α β := ⟨α.τ ≫ β.τ, α.transnat.comp β.transnat⟩

@[ext]
lemma hom₂_ext {X Y : TransCat.{v, u}} {f g : X ⟶ Y} {α β : f ⟶ g} (h : α.τ = β.τ) :
    α = β :=
  Hom₂.ext h

@[simp] lemma id_τ {X Y : TransCat.{v, u}} (f : X ⟶ Y) : (𝟙 f : f ⟶ f).τ = 𝟙 f.F := rfl
@[simp] lemma comp_τ {X Y : TransCat.{v, u}} {f g h : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).τ = α.τ ≫ β.τ := rfl

/-- Build an isomorphism of 1-morphisms of `Trans` from a natural isomorphism with
transnatural `hom`. -/
def isoMk {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    (he : IsTransnatural f.ξ g.ξ e.hom) : f ≅ g where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, he.inv⟩

@[simp] lemma isoMk_hom_τ {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    (he : IsTransnatural f.ξ g.ξ e.hom) : (isoMk e he).hom.τ = e.hom := rfl
@[simp] lemma isoMk_inv_τ {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    (he : IsTransnatural f.ξ g.ξ e.hom) : (isoMk e he).inv.τ = e.inv := rfl

lemma associator_transnat {W X Y Z : TransCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    IsTransnatural ((f ≫ g) ≫ h).ξ (f ≫ (g ≫ h)).ξ
      (Functor.associator f.F g.F h.F).hom := by
  intro c; simp

lemma leftUnitor_transnat {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    IsTransnatural (𝟙 X ≫ f).ξ f.ξ (Functor.leftUnitor f.F).hom := by
  intro c; simp

lemma rightUnitor_transnat {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    IsTransnatural (f ≫ 𝟙 Y).ξ f.ξ (Functor.rightUnitor f.F).hom := by
  intro c; simp

/-- **Lemma B.2** (`lem:trans_is_2-cat`), existence: the bicategory `Trans`.  1-cells and
their composition are those of Definition B.1; 2-cells are transnatural transformations,
and all 2-cell operations (identities, vertical composition, whiskerings, associators,
unitors) are computed in `Cat`.

This is the form for arbitrary endofunctors `T` (GL26, the remark after Lemma B.5); the
2-category of the statement, on the objects with `T` an autoequivalence, is the full
sub-bicategory `CatWithTranslation.instBicategory`. -/
@[paper GL26 "lem:trans_is_2-cat" "arbitrary endofunctors"]
instance instBicategory : Bicategory.{max u v, max u v} TransCat.{v, u} where
  homCategory := homCategory
  whiskerLeft f _ _ η := ⟨Functor.whiskerLeft f.F η.τ, IsTransnatural.whiskerLeft f.ξ η.transnat⟩
  whiskerRight η h := ⟨Functor.whiskerRight η.τ h.F, η.transnat.whiskerRight h.ξ⟩
  associator f g h := isoMk (Functor.associator f.F g.F h.F) (associator_transnat f g h)
  leftUnitor f := isoMk (Functor.leftUnitor f.F) (leftUnitor_transnat f)
  rightUnitor f := isoMk (Functor.rightUnitor f.F) (rightUnitor_transnat f)
  whiskerLeft_id := by intros; apply Hom₂.ext; ext; simp
  whiskerLeft_comp := by intros; apply Hom₂.ext; ext; simp
  id_whiskerLeft := by intros; apply Hom₂.ext; ext; simp [isoMk]
  comp_whiskerLeft := by intros; apply Hom₂.ext; ext; simp [isoMk]
  id_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  comp_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  whiskerRight_id := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whiskerRight_comp := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whisker_assoc := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whisker_exchange := by intros; apply Hom₂.ext; ext; simp
  pentagon := by intros; apply Hom₂.ext; ext; simp [isoMk]
  triangle := by intros; apply Hom₂.ext; ext; simp [isoMk]

@[simp] lemma whiskerLeft_τ {X Y Z : TransCat.{v, u}} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    (f ◁ η).τ = Functor.whiskerLeft f.F η.τ := rfl
@[simp] lemma whiskerRight_τ {X Y Z : TransCat.{v, u}} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    (η ▷ h).τ = Functor.whiskerRight η.τ h.F := rfl
@[simp] lemma associator_hom_τ {W X Y Z : TransCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (α_ f g h).hom.τ = (Functor.associator f.F g.F h.F).hom := rfl
@[simp] lemma associator_inv_τ {W X Y Z : TransCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (α_ f g h).inv.τ = (Functor.associator f.F g.F h.F).inv := rfl
@[simp] lemma leftUnitor_hom_τ {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    (λ_ f).hom.τ = (Functor.leftUnitor f.F).hom := rfl
@[simp] lemma leftUnitor_inv_τ {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    (λ_ f).inv.τ = (Functor.leftUnitor f.F).inv := rfl
@[simp] lemma rightUnitor_hom_τ {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    (ρ_ f).hom.τ = (Functor.rightUnitor f.F).hom := rfl
@[simp] lemma rightUnitor_inv_τ {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    (ρ_ f).inv.τ = (Functor.rightUnitor f.F).inv := rfl

/-! ### Strictness -/

lemma Hom.ext_of_eq {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (hF : f.F = g.F)
    (hξ : ∀ c, f.ξ.hom.app c = eqToHom (by rw [hF]) ≫ g.ξ.hom.app c ≫ eqToHom (by rw [hF])) :
    f = g := by
  obtain ⟨F, ξ⟩ := f
  obtain ⟨G, ζ⟩ := g
  dsimp at hF
  subst hF
  simp only [eqToHom_refl, id_comp, comp_id] at hξ
  have : ξ = ζ := by ext c; exact hξ c
  subst this
  rfl

@[simp] lemma eqToHom_τ {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (h : f = g) :
    (eqToHom h).τ = eqToHom (congrArg Hom.F h) := by
  subst h; rfl

/-- **Lemma B.2** (`lem:trans_is_2-cat`): `Trans` is a *strict* 2-category: composition of
1-morphisms is associative and unital on the nose, and the associators and unitors are
identities. -/
@[paper GL26 "lem:trans_is_2-cat" "arbitrary endofunctors, strict"]
instance instStrict : Bicategory.Strict TransCat.{v, u} where
  id_comp f := Hom.ext rfl (heq_of_eq (by ext c; simp))
  comp_id f := Hom.ext rfl (heq_of_eq (by ext c; simp))
  assoc f g h := Hom.ext rfl (heq_of_eq (by ext c; simp))
  leftUnitor_eqToIso f := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl
  rightUnitor_eqToIso f := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl
  associator_eqToIso f g h := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl

/-! ### The forgetful 2-functor `Trans → Cat` -/

/-- The forgetful 2-functor `Trans → Cat` (GL26, before Lemma B.2): it forgets the
translation, forgets `ξ`, and is the identity on 2-morphisms.  It is a strict pseudofunctor
(Mathlib's `StrictPseudofunctor`): it preserves identities and composition of 1-morphisms
on the nose, and all 2-cell operations. -/
def forget : StrictPseudofunctor TransCat.{v, u} Cat.{v, u} :=
  StrictPseudofunctor.mk'
    { obj X := X.base
      map f := Cat.Hom.ofFunctor f.F
      map₂ η := Cat.Hom₂.ofNatTrans η.τ
      map₂_id f := rfl
      map₂_comp η θ := rfl
      map_id X := rfl
      map_comp f g := rfl
      map₂_whisker_left f g g' η := by
        ext x; simp only [Cat.Hom₂.comp_app]; exact ((id_comp _).trans (comp_id _)).symm
      map₂_whisker_right η g := by
        ext x; simp only [Cat.Hom₂.comp_app]; exact ((id_comp _).trans (comp_id _)).symm
      map₂_left_unitor f := by ext x; exact (comp_id _).symm
      map₂_right_unitor f := by ext x; exact (comp_id _).symm
      map₂_associator f g h := by
        ext x; exact ((id_comp _).trans (comp_id _)).symm }

@[simp] lemma forget_obj (X : TransCat.{v, u}) : forget.obj X = X.base := rfl
@[simp] lemma forget_map {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    forget.map f = Cat.Hom.ofFunctor f.F := rfl
@[simp] lemma forget_map₂ {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (η : f ⟶ g) :
    forget.map₂ η = Cat.Hom₂.ofNatTrans η.τ := rfl

/-- **Lemma B.2** (`lem:trans_is_2-cat`): the forgetful 2-functor is faithful on
2-morphisms (a transnatural transformation is a natural transformation with a property). -/
@[paper GL26 "lem:trans_is_2-cat" "arbitrary endofunctors, faithful"]
theorem forget_map₂_injective {X Y : TransCat.{v, u}} (f g : X ⟶ Y) :
    Function.Injective (fun η : f ⟶ g => forget.map₂ η) := by
  intro η θ h
  ext1
  exact congrArg Cat.Hom₂.toNatTrans h

/-! ### Uniqueness -/

section Uniqueness

variable {ι : Type*} (F : ι → TransCat.{v, u})

/-- The data of a bicategory on a family `F : ι → TransCat` of objects of `Trans` beyond its
1-cells (with their composition and identities, Definition B.1(2)–(4)) and its 2-cells
(transnatural transformations, Definition B.1(5)): identity 2-cells, vertical composition,
whiskerings, associators and unitors (with their inverses). -/
@[ext]
structure TwoCellData where
  /-- identity 2-cells -/
  id₂ : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ f f
  /-- vertical composition -/
  vcomp : ∀ {X Y : ι} {f g h : F X ⟶ F Y}, Hom₂ f g → Hom₂ g h → Hom₂ f h
  /-- left whiskering -/
  whiskerLeft : ∀ {X Y Z : ι} (f : F X ⟶ F Y) {g h : F Y ⟶ F Z},
    Hom₂ g h → Hom₂ (f ≫ g) (f ≫ h)
  /-- right whiskering -/
  whiskerRight : ∀ {X Y Z : ι} {f g : F X ⟶ F Y}, Hom₂ f g → ∀ h : F Y ⟶ F Z,
    Hom₂ (f ≫ h) (g ≫ h)
  /-- associator -/
  assocHom : ∀ {W X Y Z : ι} (f : F W ⟶ F X) (g : F X ⟶ F Y) (h : F Y ⟶ F Z),
    Hom₂ ((f ≫ g) ≫ h) (f ≫ g ≫ h)
  /-- inverse associator -/
  assocInv : ∀ {W X Y Z : ι} (f : F W ⟶ F X) (g : F X ⟶ F Y) (h : F Y ⟶ F Z),
    Hom₂ (f ≫ g ≫ h) ((f ≫ g) ≫ h)
  /-- left unitor -/
  leftUnitorHom : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ (𝟙 (F X) ≫ f) f
  /-- inverse left unitor -/
  leftUnitorInv : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ f (𝟙 (F X) ≫ f)
  /-- right unitor -/
  rightUnitorHom : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ (f ≫ 𝟙 (F Y)) f
  /-- inverse right unitor -/
  rightUnitorInv : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ f (f ≫ 𝟙 (F Y))

variable {F}

/-- The 2-cell data of `TwoCellData` is sent by the forgetful assignment to the
corresponding data of `Cat` (`Cat.bicategory`: identities, vertical composition and
whiskerings of natural transformations, and `Functor.associator`, `Functor.leftUnitor`,
`Functor.rightUnitor`). -/
def TwoCellData.IsOverCat (D : TwoCellData F) : Prop :=
  (∀ {X Y : ι} (f : F X ⟶ F Y), (D.id₂ f).τ = 𝟙 f.F) ∧
  (∀ {X Y : ι} {f g h : F X ⟶ F Y} (α : Hom₂ f g) (β : Hom₂ g h),
    (D.vcomp α β).τ = α.τ ≫ β.τ) ∧
  (∀ {X Y Z : ι} (f : F X ⟶ F Y) {g h : F Y ⟶ F Z} (β : Hom₂ g h),
    (D.whiskerLeft f β).τ = Functor.whiskerLeft f.F β.τ) ∧
  (∀ {X Y Z : ι} {f g : F X ⟶ F Y} (α : Hom₂ f g) (h : F Y ⟶ F Z),
    (D.whiskerRight α h).τ = Functor.whiskerRight α.τ h.F) ∧
  (∀ {W X Y Z : ι} (f : F W ⟶ F X) (g : F X ⟶ F Y) (h : F Y ⟶ F Z),
    (D.assocHom f g h).τ = (Functor.associator f.F g.F h.F).hom ∧
      (D.assocInv f g h).τ = (Functor.associator f.F g.F h.F).inv) ∧
  (∀ {X Y : ι} (f : F X ⟶ F Y),
    (D.leftUnitorHom f).τ = (Functor.leftUnitor f.F).hom ∧
      (D.leftUnitorInv f).τ = (Functor.leftUnitor f.F).inv ∧
      (D.rightUnitorHom f).τ = (Functor.rightUnitor f.F).hom ∧
      (D.rightUnitorInv f).τ = (Functor.rightUnitor f.F).inv)

variable (F) in
/-- The 2-cell data of the bicategory `Trans.instBicategory`, on the family `F`. -/
def TwoCellData.ofBicategory : TwoCellData F where
  id₂ f := 𝟙 f
  vcomp {_ _ f g h} α β := ((α : f ⟶ g) ≫ (β : g ⟶ h) : f ⟶ h)
  whiskerLeft f _ _ β := f ◁ β
  whiskerRight α h := α ▷ h
  assocHom f g h := (α_ f g h).hom
  assocInv f g h := (α_ f g h).inv
  leftUnitorHom f := (λ_ f).hom
  leftUnitorInv f := (λ_ f).inv
  rightUnitorHom f := (ρ_ f).hom
  rightUnitorInv f := (ρ_ f).inv

variable (F) in
lemma TwoCellData.ofBicategory_isOverCat : (TwoCellData.ofBicategory F).IsOverCat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;>
    (try refine ⟨?_, ?_⟩) <;> rfl

/-- **Lemma B.2** (`lem:trans_is_2-cat`), uniqueness, for a family `F : ι → TransCat` of
categories with an endofunctor: the 1-cells, their composition and identities, and the 2-cells
being those of Definition B.1, there is exactly one choice of the remaining data of a
2-category (identity 2-cells, vertical composition, whiskerings, associators, unitors) which
the forgetful assignment to `Cat` sends to the data of `Cat`, namely that of
`Trans.instBicategory`.  As in the paper, this is faithfulness of the forgetful assignment on
2-morphisms.  The statement of the paper is the case of the family of categories with
translation, `CatWithTranslation.twoCellData_eq_ofBicategory`. -/
@[paper GL26 "lem:trans_is_2-cat" "uniqueness, arbitrary endofunctors"]
theorem TwoCellData.eq_ofBicategory (D : TwoCellData F) (hD : D.IsOverCat) :
    D = TwoCellData.ofBicategory F := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  ext1
  · funext X Y f; exact Hom₂.ext (h1 f)
  · funext X Y f g h α β; exact Hom₂.ext (h2 α β)
  · funext X Y Z f g h β; exact Hom₂.ext (h3 f β)
  · funext X Y Z f g α h; exact Hom₂.ext (h4 α h)
  · funext W X Y Z f g h; exact Hom₂.ext (h5 f g h).1
  · funext W X Y Z f g h; exact Hom₂.ext (h5 f g h).2
  · funext X Y f; exact Hom₂.ext (h6 f).1
  · funext X Y f; exact Hom₂.ext (h6 f).2.1
  · funext X Y f; exact Hom₂.ext (h6 f).2.2.1
  · funext X Y f; exact Hom₂.ext (h6 f).2.2.2

end Uniqueness

/-! ### Adjunctions in `Trans` and Lemma B.4(5) -/

variable {X Y : TransCat.{v, u}}

/-- Condition (5) of **Lemma B.4** (`lem:equiv_transadj`) in the paper's form:
`(F, ξ) ⊣ (G, ζ)` is an adjunction in the 2-category `Trans` (Mathlib's
`Bicategory.Adjunction` in `Trans.instBicategory`) whose unit and counit are the unit `η`
and counit `ε` of the given adjunction `adj : F ⊣ G` in `Cat`. -/
def IsAdjunctionInTrans (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F) : Prop :=
  ∃ A : Bicategory.Adjunction f g, A.unit.τ = adj.unit ∧ A.counit.τ = adj.counit

/-- **Definition B.3(1)** (`def:transadjunction`): a
**transadjunction** `f ⊣ g` is an adjunction in the 2-category `Trans` (Mathlib's
`Bicategory.Adjunction` in `Trans.instBicategory`).  `IsAdjunctionInTrans` asks moreover that its
unit and counit be those of a given adjunction in `Cat`. -/
@[paper GL26 "def:transadjunction" "(1), arbitrary endofunctors"]
abbrev Transadjunction (f : X ⟶ Y) (g : Y ⟶ X) :=
  Bicategory.Adjunction f g

/-- **Definition B.3(2)** (`def:transadjunction`): a
**transequivalence** between `X` and `Y` is an equivalence in the 2-category `Trans` (Mathlib's
`Bicategory.Equivalence` in `Trans.instBicategory`: 1-morphisms both ways with invertible unit and
counit satisfying a triangle identity). -/
@[paper GL26 "def:transadjunction" "(2), arbitrary endofunctors"]
abbrev Transequivalence (X Y : TransCat.{v, u}) :=
  Bicategory.Equivalence X Y

/-- The unit/counit rendering `IsTransAdjunction` (`Prelim/AppendixB.lean`) of an adjunction
in `Trans` is equivalent to being an adjunction in the bicategory `Trans`. -/
theorem isTransAdjunction_iff (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F) :
    IsTransAdjunction adj f.ξ g.ξ ↔ IsAdjunctionInTrans f g adj := by
  constructor
  · rintro ⟨hu, hc⟩
    let A : Bicategory.Adjunction f g :=
      { unit := ⟨adj.unit, hu⟩
        counit := ⟨adj.counit, hc⟩
        left_triangle := by
          ext c
          simp [leftZigzag, bicategoricalComp]
        right_triangle := by
          ext c
          simp [rightZigzag, bicategoricalComp] }
    exact ⟨A, rfl, rfl⟩
  · rintro ⟨A, hu, hc⟩
    refine ⟨?_, ?_⟩
    · have := A.unit.transnat
      rw [hu] at this
      exact this
    · have := A.counit.transnat
      rw [hc] at this
      exact this


/-- The category with translation `(C, T)` as an object of `Trans`. -/
abbrev TransCat.of (C : Type u) [Category.{v} C] (T : C ⥤ C) : TransCat.{v, u} :=
  ⟨Cat.of C, T⟩

/-- The 1-morphism `(F, ξ) : (C, T) → (C', T')` of `Trans`. -/
abbrev Hom.of {C C' : Type u} [Category.{v} C] [Category.{v} C'] {T : C ⥤ C} {T' : C' ⥤ C'}
    (F : C ⥤ C') (ξ : T ⋙ F ≅ F ⋙ T') : TransCat.of C T ⟶ TransCat.of C' T' :=
  ⟨F, ξ⟩

section B4

variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {T : C ⥤ C} {T' : C' ⥤ C'}
  {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G) (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Lemma B.4** (`lem:equiv_transadj`).  Let `(F, ξ) : (C, T) → (C', T')` and
`(G, ζ) : (C', T') → (C, T)` be 1-morphisms of categories with translation and `adj : F ⊣ G`
an adjunction in `Cat`, with unit `η` and counit `ε`.  The following are equivalent:
(1) `(ξ, ζ⁻¹)` are mates; (2) `ε` is transnatural; (3) `η` is transnatural; (4) the Hom-set
square commutes; (5) `(F, ξ) ⊣ (G, ζ)` is an adjunction in the 2-category `Trans`
(Lemma B.2; Mathlib's `Bicategory.Adjunction` in `Trans.instBicategory`) with unit `η` and
counit `ε`.

`C`, `C'` live in the universes of `TransCat.{v, u}`.  The universe-polymorphic form, with (5)
in unit/counit form, is `Trans.areMates_tfae_isTransAdjunction`.

As in the remark after Lemma B.5 in GL26, the translations `T`, `T'` are arbitrary
endofunctors here; the statement of the paper, for autoequivalences and with (5) in the
2-category of Lemma B.2, is `CatWithTranslation.areMates_tfae`. -/
@[paper GL26 "lem:equiv_transadj" "arbitrary endofunctors"]
theorem areMates_tfae :
    List.TFAE [AreMates adj ξ ζ, CounitTransnatural adj ξ ζ, UnitTransnatural adj ξ ζ,
      HomSquare adj ξ ζ, IsAdjunctionInTrans (Hom.of F ξ) (Hom.of G ζ) adj] := by
  have h := areMates_tfae_isTransAdjunction adj ξ ζ
  have h5 : IsTransAdjunction adj ξ ζ ↔ IsAdjunctionInTrans (Hom.of F ξ) (Hom.of G ζ) adj :=
    isTransAdjunction_iff (Hom.of F ξ) (Hom.of G ζ) adj
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 1 ↔ 5 := (h.out 1 5).trans h5
  tfae_finish

end B4

/-! ### The 2-category of the paper: translations are autoequivalences -/

set_option linter.checkUnivs false in
/-- **Definition B.1(1)** (`def:cat_with_trans`): a **category with translation** is a category
equipped with an autoequivalence `T`. -/
@[paper GL26 "def:cat_with_trans" "(1)"]
structure CatWithTranslation where
  /-- The underlying category with its translation. -/
  toTransCat : TransCat.{v, u}
  [isEquivalence : toTransCat.T.IsEquivalence]

attribute [instance] CatWithTranslation.isEquivalence

namespace CatWithTranslation

/-- **Lemma B.2** (`lem:trans_is_2-cat`): categories with translation, their 1-morphisms and the
transnatural transformations form a 2-category `Trans`: the full sub-bicategory (Mathlib's
`InducedBicategory`) of `Trans.instBicategory` on the objects whose translation is an
autoequivalence. -/
@[paper GL26 "lem:trans_is_2-cat"]
instance instBicategory : Bicategory.{max u v, max u v} CatWithTranslation.{v, u} :=
  inferInstanceAs (Bicategory (InducedBicategory TransCat.{v, u} toTransCat))

/-- **Lemma B.2** (`lem:trans_is_2-cat`): `Trans` is a strict 2-category. -/
@[paper GL26 "lem:trans_is_2-cat" "(strict)"]
instance instStrict : Bicategory.Strict CatWithTranslation.{v, u} :=
  inferInstanceAs (Bicategory.Strict (InducedBicategory TransCat.{v, u} toTransCat))

/-- The inclusion of the 2-category of the paper into the one with arbitrary endofunctors. -/
def toTrans : StrictPseudofunctor CatWithTranslation.{v, u} TransCat.{v, u} :=
  InducedBicategory.forget (F := toTransCat)

/-- **Lemma B.2** (`lem:trans_is_2-cat`): the forgetful 2-functor `Trans → Cat`. -/
def forget : StrictPseudofunctor CatWithTranslation.{v, u} Cat.{v, u} :=
  toTrans.comp Trans.forget

/-- **Lemma B.2** (`lem:trans_is_2-cat`): the forgetful 2-functor `Trans → Cat` is faithful on
2-morphisms. -/
@[paper GL26 "lem:trans_is_2-cat" "(faithful)"]
theorem forget_map₂_injective {X Y : CatWithTranslation.{v, u}} (f g : X ⟶ Y) :
    Function.Injective (fun η : f ⟶ g => forget.map₂ η) := by
  intro η θ h
  apply InducedBicategory.hom₂_ext
  exact Trans.forget_map₂_injective _ _ h

/-- **Lemma B.2** (`lem:trans_is_2-cat`), uniqueness: categories with translation, their
1-morphisms with their composition and identities, and the transnatural transformations being
those of Definition B.1, there is exactly one choice of the remaining data of a 2-category
(identity 2-cells, vertical composition, whiskerings, associators, unitors) which the forgetful
assignment `Trans → Cat` sends to the data of `Cat`: that of `Trans.instBicategory` on the
categories with translation, which is the data of `CatWithTranslation.instBicategory`
(`InducedBicategory`). -/
@[paper GL26 "lem:trans_is_2-cat" "(uniqueness)"]
theorem twoCellData_eq_ofBicategory (D : TwoCellData toTransCat.{v, u}) (hD : D.IsOverCat) :
    D = TwoCellData.ofBicategory toTransCat :=
  D.eq_ofBicategory hD

variable {X Y : CatWithTranslation.{v, u}}

/-- **Definition B.3(1)** (`def:transadjunction`): a **transadjunction** `f ⊣ g` is an
adjunction in the 2-category `Trans` (Mathlib's `Bicategory.Adjunction` in
`CatWithTranslation.instBicategory`). -/
@[paper GL26 "def:transadjunction" "(1)"]
abbrev Transadjunction (f : X ⟶ Y) (g : Y ⟶ X) :=
  Bicategory.Adjunction f g

/-- **Definition B.3(2)** (`def:transadjunction`): a **transequivalence** between `X` and `Y` is
an equivalence in the 2-category `Trans` (Mathlib's `Bicategory.Equivalence` in
`CatWithTranslation.instBicategory`). -/
@[paper GL26 "def:transadjunction" "(2)"]
abbrev Transequivalence (X Y : CatWithTranslation.{v, u}) :=
  Bicategory.Equivalence X Y

/-- An adjunction between the underlying 1-morphisms in `Trans.instBicategory` is an adjunction
in the 2-category `Trans` of the paper. -/
def adjunctionMk {f : X ⟶ Y} {g : Y ⟶ X} (A : Bicategory.Adjunction f.hom g.hom) :
    Transadjunction f g where
  unit := ⟨A.unit⟩
  counit := ⟨A.counit⟩
  left_triangle := InducedBicategory.hom₂_ext A.left_triangle
  right_triangle := InducedBicategory.hom₂_ext A.right_triangle

/-- An adjunction in the 2-category `Trans` of the paper is an adjunction between the underlying
1-morphisms in `Trans.instBicategory`. -/
def adjunctionHom {f : X ⟶ Y} {g : Y ⟶ X} (A : Transadjunction f g) :
    Bicategory.Adjunction f.hom g.hom where
  unit := A.unit.hom
  counit := A.counit.hom
  left_triangle := congrArg InducedBicategory.Hom₂.hom A.left_triangle
  right_triangle := congrArg InducedBicategory.Hom₂.hom A.right_triangle

/-- Condition (5) of **Lemma B.4** (`lem:equiv_transadj`): `(F, ξ) ⊣ (G, ζ)` is an adjunction in
the 2-category `Trans` whose unit and counit are the unit `η` and counit `ε` of the given
adjunction `adj : F ⊣ G` in `Cat`. -/
def IsAdjunctionInTrans (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.hom.F ⊣ g.hom.F) : Prop :=
  ∃ A : Transadjunction f g, A.unit.hom.τ = adj.unit ∧ A.counit.hom.τ = adj.counit

/-- Being an adjunction in the 2-category `Trans` of the paper with given unit and counit is the
same as being one in `Trans.instBicategory`, of which it is a full sub-2-category. -/
theorem isAdjunctionInTrans_iff (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.hom.F ⊣ g.hom.F) :
    IsAdjunctionInTrans f g adj ↔ Trans.IsAdjunctionInTrans f.hom g.hom adj :=
  ⟨fun ⟨A, hu, hc⟩ => ⟨adjunctionHom A, hu, hc⟩, fun ⟨A, hu, hc⟩ => ⟨adjunctionMk A, hu, hc⟩⟩

/-- The category with translation `(C, T)`. -/
abbrev of (C : Type u) [Category.{v} C] (T : C ⥤ C) [T.IsEquivalence] :
    CatWithTranslation.{v, u} where
  toTransCat := TransCat.of C T

section B4

variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {T : C ⥤ C} {T' : C' ⥤ C'}
  [T.IsEquivalence] [T'.IsEquivalence] {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T)

/-- The 1-morphism `(F, ξ) : (C, T) → (C', T')` of categories with translation. -/
abbrev homOf (F : C ⥤ C') (ξ : T ⋙ F ≅ F ⋙ T') : of C T ⟶ of C' T' :=
  InducedBicategory.mkHom (Trans.Hom.of F ξ)

/-- **Lemma B.4** (`lem:equiv_transadj`).  Let `(F, ξ) : (C, T) → (C', T')` and
`(G, ζ) : (C', T') → (C, T)` be functors of categories with translation and `adj : F ⊣ G` an
adjunction in `Cat`, with unit `η` and counit `ε`.  The following are equivalent:
(1) `(ξ, ζ⁻¹)` are mates; (2) `ε` is transnatural; (3) `η` is transnatural; (4) the Hom-set
square commutes; (5) `η` and `ε` are transnatural and `(F, G, η, ε)` is an adjunction in
`Trans`.

`C`, `C'` live in the universes of `CatWithTranslation.{v, u}`.  The form for arbitrary
endofunctors is `Trans.areMates_tfae`. -/
@[paper GL26 "lem:equiv_transadj"]
theorem areMates_tfae :
    List.TFAE [AreMates adj ξ ζ, CounitTransnatural adj ξ ζ, UnitTransnatural adj ξ ζ,
      HomSquare adj ξ ζ, IsAdjunctionInTrans (homOf F ξ) (homOf G ζ) adj] := by
  have h := Trans.areMates_tfae adj ξ ζ
  have h5 := isAdjunctionInTrans_iff (homOf F ξ) (homOf G ζ) adj
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 1 ↔ 5 := (h.out 1 5).trans h5.symm
  tfae_finish

/-- **Lemma B.5(1)** (`lem:adj_and_equiv_in_trans`) with adjunctions in the 2-category
`Trans`: there is a unique `ζ` such that `(F, ξ) ⊣ (G, ζ)` is an adjunction in `Trans` with unit
and counit those of `adj`. -/
@[paper GL26 "lem:adj_in_trans" "uniqueness, as an adjunction in Trans"]
theorem existsUnique_isAdjunctionInTrans :
    ∃! ζ : T' ⋙ G ≅ G ⋙ T, IsAdjunctionInTrans (homOf F ξ) (homOf G ζ) adj := by
  obtain ⟨ζ, hζ, huniq⟩ := existsUnique_isTransAdjunction adj ξ
  have key : ∀ ζ' : T' ⋙ G ≅ G ⋙ T, IsTransAdjunction adj ξ ζ' ↔
      IsAdjunctionInTrans (homOf F ξ) (homOf G ζ') adj := fun ζ' =>
    (Trans.isTransAdjunction_iff (Trans.Hom.of F ξ) (Trans.Hom.of G ζ') adj).trans
      (isAdjunctionInTrans_iff (homOf F ξ) (homOf G ζ') adj).symm
  exact ⟨ζ, (key ζ).1 hζ, fun ζ' h => huniq ζ' ((key ζ').2 h)⟩

end B4

/-- Non-vacuity: every category, with the identity as translation, is a category with
translation. -/
abbrev ofId (C : Cat.{v, u}) : CatWithTranslation.{v, u} where
  toTransCat := ⟨C, 𝟭 C⟩

/-- Non-vacuity of Definition B.3 in the 2-category of the paper: the identity of any category
with translation is a transadjunction and a transequivalence. -/
theorem nonempty_transadjunction_transequivalence_id (X : CatWithTranslation.{v, u}) :
    Nonempty (Transadjunction (𝟙 X) (𝟙 X)) ∧ Nonempty (Transequivalence X X) :=
  ⟨⟨Bicategory.Adjunction.id X⟩, ⟨Bicategory.Equivalence.id X⟩⟩

end CatWithTranslation

/-! ### Non-vacuity -/

/-- Every category, with the identity as translation, is an object of `Trans`. -/
abbrev TransCat.ofId (C : Cat.{v, u}) : TransCat.{v, u} := ⟨C, 𝟭 C⟩

/-- Non-vacuity of `IsAdjunctionInTrans` (condition (5) of Lemma B.4): the identity
1-morphism of any object of `Trans` is adjoint to itself in `Trans`, with unit and counit
those of `Adjunction.id`. -/
theorem isAdjunctionInTrans_id (X : TransCat.{v, u}) :
    IsAdjunctionInTrans (𝟙 X) (𝟙 X) Adjunction.id :=
  ⟨Bicategory.Adjunction.id X, rfl, rfl⟩

/-- Non-vacuity of Definition B.3: the identity of any object of `Trans` is a transadjunction
and a transequivalence. -/
theorem nonempty_transadjunction_transequivalence_id (X : TransCat.{v, u}) :
    Nonempty (Transadjunction (𝟙 X) (𝟙 X)) ∧ Nonempty (Transequivalence X X) :=
  ⟨⟨Bicategory.Adjunction.id X⟩, ⟨Bicategory.Equivalence.id X⟩⟩

/-- Non-vacuity of the hypotheses of Lemma B.4 in a non-trivial case: any adjunction
between categories with the identity translation, with the trivial `ξ`, `ζ`, is an
adjunction in `Trans`. -/
theorem isAdjunctionInTrans_ofId {C C' : Type u} [Category.{v} C] [Category.{v} C']
    {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G) :
    IsAdjunctionInTrans (Hom.of (T := 𝟭 C) (T' := 𝟭 C') F (Iso.refl F))
      (Hom.of (T := 𝟭 C') (T' := 𝟭 C) G (Iso.refl G)) adj := by
  refine ((areMates_tfae adj (T := 𝟭 C) (T' := 𝟭 C') (Iso.refl F) (Iso.refl G)).out 3 5).1 ?_
  intro c
  simp

end Trans

end RelativeFM
