/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Category.Cat
import FourierMukai.Tags.Attribute

/-!
# GL26 Definition 7.7 and Lemma 7.8: the double categories of adjunctions and the mate isomorphism

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.1
(`sec:mates`):

* **Definition 7.7** (`def:mates_double_cat`; Cheng–Gurski–Riehl, Definition 1.1): for a
  2-category `𝒯`, the double categories `𝕃Adj_𝒯` and `ℝAdj_𝒯` (`RelativeFM.lAdj`,
  `RelativeFM.rAdj`);
* **Lemma 7.8** (`lem:mates_double_cat_iso`; Kelly–Street, Proposition 2.2): the mate bijection
  of Lemma 7.2 (`lem:mates_bijection`) is an isomorphism of double categories
  `𝕃Adj_𝒯 ≅ ℝAdj_𝒯` (`RelativeFM.lAdjIsoRAdj`, with the explicit descriptions
  `lAdjIsoRAdj_hom_obj`, `lAdjIsoRAdj_hom_mapH`, `lAdjIsoRAdj_hom_mapV`, `lAdjIsoRAdj_hom_mapSq`).

Nothing is assumed.

## Main definitions
Mathlib (v4.35.0) has no double categories.  They are defined here:

* `DoubleCategory Obj`: a (strict) double category with objects `Obj`, in the unpacked form of a
  category object in `Cat` (Kelly–Street §1.1): horizontal and vertical 1-morphisms, each with
  identities and a strictly associative and unital composition, squares, horizontal and vertical
  composition of squares with identity squares, associative and unital, and the interchange law.
  The laws that compare squares whose boundaries are equal only by the category laws of the
  1-morphisms (associativity and unit laws) are stated with heterogeneous equality.
* `DoubleFunctor D E` (GL26, footnote to Lemma 7.8; Lyne, Definition 2.5): assignments on
  objects, horizontal morphisms, vertical morphisms and squares that preserve all compositions and
  identities strictly; `DoubleFunctor.id`, `DoubleFunctor.comp`.
* `DoubleIso D E`: an isomorphism in the 1-category of double categories and double functors, that
  is, two double functors whose two composites are the identity double functors.

## Implementation notes
* A 2-category `𝒯` is a Mathlib bicategory `B` with `[Bicategory.Strict B]` (unitors and
  associators are `eqToIso`s).  Composition is diagrammatic: the paper's `KF` is `F ≫ K`.
* A vertical morphism `𝒞 → 𝒟` of `𝕃Adj_𝒯` and of `ℝAdj_𝒯` is an adjunction `F ⊣ G` in `𝒯`
  with `F : 𝒞 ⟶ 𝒟`: Mathlib's `Bicategory.Adj.Hom 𝒞 𝒟` (the triple `l`, `r`, `adj : l ⊣ r`).
  Identities and composition are Mathlib's `Bicategory.Adjunction.id` and
  `Bicategory.Adjunction.comp`; that composition of adjunctions is strictly associative and unital
  in a 2-category is proved here (`AdjHom.comp_assoc`, `AdjHom.id_comp`, `AdjHom.comp_id`).
* A square of `𝕃Adj_𝒯` with horizontal boundaries `H`, `K` and vertical boundaries `F ⊣ G`,
  `F' ⊣ G'` is a 2-morphism `α : F'H ⟶ KF` (in Lean `H ≫ F' ⟶ F ≫ K`); a square of `ℝAdj_𝒯` is a
  2-morphism `β : HG ⟶ G'K` (in Lean `G ≫ H ⟶ K ≫ G'`), as in the paper.
* The composition laws are the pastings of Mathlib's `Bicategory.leftAdjointSquare` and
  `Bicategory.rightAdjointSquare`.  Mathlib draws the adjunctions horizontally, so the paper's
  *horizontal* composition (along `H`, `K`) is Mathlib's `vcomp` and the paper's *vertical*
  composition (of adjunctions) is Mathlib's `hcomp`.
* The isomorphism of Lemma 7.8 is the identity on objects, on horizontal and on vertical
  morphisms, and is the mate bijection `Bicategory.mateEquiv` (Lemma 7.2 (2),
  `lem:mates_bijection2`) on squares.  Its compatibility with the two compositions is Mathlib's
  `Bicategory.mateEquiv_vcomp` and `Bicategory.mateEquiv_hcomp` (reduction to Mathlib,
  CLAUDE.md rule 5); compatibility with the identity squares is proved here.

## Non-vacuity

`Cat` is a strict bicategory (Mathlib's `Cat.bicategory.strict`), so `lAdjIsoRAdj` applies to
`𝒯 = Cat` (`lAdjIsoRAdjCat`); every object has the identity adjunction, so both double categories
have squares.
-/

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

namespace RelativeFM

universe w₁ w₂ w₃ v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ w v u

/-! ### Double categories -/

/-- **A (strict) double category** with objects `Obj` (Kelly–Street §1.1), unpacked: horizontal
1-morphisms `Hor`, vertical 1-morphisms `Ver`, each forming a category on `Obj`; squares
`Sq f a b f'` with boundary
```
      f
  A ----> B
  |a      |b
  v       v
  A' ---> B'
      f'
```
with horizontal composition `sqHComp` (identities `sqHId a`), vertical composition `sqVComp`
(identities `sqVId f`), both associative and unital, and the interchange law.  Laws between
squares whose boundaries agree only by the laws of `Hor` and `Ver` are heterogeneous
equalities. -/
structure DoubleCategory (Obj : Type u) where
  /-- Horizontal 1-morphisms. -/
  Hor : Obj → Obj → Type v₁
  /-- Vertical 1-morphisms. -/
  Ver : Obj → Obj → Type v₂
  /-- Squares, indexed by their boundary (top, left, right, bottom). -/
  Sq : ∀ {A B A' B' : Obj}, Hor A B → Ver A A' → Ver B B' → Hor A' B' → Type w
  /-- Horizontal identities. -/
  hId : ∀ A : Obj, Hor A A
  /-- Horizontal composition. -/
  hComp : ∀ {A B C : Obj}, Hor A B → Hor B C → Hor A C
  hId_comp : ∀ {A B : Obj} (f : Hor A B), hComp (hId A) f = f
  hComp_id : ∀ {A B : Obj} (f : Hor A B), hComp f (hId B) = f
  hAssoc : ∀ {A B C D : Obj} (f : Hor A B) (g : Hor B C) (h : Hor C D),
    hComp (hComp f g) h = hComp f (hComp g h)
  /-- Vertical identities. -/
  vId : ∀ A : Obj, Ver A A
  /-- Vertical composition. -/
  vComp : ∀ {A B C : Obj}, Ver A B → Ver B C → Ver A C
  vId_comp : ∀ {A B : Obj} (a : Ver A B), vComp (vId A) a = a
  vComp_id : ∀ {A B : Obj} (a : Ver A B), vComp a (vId B) = a
  vAssoc : ∀ {A B C D : Obj} (a : Ver A B) (b : Ver B C) (c : Ver C D),
    vComp (vComp a b) c = vComp a (vComp b c)
  /-- The identity square of a vertical morphism, for horizontal composition. -/
  sqHId : ∀ {A A' : Obj} (a : Ver A A'), Sq (hId A) a a (hId A')
  /-- The identity square of a horizontal morphism, for vertical composition. -/
  sqVId : ∀ {A B : Obj} (f : Hor A B), Sq f (vId A) (vId B) f
  /-- Horizontal composition of squares. -/
  sqHComp : ∀ {A B C A' B' C' : Obj} {f : Hor A B} {g : Hor B C} {a : Ver A A'} {b : Ver B B'}
    {c : Ver C C'} {f' : Hor A' B'} {g' : Hor B' C'},
    Sq f a b f' → Sq g b c g' → Sq (hComp f g) a c (hComp f' g')
  /-- Vertical composition of squares. -/
  sqVComp : ∀ {A B A' B' A'' B'' : Obj} {f : Hor A B} {a : Ver A A'} {b : Ver B B'}
    {f' : Hor A' B'} {a' : Ver A' A''} {b' : Ver B' B''} {f'' : Hor A'' B''},
    Sq f a b f' → Sq f' a' b' f'' → Sq f (vComp a a') (vComp b b') f''
  sqHId_hComp : ∀ {A B A' B' : Obj} {f : Hor A B} {a : Ver A A'} {b : Ver B B'} {f' : Hor A' B'}
    (α : Sq f a b f'), HEq (sqHComp (sqHId a) α) α
  sqHComp_hId : ∀ {A B A' B' : Obj} {f : Hor A B} {a : Ver A A'} {b : Ver B B'} {f' : Hor A' B'}
    (α : Sq f a b f'), HEq (sqHComp α (sqHId b)) α
  sqHComp_assoc : ∀ {A B C D A' B' C' D' : Obj} {f : Hor A B} {g : Hor B C} {h : Hor C D}
    {a : Ver A A'} {b : Ver B B'} {c : Ver C C'} {d : Ver D D'} {f' : Hor A' B'} {g' : Hor B' C'}
    {h' : Hor C' D'} (α : Sq f a b f') (β : Sq g b c g') (γ : Sq h c d h'),
    HEq (sqHComp (sqHComp α β) γ) (sqHComp α (sqHComp β γ))
  sqVId_vComp : ∀ {A B A' B' : Obj} {f : Hor A B} {a : Ver A A'} {b : Ver B B'} {f' : Hor A' B'}
    (α : Sq f a b f'), HEq (sqVComp (sqVId f) α) α
  sqVComp_vId : ∀ {A B A' B' : Obj} {f : Hor A B} {a : Ver A A'} {b : Ver B B'} {f' : Hor A' B'}
    (α : Sq f a b f'), HEq (sqVComp α (sqVId f')) α
  sqVComp_assoc : ∀ {A B A₁ B₁ A₂ B₂ A₃ B₃ : Obj} {f : Hor A B} {f₁ : Hor A₁ B₁}
    {f₂ : Hor A₂ B₂} {f₃ : Hor A₃ B₃} {a : Ver A A₁} {a₁ : Ver A₁ A₂} {a₂ : Ver A₂ A₃}
    {b : Ver B B₁} {b₁ : Ver B₁ B₂} {b₂ : Ver B₂ B₃}
    (α : Sq f a b f₁) (β : Sq f₁ a₁ b₁ f₂) (γ : Sq f₂ a₂ b₂ f₃),
    HEq (sqVComp (sqVComp α β) γ) (sqVComp α (sqVComp β γ))
  /-- The interchange law. -/
  interchange : ∀ {A B C A' B' C' A'' B'' C'' : Obj} {f : Hor A B} {g : Hor B C}
    {a : Ver A A'} {b : Ver B B'} {c : Ver C C'} {f' : Hor A' B'} {g' : Hor B' C'}
    {a' : Ver A' A''} {b' : Ver B' B''} {c' : Ver C' C''} {f'' : Hor A'' B''} {g'' : Hor B'' C''}
    (α : Sq f a b f') (β : Sq g b c g') (γ : Sq f' a' b' f'') (δ : Sq g' b' c' g''),
    sqVComp (sqHComp α β) (sqHComp γ δ) = sqHComp (sqVComp α γ) (sqVComp β δ)
  sqHId_vComp : ∀ {A A' A'' : Obj} (a : Ver A A') (a' : Ver A' A''),
    sqHId (vComp a a') = sqVComp (sqHId a) (sqHId a')
  sqVId_hComp : ∀ {A B C : Obj} (f : Hor A B) (g : Hor B C),
    sqVId (hComp f g) = sqHComp (sqVId f) (sqVId g)
  sqHId_vId : ∀ A : Obj, sqHId (vId A) = sqVId (hId A)

namespace DoubleCategory

variable {Obj : Type u} (D : DoubleCategory.{v₁, v₂, w} Obj)

/-- The category of objects and horizontal morphisms of a double category. -/
@[reducible] def horCategory : Category.{v₁} Obj where
  Hom := D.Hor
  id := D.hId
  comp := D.hComp
  id_comp := D.hId_comp
  comp_id := D.hComp_id
  assoc := D.hAssoc

/-- The category of objects and vertical morphisms of a double category. -/
@[reducible] def verCategory : Category.{v₂} Obj where
  Hom := D.Ver
  id := D.vId
  comp := D.vComp
  id_comp := D.vId_comp
  comp_id := D.vComp_id
  assoc := D.vAssoc

end DoubleCategory

/-- **A double functor** (GL26, footnote to Lemma 7.8; Lyne, Definition 2.5): assignments on
objects, horizontal morphisms, vertical morphisms and squares, compatible with domains and
codomains (by typing) and preserving all compositions and identities strictly. -/
structure DoubleFunctor {Obj : Type u₁} {Obj' : Type u₂} (D : DoubleCategory.{v₁, v₂, w₁} Obj)
    (E : DoubleCategory.{v₃, v₄, w₂} Obj') where
  /-- The map on objects. -/
  obj : Obj → Obj'
  /-- The map on horizontal morphisms. -/
  mapH : ∀ {A B : Obj}, D.Hor A B → E.Hor (obj A) (obj B)
  /-- The map on vertical morphisms. -/
  mapV : ∀ {A B : Obj}, D.Ver A B → E.Ver (obj A) (obj B)
  /-- The map on squares. -/
  mapSq : ∀ {A B A' B' : Obj} {f : D.Hor A B} {a : D.Ver A A'} {b : D.Ver B B'}
    {f' : D.Hor A' B'}, D.Sq f a b f' → E.Sq (mapH f) (mapV a) (mapV b) (mapH f')
  mapH_id : ∀ A : Obj, mapH (D.hId A) = E.hId (obj A)
  mapH_comp : ∀ {A B C : Obj} (f : D.Hor A B) (g : D.Hor B C),
    mapH (D.hComp f g) = E.hComp (mapH f) (mapH g)
  mapV_id : ∀ A : Obj, mapV (D.vId A) = E.vId (obj A)
  mapV_comp : ∀ {A B C : Obj} (a : D.Ver A B) (b : D.Ver B C),
    mapV (D.vComp a b) = E.vComp (mapV a) (mapV b)
  mapSq_hId : ∀ {A A' : Obj} (a : D.Ver A A'), HEq (mapSq (D.sqHId a)) (E.sqHId (mapV a))
  mapSq_vId : ∀ {A B : Obj} (f : D.Hor A B), HEq (mapSq (D.sqVId f)) (E.sqVId (mapH f))
  mapSq_hComp : ∀ {A B C A' B' C' : Obj} {f : D.Hor A B} {g : D.Hor B C} {a : D.Ver A A'}
    {b : D.Ver B B'} {c : D.Ver C C'} {f' : D.Hor A' B'} {g' : D.Hor B' C'}
    (α : D.Sq f a b f') (β : D.Sq g b c g'),
    HEq (mapSq (D.sqHComp α β)) (E.sqHComp (mapSq α) (mapSq β))
  mapSq_vComp : ∀ {A B A' B' A'' B'' : Obj} {f : D.Hor A B} {a : D.Ver A A'} {b : D.Ver B B'}
    {f' : D.Hor A' B'} {a' : D.Ver A' A''} {b' : D.Ver B' B''} {f'' : D.Hor A'' B''}
    (α : D.Sq f a b f') (β : D.Sq f' a' b' f''),
    HEq (mapSq (D.sqVComp α β)) (E.sqVComp (mapSq α) (mapSq β))

namespace DoubleFunctor

/-- The identity double functor. -/
@[simps] def id {Obj : Type u} (D : DoubleCategory.{v₁, v₂, w} Obj) : DoubleFunctor D D where
  obj A := A
  mapH f := f
  mapV a := a
  mapSq α := α
  mapH_id _ := rfl
  mapH_comp _ _ := rfl
  mapV_id _ := rfl
  mapV_comp _ _ := rfl
  mapSq_hId _ := HEq.rfl
  mapSq_vId _ := HEq.rfl
  mapSq_hComp _ _ := HEq.rfl
  mapSq_vComp _ _ := HEq.rfl

/-- A double functor sends heterogeneously equal squares to heterogeneously equal squares. -/
lemma mapSq_heq {Obj : Type u₁} {Obj' : Type u₂} {D : DoubleCategory.{v₁, v₂, w₁} Obj}
    {E : DoubleCategory.{v₃, v₄, w₂} Obj'} (G : DoubleFunctor D E) {A B A' B' : Obj}
    {f f₂ : D.Hor A B} {a a₂ : D.Ver A A'} {b b₂ : D.Ver B B'} {f' f'₂ : D.Hor A' B'}
    (hf : f = f₂) (ha : a = a₂) (hb : b = b₂) (hf' : f' = f'₂)
    {α : D.Sq f a b f'} {α₂ : D.Sq f₂ a₂ b₂ f'₂} (h : HEq α α₂) :
    HEq (G.mapSq α) (G.mapSq α₂) := by
  subst hf ha hb hf'
  cases h
  rfl

/-- Composition of double functors. -/
@[simps] def comp {Obj₁ : Type u₁} {Obj₂ : Type u₂} {Obj₃ : Type u₃}
    {D : DoubleCategory.{v₁, v₂, w₁} Obj₁} {E : DoubleCategory.{v₃, v₄, w₂} Obj₂}
    {F : DoubleCategory.{v₅, v₆, w₃} Obj₃} (G : DoubleFunctor D E) (H : DoubleFunctor E F) :
    DoubleFunctor D F where
  obj A := H.obj (G.obj A)
  mapH f := H.mapH (G.mapH f)
  mapV a := H.mapV (G.mapV a)
  mapSq α := H.mapSq (G.mapSq α)
  mapH_id A := by rw [G.mapH_id, H.mapH_id]
  mapH_comp f g := by rw [G.mapH_comp, H.mapH_comp]
  mapV_id A := by rw [G.mapV_id, H.mapV_id]
  mapV_comp a b := by rw [G.mapV_comp, H.mapV_comp]
  mapSq_hId a :=
    (H.mapSq_heq (G.mapH_id _) rfl rfl (G.mapH_id _) (G.mapSq_hId a)).trans (H.mapSq_hId _)
  mapSq_vId f :=
    (H.mapSq_heq rfl (G.mapV_id _) (G.mapV_id _) rfl (G.mapSq_vId f)).trans (H.mapSq_vId _)
  mapSq_hComp α β :=
    (H.mapSq_heq (G.mapH_comp _ _) rfl rfl (G.mapH_comp _ _) (G.mapSq_hComp α β)).trans
      (H.mapSq_hComp _ _)
  mapSq_vComp α β :=
    (H.mapSq_heq rfl (G.mapV_comp _ _) (G.mapV_comp _ _) rfl (G.mapSq_vComp α β)).trans
      (H.mapSq_vComp _ _)

end DoubleFunctor

/-- **An isomorphism of double categories** (GL26, footnote to Lemma 7.8): an isomorphism in the
1-category of double categories and double functors, i.e. two double functors whose composites
are the identity double functors. -/
structure DoubleIso {Obj : Type u₁} {Obj' : Type u₂} (D : DoubleCategory.{v₁, v₂, w₁} Obj)
    (E : DoubleCategory.{v₃, v₄, w₂} Obj') where
  /-- The double functor. -/
  hom : DoubleFunctor D E
  /-- Its inverse. -/
  inv : DoubleFunctor E D
  hom_inv_id : hom.comp inv = DoubleFunctor.id D
  inv_hom_id : inv.comp hom = DoubleFunctor.id E

/-! ### Adjunctions in a 2-category compose strictly -/

section Strict

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- In a 2-category, the associator is the transport along associativity. -/
lemma eqToHom_assoc {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    eqToHom (Strict.assoc f g h) = (α_ f g h).hom := by
  rw [Strict.associator_eqToIso]; rfl

/-- In a 2-category, the left unitor is the transport along the left unit law. -/
lemma eqToHom_id_comp {a b : B} (f : a ⟶ b) : eqToHom (Strict.id_comp f) = (λ_ f).hom := by
  rw [Strict.leftUnitor_eqToIso]; rfl

/-- In a 2-category, the right unitor is the transport along the right unit law. -/
lemma eqToHom_comp_id {a b : B} (f : a ⟶ b) : eqToHom (Strict.comp_id f) = (ρ_ f).hom := by
  rw [Strict.rightUnitor_eqToIso]; rfl

namespace AdjHom

/-- The identity adjunction `𝟙 ⊣ 𝟙`, as a vertical morphism. -/
abbrev id (a : B) : Adj.Hom a a := ⟨Adjunction.id a⟩

/-- The composite adjunction `F ≫ F' ⊣ G' ≫ G` (Mathlib's `Bicategory.Adjunction.comp`), as a
vertical morphism. -/
abbrev comp {a b c : B} (x : Adj.Hom a b) (y : Adj.Hom b c) : Adj.Hom a c := ⟨x.adj.comp y.adj⟩

omit [Bicategory.Strict B] in
/-- Two adjunctions are equal when their left adjoints, their right adjoints, their units and
their counits are. -/
lemma ext {a b : B} {x y : Adj.Hom a b} (hl : x.l = y.l) (hr : x.r = y.r)
    (hu : x.adj.unit ≫ eqToHom (by rw [hl, hr]) = y.adj.unit)
    (hc : eqToHom (by rw [hl, hr]) ≫ y.adj.counit = x.adj.counit) : x = y := by
  obtain ⟨adj⟩ := x
  obtain ⟨adj'⟩ := y
  dsimp only at hl hr
  subst hl hr
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu hc
  congr 1
  exact Adjunction.ext hu hc.symm

lemma id_comp {a b : B} (x : Adj.Hom a b) : comp (id a) x = x := by
  refine ext (Strict.id_comp _) (Strict.comp_id _) ?_ ?_
  · have key : eqToHom (by rw [Strict.id_comp, Strict.comp_id] :
        (𝟙 a ≫ x.l) ≫ (x.r ≫ 𝟙 a) = x.l ≫ x.r) = (λ_ x.l).hom ▷ _ ≫ _ ◁ (ρ_ x.r).hom := by
      simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, Strict.associator_eqToIso]
    rw [key]
    dsimp [Adjunction.comp, Adjunction.id]
    bicategory
  · have key : eqToHom (by rw [Strict.id_comp, Strict.comp_id] :
        (x.r ≫ 𝟙 a) ≫ (𝟙 a ≫ x.l) = x.r ≫ x.l) = (ρ_ x.r).hom ▷ _ ≫ _ ◁ (λ_ x.l).hom := by
      simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, Strict.associator_eqToIso]
    rw [key]
    dsimp [Adjunction.comp, Adjunction.id]
    bicategory

lemma comp_id {a b : B} (x : Adj.Hom a b) : comp x (id b) = x := by
  refine ext (Strict.comp_id _) (Strict.id_comp _) ?_ ?_
  · have key : eqToHom (by rw [Strict.id_comp, Strict.comp_id] :
        (x.l ≫ 𝟙 b) ≫ (𝟙 b ≫ x.r) = x.l ≫ x.r) = (ρ_ x.l).hom ▷ _ ≫ _ ◁ (λ_ x.r).hom := by
      simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, Strict.associator_eqToIso]
    rw [key]
    dsimp [Adjunction.comp, Adjunction.id]
    bicategory
  · have key : eqToHom (by rw [Strict.id_comp, Strict.comp_id] :
        (𝟙 b ≫ x.r) ≫ (x.l ≫ 𝟙 b) = x.r ≫ x.l) = (λ_ x.r).hom ▷ _ ≫ _ ◁ (ρ_ x.l).hom := by
      simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, Strict.associator_eqToIso]
    rw [key]
    dsimp [Adjunction.comp, Adjunction.id]
    bicategory

lemma comp_assoc {a b c d : B} (x : Adj.Hom a b) (y : Adj.Hom b c) (z : Adj.Hom c d) :
    comp (comp x y) z = comp x (comp y z) := by
  refine ext (Strict.assoc _ _ _) (Strict.assoc _ _ _).symm ?_ ?_
  · have key : eqToHom (by simp only [Strict.assoc] :
        ((x.l ≫ y.l) ≫ z.l) ≫ (z.r ≫ y.r ≫ x.r) = (x.l ≫ y.l ≫ z.l) ≫ ((z.r ≫ y.r) ≫ x.r)) =
        (α_ x.l y.l z.l).hom ▷ _ ≫ _ ◁ (α_ z.r y.r x.r).inv := by
      simp [Strict.associator_eqToIso]
    rw [key]
    dsimp [Adjunction.comp]
    bicategory
  · have key : eqToHom (by simp only [Strict.assoc] :
        (z.r ≫ y.r ≫ x.r) ≫ ((x.l ≫ y.l) ≫ z.l) = ((z.r ≫ y.r) ≫ x.r) ≫ (x.l ≫ y.l ≫ z.l)) =
        (α_ z.r y.r x.r).inv ▷ _ ≫ _ ◁ (α_ x.l y.l z.l).hom := by
      simp [Strict.associator_eqToIso]
    rw [key]
    dsimp [Adjunction.comp]
    bicategory

end AdjHom

omit [Bicategory.Strict B] in
/-- Two 2-morphisms with propositionally equal boundaries are heterogeneously equal when they
differ by conjugation with 2-morphisms that are the transports along the boundary equalities. -/
lemma heq_of_conj {a b : B} {p q p' q' : a ⟶ b} {x : p ⟶ q} {y : p' ⟶ q'} (hp : p = p')
    (hq : q = q') (s : p ⟶ p') (t : q' ⟶ q) (hs : s = eqToHom hp) (ht : t = eqToHom hq.symm)
    (h : x = s ≫ y ≫ t) : HEq x y := by
  subst hs ht
  exact (conj_eqToHom_iff_heq _ _ hp hq).mp h

/-! ### Definition 7.7: the double categories `𝕃Adj` and `ℝAdj` -/

variable (B)

/-- **Definition 7.7** (`def:mates_double_cat`), `𝕃Adj_𝒯`: the double category whose objects and
horizontal morphisms are those of the 2-category `𝒯 = B`, whose vertical morphisms are the
adjunctions `F ⊣ G` in `𝒯` (in the direction of `F`), and whose squares with boundary
`H`, `F ⊣ G`, `F' ⊣ G'`, `K` are the 2-morphisms `α : F'H ⟶ KF` (in Lean `H ≫ F' ⟶ F ≫ K`).
Horizontal and vertical composition of squares are the pastings in `𝒯` (Mathlib's
`leftAdjointSquare.vcomp` and `leftAdjointSquare.hcomp`, which draws adjunctions horizontally). -/
@[paper GL26 "def:mates_double_cat" "(LAdj)"]
def lAdj : DoubleCategory.{v, max v w, w} B where
  Hor a b := a ⟶ b
  Ver a b := Adj.Hom a b
  Sq f x y f' := f ≫ y.l ⟶ x.l ≫ f'
  hId a := 𝟙 a
  hComp f g := f ≫ g
  hId_comp := Strict.id_comp
  hComp_id := Strict.comp_id
  hAssoc := Strict.assoc
  vId := AdjHom.id
  vComp := AdjHom.comp
  vId_comp := AdjHom.id_comp
  vComp_id := AdjHom.comp_id
  vAssoc := AdjHom.comp_assoc
  sqHId x := (λ_ x.l).hom ≫ (ρ_ x.l).inv
  sqVId f := (ρ_ f).hom ≫ (λ_ f).inv
  sqHComp α β := leftAdjointSquare.vcomp α β
  sqVComp α β := leftAdjointSquare.hcomp α β
  sqHId_hComp {_ _ _ _ f x y f'} α :=
    heq_of_conj (by rw [Strict.id_comp]) (by rw [Strict.id_comp]) ((λ_ f).hom ▷ y.l)
      (x.l ◁ (λ_ f').inv) (by simp [Strict.leftUnitor_eqToIso])
      (by simp [Strict.leftUnitor_eqToIso])
      (by dsimp only [leftAdjointSquare.vcomp]; bicategory)
  sqHComp_hId {_ _ _ _ f x y f'} α :=
    heq_of_conj (by rw [Strict.comp_id]) (by rw [Strict.comp_id]) ((ρ_ f).hom ▷ y.l)
      (x.l ◁ (ρ_ f').inv) (by simp [Strict.rightUnitor_eqToIso])
      (by simp [Strict.rightUnitor_eqToIso])
      (by dsimp only [leftAdjointSquare.vcomp]; bicategory)
  sqHComp_assoc {_ _ _ _ _ _ _ _ f g h x _ _ t f' g' h'} α β γ :=
    heq_of_conj (by simp only [Strict.assoc]) (by simp only [Strict.assoc]) ((α_ f g h).hom ▷ t.l)
      (x.l ◁ (α_ f' g' h').inv) (by simp [Strict.associator_eqToIso])
      (by simp [Strict.associator_eqToIso])
      (by dsimp only [leftAdjointSquare.vcomp]; bicategory)
  sqVId_vComp {_ _ _ _ f x y f'} α :=
    heq_of_conj (by simp only [Strict.id_comp]) (by simp only [Strict.id_comp])
      (f ◁ (λ_ y.l).hom) ((λ_ x.l).inv ▷ f') (by simp [Strict.leftUnitor_eqToIso])
      (by simp [Strict.leftUnitor_eqToIso])
      (by dsimp only [leftAdjointSquare.hcomp]; bicategory)
  sqVComp_vId {_ _ _ _ f x y f'} α :=
    heq_of_conj (by simp only [Strict.comp_id]) (by simp only [Strict.comp_id])
      (f ◁ (ρ_ y.l).hom) ((ρ_ x.l).inv ▷ f') (by simp [Strict.rightUnitor_eqToIso])
      (by simp [Strict.rightUnitor_eqToIso])
      (by dsimp only [leftAdjointSquare.hcomp]; bicategory)
  sqVComp_assoc {_ _ _ _ _ _ _ _ f _ _ f₃ x x₁ x₂ y y₁ y₂} α β γ :=
    heq_of_conj (by simp only [Strict.assoc]) (by simp only [Strict.assoc])
      (f ◁ (α_ y.l y₁.l y₂.l).hom) ((α_ x.l x₁.l x₂.l).inv ▷ f₃)
      (by simp [Strict.associator_eqToIso]) (by simp [Strict.associator_eqToIso])
      (by dsimp only [leftAdjointSquare.hcomp]; bicategory)
  interchange α β γ δ :=
    (leftAdjointSquare.comp_hvcomp α γ β δ).symm.trans (leftAdjointSquare.comp_vhcomp α γ β δ)
  sqHId_vComp x x' := by dsimp only [leftAdjointSquare.hcomp]; bicategory
  sqVId_hComp f g := by dsimp only [leftAdjointSquare.vcomp]; bicategory
  sqHId_vId a := by bicategory

/-- **Definition 7.7** (`def:mates_double_cat`), `ℝAdj_𝒯`: the double category with the same
objects, horizontal morphisms and vertical morphisms as `𝕃Adj_𝒯`, whose squares with boundary
`H`, `F ⊣ G`, `F' ⊣ G'`, `K` are the 2-morphisms `β : HG ⟶ G'K` (in Lean `G ≫ H ⟶ K ≫ G'`).
Horizontal and vertical composition of squares are the pastings in `𝒯` (Mathlib's
`rightAdjointSquare.vcomp` and `rightAdjointSquare.hcomp`). -/
@[paper GL26 "def:mates_double_cat" "(RAdj)"]
def rAdj : DoubleCategory.{v, max v w, w} B where
  Hor a b := a ⟶ b
  Ver a b := Adj.Hom a b
  Sq f x y f' := x.r ≫ f ⟶ f' ≫ y.r
  hId a := 𝟙 a
  hComp f g := f ≫ g
  hId_comp := Strict.id_comp
  hComp_id := Strict.comp_id
  hAssoc := Strict.assoc
  vId := AdjHom.id
  vComp := AdjHom.comp
  vId_comp := AdjHom.id_comp
  vComp_id := AdjHom.comp_id
  vAssoc := AdjHom.comp_assoc
  sqHId x := (ρ_ x.r).hom ≫ (λ_ x.r).inv
  sqVId f := (λ_ f).hom ≫ (ρ_ f).inv
  sqHComp α β := rightAdjointSquare.vcomp α β
  sqVComp α β := rightAdjointSquare.hcomp α β
  sqHId_hComp {_ _ _ _ f x y f'} α :=
    heq_of_conj (by rw [Strict.id_comp]) (by rw [Strict.id_comp]) (x.r ◁ (λ_ f).hom)
      ((λ_ f').inv ▷ y.r) (by simp [Strict.leftUnitor_eqToIso])
      (by simp [Strict.leftUnitor_eqToIso])
      (by dsimp only [rightAdjointSquare.vcomp]; bicategory)
  sqHComp_hId {_ _ _ _ f x y f'} α :=
    heq_of_conj (by rw [Strict.comp_id]) (by rw [Strict.comp_id]) (x.r ◁ (ρ_ f).hom)
      ((ρ_ f').inv ▷ y.r) (by simp [Strict.rightUnitor_eqToIso])
      (by simp [Strict.rightUnitor_eqToIso])
      (by dsimp only [rightAdjointSquare.vcomp]; bicategory)
  sqHComp_assoc {_ _ _ _ _ _ _ _ f g h x _ _ t f' g' h'} α β γ :=
    heq_of_conj (by simp only [Strict.assoc]) (by simp only [Strict.assoc]) (x.r ◁ (α_ f g h).hom)
      ((α_ f' g' h').inv ▷ t.r) (by simp [Strict.associator_eqToIso])
      (by simp [Strict.associator_eqToIso])
      (by dsimp only [rightAdjointSquare.vcomp]; bicategory)
  sqVId_vComp {_ _ _ _ f x y f'} α :=
    heq_of_conj (by simp only [Strict.comp_id]) (by simp only [Strict.comp_id])
      ((ρ_ x.r).hom ▷ f) (f' ◁ (ρ_ y.r).inv) (by simp [Strict.rightUnitor_eqToIso])
      (by simp [Strict.rightUnitor_eqToIso])
      (by dsimp only [rightAdjointSquare.hcomp]; bicategory)
  sqVComp_vId {_ _ _ _ f x y f'} α :=
    heq_of_conj (by simp only [Strict.id_comp]) (by simp only [Strict.id_comp])
      ((λ_ x.r).hom ▷ f) (f' ◁ (λ_ y.r).inv) (by simp [Strict.leftUnitor_eqToIso])
      (by simp [Strict.leftUnitor_eqToIso])
      (by dsimp only [rightAdjointSquare.hcomp]; bicategory)
  sqVComp_assoc {_ _ _ _ _ _ _ _ f _ _ f₃ x x₁ x₂ y y₁ y₂} α β γ :=
    heq_of_conj (by simp only [Strict.assoc]) (by simp only [Strict.assoc])
      ((α_ x₂.r x₁.r x.r).inv ▷ f) (f₃ ◁ (α_ y₂.r y₁.r y.r).hom)
      (by simp [Strict.associator_eqToIso]) (by simp [Strict.associator_eqToIso])
      (by dsimp only [rightAdjointSquare.hcomp]; bicategory)
  interchange α β γ δ :=
    (rightAdjointSquare.comp_hvcomp α γ β δ).symm.trans (rightAdjointSquare.comp_vhcomp α γ β δ)
  sqHId_vComp x x' := by dsimp only [rightAdjointSquare.hcomp]; bicategory
  sqVId_hComp f g := by dsimp only [rightAdjointSquare.vcomp]; bicategory
  sqHId_vId a := by bicategory

/-! ### Lemma 7.8: the mate isomorphism -/

omit [Bicategory.Strict B] in
/-- The mate of the identity square of a horizontal morphism is the identity square. -/
lemma mateEquiv_id_square {a b : B} (f : a ⟶ b) :
    mateEquiv (Adjunction.id a) (Adjunction.id b) ((ρ_ f).hom ≫ (λ_ f).inv) =
      (λ_ f).hom ≫ (ρ_ f).inv := by
  rw [mateEquiv_apply']
  dsimp only [Adjunction.id]
  bicategory

/-- The double functor `𝕃Adj_𝒯 ⥤ ℝAdj_𝒯` of Lemma 7.8: the identity on objects, horizontal and
vertical morphisms, and `α ↦ ᾱ` (the right mate, `Bicategory.mateEquiv`) on squares. -/
def mateDoubleFunctor : DoubleFunctor (lAdj B) (rAdj B) where
  obj a := a
  mapH f := f
  mapV x := x
  mapSq {_ _ _ _ _ x y _} α := mateEquiv x.adj y.adj α
  mapH_id _ := rfl
  mapH_comp _ _ := rfl
  mapV_id _ := rfl
  mapV_comp _ _ := rfl
  mapSq_hId x := heq_of_eq (mateEquiv_leftUnitor_hom_rightUnitor_inv x.adj)
  mapSq_vId f := heq_of_eq (mateEquiv_id_square B f)
  mapSq_hComp {_ _ _ _ _ _ _ _ x y z _ _} α β :=
    heq_of_eq (mateEquiv_vcomp x.adj y.adj z.adj α β)
  mapSq_vComp {_ _ _ _ _ _ _ x y _ x' y' _} α β :=
    heq_of_eq (mateEquiv_hcomp x.adj y.adj x'.adj y'.adj α β)

/-- The double functor `ℝAdj_𝒯 ⥤ 𝕃Adj_𝒯` of Lemma 7.8: the identity on objects, horizontal and
vertical morphisms, and `β ↦ β̄` (the left mate, the inverse of `Bicategory.mateEquiv`) on
squares. -/
def mateInvDoubleFunctor : DoubleFunctor (rAdj B) (lAdj B) where
  obj a := a
  mapH f := f
  mapV x := x
  mapSq {_ _ _ _ _ x y _} β := (mateEquiv x.adj y.adj).symm β
  mapH_id _ := rfl
  mapH_comp _ _ := rfl
  mapV_id _ := rfl
  mapV_comp _ _ := rfl
  mapSq_hId x := heq_of_eq <| (Equiv.symm_apply_eq _).2
    (mateEquiv_leftUnitor_hom_rightUnitor_inv x.adj).symm
  mapSq_vId f := heq_of_eq <| (Equiv.symm_apply_eq _).2 (mateEquiv_id_square B f).symm
  mapSq_hComp {_ _ _ _ _ _ _ _ x y z _ _} α β := heq_of_eq <| (Equiv.symm_apply_eq _).2 <| by
    exact ((mateEquiv_vcomp x.adj y.adj z.adj _ _).trans
      (congrArg₂ (fun a b => rightAdjointSquare.vcomp a b) (Equiv.apply_symm_apply _ α)
        (Equiv.apply_symm_apply _ β))).symm
  mapSq_vComp {_ _ _ _ _ _ _ x y _ x' y' _} α β := heq_of_eq <| (Equiv.symm_apply_eq _).2 <| by
    exact ((mateEquiv_hcomp x.adj y.adj x'.adj y'.adj _ _).trans
      (congrArg₂ (fun a b => rightAdjointSquare.hcomp a b) (Equiv.apply_symm_apply _ α)
        (Equiv.apply_symm_apply _ β))).symm

/-- **Lemma 7.8** (`lem:mates_double_cat_iso`; Kelly–Street, Proposition 2.2): for a 2-category
`𝒯 = B`, the mate bijection of Lemma 7.2 (`lem:mates_bijection`) induces an isomorphism of double
categories `𝕃Adj_𝒯 ≅ ℝAdj_𝒯`.  It is the identity on objects, horizontal morphisms and vertical
morphisms (`lAdjIsoRAdj_hom_obj`, `lAdjIsoRAdj_hom_mapH`, `lAdjIsoRAdj_hom_mapV`), and Mathlib's
`Bicategory.mateEquiv` on squares (`lAdjIsoRAdj_hom_mapSq`); in particular the mate correspondence
commutes with horizontal and vertical pasting and preserves identity squares. -/
@[paper GL26 "lem:mates_double_cat_iso", paper KS74 "2.2"]
def lAdjIsoRAdj : DoubleIso (lAdj B) (rAdj B) where
  hom := mateDoubleFunctor B
  inv := mateInvDoubleFunctor B
  hom_inv_id := by
    dsimp only [DoubleFunctor.comp, DoubleFunctor.id, mateDoubleFunctor, mateInvDoubleFunctor]
    congr
    funext _ _ _ _ _ _ _ _ α
    exact Equiv.symm_apply_apply _ α
  inv_hom_id := by
    dsimp only [DoubleFunctor.comp, DoubleFunctor.id, mateDoubleFunctor, mateInvDoubleFunctor]
    congr
    funext _ _ _ _ _ _ _ _ β
    exact Equiv.apply_symm_apply _ β

variable {B}

/-- The isomorphism of Lemma 7.8 is the identity on objects. -/
@[simp] lemma lAdjIsoRAdj_hom_obj (a : B) : (lAdjIsoRAdj B).hom.obj a = a := rfl

/-- The isomorphism of Lemma 7.8 is the identity on horizontal morphisms. -/
@[simp] lemma lAdjIsoRAdj_hom_mapH {a b : B} (f : a ⟶ b) : (lAdjIsoRAdj B).hom.mapH f = f := rfl

/-- The isomorphism of Lemma 7.8 is the identity on vertical morphisms (adjunctions). -/
@[simp] lemma lAdjIsoRAdj_hom_mapV {a b : B} (x : Adj.Hom a b) :
    (lAdjIsoRAdj B).hom.mapV x = x := rfl

/-- The isomorphism of Lemma 7.8 is the mate bijection on squares: a 2-morphism
`α : F'H ⟶ KF` is sent to its right mate `ᾱ : HG ⟶ G'K` (Lemma 7.2 (2), `lem:mates_bijection2`,
Mathlib's `Bicategory.mateEquiv`). -/
lemma lAdjIsoRAdj_hom_mapSq {a b a' b' : B} {f : a ⟶ b} {x : Adj.Hom a a'} {y : Adj.Hom b b'}
    {f' : a' ⟶ b'} (α : f ≫ y.l ⟶ x.l ≫ f') :
    (lAdjIsoRAdj B).hom.mapSq (D := lAdj B) (E := rAdj B) α = mateEquiv x.adj y.adj α := rfl

/-- The inverse of the isomorphism of Lemma 7.8 sends a 2-morphism `β : HG ⟶ G'K` to its left
mate `β̄ : F'H ⟶ KF`. -/
lemma lAdjIsoRAdj_inv_mapSq {a b a' b' : B} {f : a ⟶ b} {x : Adj.Hom a a'} {y : Adj.Hom b b'}
    {f' : a' ⟶ b'} (β : x.r ≫ f ⟶ f' ≫ y.r) :
    (lAdjIsoRAdj B).inv.mapSq (D := rAdj B) (E := lAdj B) β = (mateEquiv x.adj y.adj).symm β := rfl

/-- **Lemma 7.8, horizontal pasting**: the right mate of a horizontal pasting of squares of
left adjoints is the horizontal pasting of the right mates (the instance of
`DoubleFunctor.mapSq_hComp` for `lAdjIsoRAdj`; Mathlib's `mateEquiv_vcomp`). -/
theorem mateEquiv_sqHComp {a b c a' b' c' : B} {f : a ⟶ b} {g : b ⟶ c} {x : Adj.Hom a a'}
    {y : Adj.Hom b b'} {z : Adj.Hom c c'} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (α : f ≫ y.l ⟶ x.l ≫ f') (β : g ≫ z.l ⟶ y.l ≫ g') :
    mateEquiv x.adj z.adj ((lAdj B).sqHComp (f := f) (g := g) (a := x) (b := y) (c := z) α β) =
      (rAdj B).sqHComp (f := f) (g := g) (a := x) (b := y) (c := z)
        (mateEquiv x.adj y.adj α) (mateEquiv y.adj z.adj β) :=
  mateEquiv_vcomp x.adj y.adj z.adj α β

/-- **Lemma 7.8, vertical pasting**: the right mate of a vertical pasting of squares of left
adjoints, with respect to the composite adjunctions, is the vertical pasting of the right mates
(the instance of `DoubleFunctor.mapSq_vComp` for `lAdjIsoRAdj`; Mathlib's `mateEquiv_hcomp`). -/
theorem mateEquiv_sqVComp {a b a' b' a'' b'' : B} {f : a ⟶ b} {x : Adj.Hom a a'}
    {y : Adj.Hom b b'} {f' : a' ⟶ b'} {x' : Adj.Hom a' a''} {y' : Adj.Hom b' b''}
    {f'' : a'' ⟶ b''} (α : f ≫ y.l ⟶ x.l ≫ f') (β : f' ≫ y'.l ⟶ x'.l ≫ f'') :
    mateEquiv (x.adj.comp x'.adj) (y.adj.comp y'.adj)
        ((lAdj B).sqVComp (f := f) (a := x) (b := y) (f' := f') (a' := x') (b' := y') α β) =
      (rAdj B).sqVComp (f := f) (a := x) (b := y) (f' := f') (a' := x') (b' := y')
        (mateEquiv x.adj y.adj α) (mateEquiv x'.adj y'.adj β) :=
  mateEquiv_hcomp x.adj y.adj x'.adj y'.adj α β

end Strict

/-! ### Non-vacuity -/

/-- Lemma 7.8 applies to the 2-category of categories: `Cat` is a strict bicategory. -/
@[paper GL26 "lem:mates_double_cat_iso" "for Cat"]
def lAdjIsoRAdjCat : DoubleIso (lAdj Cat.{v, u}) (rAdj Cat.{v, u}) := lAdjIsoRAdj _

/-- Both double categories have vertical morphisms and squares at every object: the identity
adjunction and its identity square. -/
example {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (a : B) :
    (lAdj B).Sq (𝟙 a) (AdjHom.id a) (AdjHom.id a) (𝟙 a) :=
  (lAdj B).sqHId (AdjHom.id a)

end RelativeFM
