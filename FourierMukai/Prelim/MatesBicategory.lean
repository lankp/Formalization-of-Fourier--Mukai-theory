/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.MatesCalculus
import FourierMukai.Prelim.TriangTwoCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The calculus of mates in a 2-category

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.1
(`sec:mates`): the results on mates that the paper states in an arbitrary 2-category `𝒯`
(Setup 7.1, `setup:mates`), for an arbitrary bicategory, and their instances for `𝒯 = Triang`
(Definition B.8, `FourierMukai/Prelim/TriangTwoCategory.lean`).  Lemma-Definition 7.10 and
Lemma 7.11 are in `FourierMukai/Prelim/AdjointEquivalenceBicategory.lean`, Definition 7.7 and
Lemma 7.8 in `FourierMukai/Prelim/MatesDouble.lean`, and the statements for functors between
categories in arbitrary universes in `FourierMukai/Prelim/MatesCalculus.lean`.

## Main definitions

* `RelativeFM.Bicategorical.CounitSquare`, `RelativeFM.Bicategorical.UnitSquare`: conditions (2)
  and (3) of Lemma 7.4.

The mate bijection of **Lemma 7.2(2)** (`lem:mates_bijection`) and the mates and conjugates of
**Definition 7.3** (`def:mates`) are Mathlib's `Bicategory.mateEquiv` and
`Bicategory.conjugateEquiv`, with the formulas `Bicategory.mateEquiv_apply'` and
`Bicategory.mateEquiv_symm_apply'`.

## Main results

* `RelativeFM.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂`: **Lemma 7.2(1)**
  (`lem:mates_bijection`), the square of Hom-bijections commutes;
  `RelativeFM.Bicategorical.mateEquiv_eq_homEquiv₁_homEquiv₂`: its diagonal is the mate bijection.
* `RelativeFM.Bicategorical.mateEquiv_eq_tfae`: **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3).
  Condition (4) is stated in the paper for `𝒯 = Cat` only (`RelativeFM.mate_eq_tfae`).
* `RelativeFM.Bicategorical.mateEquiv_id_eq_unit`,
  `RelativeFM.Bicategorical.mateEquiv_counit_eq_id`: **Remark 7.5(1)**
  (`rem:unit_counit_is_mate`).
* `RelativeFM.Bicategorical.mateEquiv_trans_mateEquiv`: **Lemma 7.6**
  (`lem:taking_conjugates_is_taking_mates_twice`).
* `Bicategory.conjugateEquiv_id`, `RelativeFM.Bicategorical.conjugateEquiv_comp_of_eq`:
  **Lemma 7.9** (`lem:conjugates_are_functorial`).
* `RelativeFM.Triang.mateEquiv_τ`, `RelativeFM.Triang.conjugateEquiv_τ`: mates and conjugates in
  `Triang` are computed in `Cat`; in particular the mate of a trinatural transformation with
  respect to triadjunctions is trinatural.  `RelativeFM.Triang.mateEquiv_eq_tfae`,
  `RelativeFM.Triang.mateEquiv_trans_mateEquiv`, `RelativeFM.Triang.conjugateEquiv_comp_of_eq`:
  the instances of Lemmas 7.4, 7.6 and 7.9 for `𝒯 = Triang`.

## Implementation notes

* A 2-category is rendered by a Mathlib bicategory; the paper's strict 2-categories are a special
  case.  Mathlib composes 1-morphisms diagrammatically: in the square of Setup 7.1 with
  `l₁ = F ⊣ r₁ = G`, `l₂ = F' ⊣ r₂ = G'`, `g = H` and `h = K`, the paper's `α : F'H ⟶ KF` is
  `α : g ≫ l₂ ⟶ l₁ ≫ h` and `β : HG ⟶ G'K` is `β : r₁ ≫ g ⟶ h ≫ r₂`.  Associators and unitors,
  identities in the paper, are inserted with Mathlib's `⊗≫`.
* Mathlib's `Bicategory.mateEquiv` is defined as the composite of the top and right bijections of
  the square of Lemma 7.2(1) (`Adjunction.homEquiv₂`, `Adjunction.homEquiv₁`).
* Lemma 7.9 is Mathlib's `Bicategory.conjugateEquiv_id` and `Bicategory.conjugateEquiv_comp`.
  Mathlib proves the second from `Bicategory.mateEquiv_vcomp`, the compatibility of mates with the
  paper's horizontal composition of squares; this compatibility is the content of Lemma 7.8
  (`RelativeFM.mateEquiv_sqHComp`), from which the paper deduces Lemma 7.9.

## References

* E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* G. M. Kelly, R. Street, *Review of the elements of 2-categories* (1974)

## Tags

mate, conjugate, adjunction, bicategory
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory CategoryTheory.Bicategory

universe w v u

namespace Bicategorical

variable {B : Type u} [Bicategory.{w, v} B]

/-! ### Lemma 7.2 -/

section MatesBijection

variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.2(1)** (`lem:mates_bijection1`) in a bicategory.  For adjunctions `l₁ ⊣ r₁` (the
paper's `F ⊣ G`) and `l₂ ⊣ r₂` (`F' ⊣ G'`) and 1-morphisms `g` (`H`), `h` (`K`), the square of
bijections
```
Hom(F'H, KF)  ──≅──>  Hom(H, G'KF)
     │≅                    │≅
Hom(F'HG, K)  ──≅──>  Hom(HG, G'K)
```
commutes.  The horizontal bijections are `adj₂.homEquiv₂` and the vertical ones `adj₁.homEquiv₁`;
the left-hand side is the left-bottom composite, the right-hand side the top-right composite.  As
in the paper, both are `(G'Kε) ∘ (G'αG) ∘ (η'HG)`, by the functoriality of whiskering. -/
@[paper GL26 "lem:mates_bijection1"]
theorem homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂ (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    adj₂.homEquiv₂ ((α_ r₁ g l₂).hom ≫ adj₁.homEquiv₁ α) =
      adj₁.homEquiv₁ (adj₂.homEquiv₂ α ≫ (α_ l₁ h r₂).hom) := by
  rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_apply,
    Adjunction.homEquiv₁_apply]
  bicategory

/-- **Lemma 7.2(2)** (`lem:mates_bijection2`) in a bicategory: the diagonal of the square of
Lemma 7.2(1) is the mate bijection `α ↦ \overline{α}`, Mathlib's `Bicategory.mateEquiv`.  The
formulas `\overline{α} = (G'Kε) ∘ (G'αG) ∘ (η'HG)` and
`\overline{β} = (ε'KF) ∘ (F'βF) ∘ (F'Hη)` for the two mutually inverse maps are Mathlib's
`Bicategory.mateEquiv_apply'` and `Bicategory.mateEquiv_symm_apply'`. -/
@[paper GL26 "lem:mates_bijection2"]
theorem mateEquiv_eq_homEquiv₁_homEquiv₂ (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ α = adj₁.homEquiv₁ (adj₂.homEquiv₂ α ≫ (α_ l₁ h r₂).hom) := by
  simp [Bicategory.mateEquiv_apply]

end MatesBijection

/-! ### Definition 7.3 and the first formula of Lemma 7.9

Mates and conjugates (**Definition 7.3**, `def:mates`) are Mathlib's bijections
`Bicategory.mateEquiv` and `Bicategory.conjugateEquiv`, and the first formula of **Lemma 7.9**
(`lem:conjugates_are_functorial`: `(1, 1)` are conjugates) is Mathlib's
`Bicategory.conjugateEquiv_id`.  They carry the tags. -/

attribute [paper GL26 "def:mates" "(1)"] CategoryTheory.Bicategory.mateEquiv
attribute [paper GL26 "def:mates" "(2)"] CategoryTheory.Bicategory.conjugateEquiv
attribute [paper GL26 "lem:conjugates_are_functorial" "(identity)"]
  CategoryTheory.Bicategory.conjugateEquiv_id

/-! ### Lemma 7.4 -/

section MorphAdj

variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- Condition (2) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory: the counit square
`ε'K ∘ F'β = Kε ∘ αG : F'HG ⟶ K` (Mathlib: `(r₁ ≫ g) ≫ l₂ ⟶ h`). -/
def CounitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) : Prop :=
  β ▷ l₂ ⊗≫ h ◁ adj₂.counit ⊗≫ 𝟙 h = 𝟙 _ ⊗≫ r₁ ◁ α ⊗≫ adj₁.counit ▷ h ⊗≫ 𝟙 h

/-- Condition (3) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory: the unit square
`G'α ∘ η'H = βF ∘ Hη : H ⟶ G'KF` (Mathlib: `g ⟶ l₁ ≫ h ≫ r₂`). -/
def UnitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) : Prop :=
  𝟙 g ⊗≫ g ◁ adj₂.unit ⊗≫ α ▷ r₂ ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
    𝟙 g ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ β ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂)

/-- (1) ⇔ (3) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory. -/
theorem mateEquiv_eq_iff_unitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : r₁ ≫ g ⟶ h ≫ r₂) :
    mateEquiv adj₁ adj₂ α = β ↔ UnitSquare adj₁ adj₂ α β := by
  have e₁ : 𝟙 g ⊗≫ g ◁ adj₂.unit ⊗≫ α ▷ r₂ ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
      adj₂.homEquiv₂ α ≫ (α_ _ _ _).hom := by
    rw [Adjunction.homEquiv₂_apply]; bicategory
  have e₂ : 𝟙 g ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ β ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
      adj₁.homEquiv₁.symm β := by
    rw [Adjunction.homEquiv₁_symm_apply]; bicategory
  rw [UnitSquare, e₁, e₂, mateEquiv_eq_iff, eq_comm]

/-- (1) ⇔ (2) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory. -/
theorem mateEquiv_eq_iff_counitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : r₁ ≫ g ⟶ h ≫ r₂) :
    mateEquiv adj₁ adj₂ α = β ↔ CounitSquare adj₁ adj₂ α β := by
  have e₁ : β ▷ l₂ ⊗≫ h ◁ adj₂.counit ⊗≫ 𝟙 h = adj₂.homEquiv₂.symm β := by
    rw [Adjunction.homEquiv₂_symm_apply]; bicategory
  have e₂ : 𝟙 _ ⊗≫ r₁ ◁ α ⊗≫ adj₁.counit ▷ h ⊗≫ 𝟙 h =
      (α_ _ _ _).hom ≫ adj₁.homEquiv₁ α := by
    rw [Adjunction.homEquiv₁_apply]; bicategory
  have e₃ : adj₂.homEquiv₂ ((α_ _ _ _).hom ≫ adj₁.homEquiv₁ α) = mateEquiv adj₁ adj₂ α := by
    rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply, mateEquiv_apply']
    bicategory
  rw [CounitSquare, e₁, e₂, Equiv.symm_apply_eq, e₃, eq_comm]

/-- **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3), in an arbitrary bicategory `𝒯`.  For
adjunctions `l₁ ⊣ r₁` (the paper's `F ⊣ G`) and `l₂ ⊣ r₂` (`F' ⊣ G'`), 1-morphisms `g` (`H`)
and `h` (`K`), and 2-morphisms `α : g ≫ l₂ ⟶ l₁ ≫ h` (`F'H ⟶ KF`) and
`β : r₁ ≫ g ⟶ h ≫ r₂` (`HG ⟶ G'K`), the following are equivalent: (1) `α` and `β` are mates
(Mathlib's `mateEquiv`); (2) the counit square commutes; (3) the unit square commutes. -/
@[paper GL26 "lem:morph_adj" "(1)-(3)"]
theorem mateEquiv_eq_tfae (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) :
    List.TFAE [mateEquiv adj₁ adj₂ α = β, CounitSquare adj₁ adj₂ α β,
      UnitSquare adj₁ adj₂ α β] := by
  tfae_have 1 ↔ 2 := mateEquiv_eq_iff_counitSquare adj₁ adj₂ α β
  tfae_have 1 ↔ 3 := mateEquiv_eq_iff_unitSquare adj₁ adj₂ α β
  tfae_finish

end MorphAdj

/-! ### Remark 7.5(1) -/

section UnitCounit

variable {c d : B} {l : c ⟶ d} {r : d ⟶ c}

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`) in a bicategory, first half: the unit of an
adjunction `l ⊣ r` (the paper's `F ⊣ G`) is the right mate of the identity of `l`, under the
square with top `1`, bottom `l`, left `1 ⊣ 1` and right `l ⊣ r`.  (`𝟙 c ≫ 𝟙 c` and `𝟙 c` are
identified by the unitor.) -/
@[paper GL26 "rem:unit_counit_is_mate" "(unit)"]
theorem mateEquiv_id_eq_unit (adj : l ⊣ r) :
    mateEquiv (Bicategory.Adjunction.id c) adj (𝟙 (𝟙 c ≫ l)) = (λ_ (𝟙 c)).hom ≫ adj.unit := by
  have hc : (Bicategory.Adjunction.id c).counit = (ρ_ (𝟙 c)).hom := rfl
  rw [mateEquiv_apply', hc]
  bicategory

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`) in a bicategory, second half: the counit of
`l ⊣ r` is the left mate of the identity of `r`, under the square with top `r`, bottom `1`,
left `1 ⊣ 1` and right `l ⊣ r`.  (`𝟙 d ≫ 𝟙 d` and `𝟙 d` are identified by the unitor.) -/
@[paper GL26 "rem:unit_counit_is_mate" "(counit)"]
theorem mateEquiv_counit_eq_id (adj : l ⊣ r) :
    mateEquiv (Bicategory.Adjunction.id d) adj (adj.counit ≫ (λ_ (𝟙 d)).inv) = 𝟙 (𝟙 d ≫ r) := by
  have hc : (Bicategory.Adjunction.id d).counit = (ρ_ (𝟙 d)).hom := rfl
  rw [mateEquiv_apply', hc]
  calc _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

end UnitCounit

/-! ### Lemma 7.6 -/

section ConjugatesTwice

variable {a b c d : B} {f₁ : a ⟶ c} {u₁ : c ⟶ a} {f₂ : b ⟶ d} {u₂ : d ⟶ b}
  {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}

/-- **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`) in an arbitrary bicategory
`𝒯`.  For a square of 1-morphisms all of whose sides are right adjoints (the paper's
`q'_* = r₁`, `p'_* = u₁`, `p_* = u₂`, `q_* = r₂`, with left adjoints `l₁`, `f₁`, `f₂`, `l₂`),
taking the conjugate with respect to the composite adjunctions equals taking first the mate
with respect to `l₁ ⊣ r₁`, `l₂ ⊣ r₂` and then the mate with respect to `f₂ ⊣ u₂`,
`f₁ ⊣ u₁`: the triangle of bijections commutes.  This is Mathlib's
`Bicategory.iterated_mateEquiv_conjugateEquiv`. -/
@[paper GL26 "lem:taking_conjugates_is_taking_mates_twice"]
theorem mateEquiv_trans_mateEquiv (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁)
    (adj₄ : f₂ ⊣ u₂) :
    (mateEquiv adj₁ adj₂).trans (mateEquiv adj₄ adj₃) =
      conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) := by
  ext α : 1
  exact iterated_mateEquiv_conjugateEquiv adj₁ adj₂ adj₃ adj₄ α

end ConjugatesTwice

/-! ### Lemma 7.9 -/

section ConjugatesFunctorial

variable {c d : B} {l l' l'' : c ⟶ d} {r r' r'' : d ⟶ c}

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), second formula, in an arbitrary
bicategory: if `(α : l' ⟶ l, β : r ⟶ r')` and `(α' : l'' ⟶ l', β' : r' ⟶ r'')` are pairs of
conjugates, then so is `(α' ≫ α, β ≫ β')` (the paper's `(α ∘ α', β' ∘ β)`).  This is Mathlib's
`Bicategory.conjugateEquiv_comp`; the first formula, that `(1, 1)` are conjugates, is Mathlib's
`Bicategory.conjugateEquiv_id`. -/
@[paper GL26 "lem:conjugates_are_functorial" "(composition)"]
theorem conjugateEquiv_comp_of_eq (adj : l ⊣ r) (adj' : l' ⊣ r') (adj'' : l'' ⊣ r'')
    {α : l' ⟶ l} {β : r ⟶ r'} {α' : l'' ⟶ l'} {β' : r' ⟶ r''}
    (hα : conjugateEquiv adj adj' α = β) (hα' : conjugateEquiv adj' adj'' α' = β') :
    conjugateEquiv adj adj'' (α' ≫ α) = β ≫ β' := by
  rw [← hα, ← hα', Bicategory.conjugateEquiv_comp]

end ConjugatesFunctorial

end Bicategorical

/-! ### Mates in `Triang` -/

namespace Triang

section MorphAdj

variable {c d e f : TriangCat.{v, u}} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
  {l₂ : e ⟶ f} {r₂ : f ⟶ e}

/-- Mates in `Triang` are computed in `Cat`: the underlying natural transformation of the mate
of `α` with respect to triadjunctions is the mate (`RelativeFM.mate`) of the underlying natural
transformation with respect to the underlying adjunctions.  So the mate of a trinatural
transformation is trinatural. -/
theorem mateEquiv_τ (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    (mateEquiv adj₁ adj₂ α).τ =
      mate (Adjunction.toCat adj₁) (Adjunction.toCat adj₂) α.τ := by
  ext x
  simp [mateEquiv_apply', bicategoricalComp, mate]

/-- **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3), in `𝒯 = Triang`, for triadjunctions
`l₁ ⊣ r₁`, `l₂ ⊣ r₂` and trinatural `α : g ≫ l₂ ⟶ l₁ ≫ h`, `β : r₁ ≫ g ⟶ h ≫ r₂`. -/
@[paper GL26 "lem:morph_adj" "in Triang"]
theorem mateEquiv_eq_tfae (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) :
    List.TFAE [mateEquiv adj₁ adj₂ α = β, Bicategorical.CounitSquare adj₁ adj₂ α β,
      Bicategorical.UnitSquare adj₁ adj₂ α β] :=
  Bicategorical.mateEquiv_eq_tfae adj₁ adj₂ α β

end MorphAdj

/-- **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`) in `𝒯 = Triang`. -/
@[paper GL26 "lem:taking_conjugates_is_taking_mates_twice" "in Triang"]
theorem mateEquiv_trans_mateEquiv {a b c d : TriangCat.{v, u}} {f₁ : a ⟶ c} {u₁ : c ⟶ a}
    {f₂ : b ⟶ d} {u₂ : d ⟶ b} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁) (adj₄ : f₂ ⊣ u₂) :
    (mateEquiv adj₁ adj₂).trans (mateEquiv adj₄ adj₃) =
      conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) :=
  Bicategorical.mateEquiv_trans_mateEquiv adj₁ adj₂ adj₃ adj₄

section ConjugatesFunctorial

variable {c d : TriangCat.{v, u}} {l l' l'' : c ⟶ d} {r r' r'' : d ⟶ c}

/-- Conjugates in `Triang` are computed in `Cat` (Mathlib's `conjugateEquiv` of the underlying
adjunctions). -/
theorem conjugateEquiv_τ (adj : l ⊣ r) (adj' : l' ⊣ r') (α : l' ⟶ l) :
    (conjugateEquiv adj adj' α).τ =
      CategoryTheory.conjugateEquiv (Adjunction.toCat adj) (Adjunction.toCat adj') α.τ := by
  ext x
  simp [conjugateEquiv_apply', CategoryTheory.conjugateEquiv_apply_app]

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), second formula, in `𝒯 = Triang`. -/
@[paper GL26 "lem:conjugates_are_functorial" "in Triang, composition"]
theorem conjugateEquiv_comp_of_eq (adj : l ⊣ r) (adj' : l' ⊣ r') (adj'' : l'' ⊣ r'')
    {α : l' ⟶ l} {β : r ⟶ r'} {α' : l'' ⟶ l'} {β' : r' ⟶ r''}
    (hα : conjugateEquiv adj adj' α = β) (hα' : conjugateEquiv adj' adj'' α' = β') :
    conjugateEquiv adj adj'' (α' ≫ α) = β ≫ β' :=
  Bicategorical.conjugateEquiv_comp_of_eq adj adj' adj'' hα hα'

end ConjugatesFunctorial

end Triang

end RelativeFM
