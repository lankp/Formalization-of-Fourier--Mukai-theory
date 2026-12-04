/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.AdjunctionUnitsBicategory
import FourierMukai.Prelim.MatesBicategory

/-!
# Adjoint equivalences in an arbitrary 2-category, and in `Triang`

This file formalizes, from

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*
  (GL26), Section 7:

* **Lemma-Definition 7.10** (`def:adj_equiv`) in an arbitrary bicategory `𝒯`
  (`Bicategorical.adjunction_isEquivalence_tfae`): for an adjunction `f ⊣ g` with unit `η` and
  counit `ε`, the
  conditions (1) `f` is an equivalence, (2) `g` is an equivalence, (3) `f` and `g` are
  representably fully faithful, (4) `η` and `ε` are isomorphisms, are equivalent; and its
  instance `𝒯 = Triang` (`Triang.adjunction_isEquivalence_tfae`).
  - `Bicategorical.IsEquivalence f`: `f` has a quasi-inverse `g'` with `𝟙 ≅ f ≫ g'` and
    `g' ≫ f ≅ 𝟙`.
  - `Bicategorical.RepresentablyFullyFaithful f` (the footnote): postcomposition
    `𝒯(d, a) ⥤ 𝒯(d, b)` with `f` (Mathlib's `Bicategory.postcomp`) is full and faithful for
    every object `d`.
  - The proof of (3) ⇔ (4) is the paper's: `postcompAdjunction adj d` is the adjunction
    `𝒯(d, f) ⊣ 𝒯(d, g)` in `Cat` (the image of `f ⊣ g` under the representable 2-functor
    `𝒯(d, -)`); if `η` is invertible so is its unit, hence `𝒯(d, f)` is fully faithful; the
    converse evaluates the unit of `𝒯(a, f) ⊣ 𝒯(a, g)` at `𝟙 a` (the 2-Yoneda argument).
    `representablyFullyFaithful_left_iff_isIso_unit`,
    `representablyFullyFaithful_right_iff_isIso_counit`.
  - (1) ⇒ (4) and (2) ⇒ (4) (the paper cites Riehl, Proposition 4.3.1, Corollary 4.3.6,
    Remark 4.3.9): a quasi-inverse is upgraded to an adjoint equivalence (Mathlib's
    `Equivalence.mkOfAdjointifyCounit`), whose adjunction is compared with `f ⊣ g` by the
    invertible comparison of Lemma C.1 (2) (`Bicategorical.unitsComparison`, two right
    adjoints of `f`) or its dual (`Bicategorical.leftComparison`, two left adjoints of `g`).

* **Lemma 7.11** (`lem:when_mate_correspondence_preserves_isos`) in an arbitrary bicategory:
  `Bicategorical.isIso_conjugateEquiv_iff` and `Bicategorical.conjugateEquiv_inv_eq_inv` (1),
  `Bicategorical.isIso_mateEquiv_iff` (2), `Bicategorical.isIso_mateEquiv_iff_of_isEquivalence`
  (3), proved as in the paper: (1) from Lemma 7.9, (2) from the formulas of Lemma 7.2(2), (3) from
  Lemma 7.6, (1) and (2).

## Implementation notes
* Bicategories are Mathlib's (weak) bicategories; strict 2-categories are a special case.
* In `𝒯 = Cat`, `RelativeFM.adjunction_isEquivalence_tfae` (`Prelim/AdjunctionUnits.lean`) states
(1), (2) with
  Mathlib's `Functor.IsEquivalence` and (3) over categories in fixed universes; the statement
  here is the paper's, for any `𝒯`.
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory CategoryTheory.Bicategory

universe w v u

namespace Bicategorical

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}

/-- A 1-morphism `f : a ⟶ b` of a bicategory is an **equivalence** (Lemma-Definition 7.10,
`def:adj_equiv`, conditions (1), (2)) if it has a quasi-inverse: some `g : b ⟶ a` with
2-isomorphisms `𝟙 a ≅ f ≫ g` and `g ≫ f ≅ 𝟙 b`. -/
def IsEquivalence (f : a ⟶ b) : Prop :=
  ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)

/-- A 1-morphism `f : a ⟶ b` is **representably fully faithful** (footnote to
Lemma-Definition 7.10, `def:adj_equiv`) if postcomposition `𝒯(d, a) ⥤ 𝒯(d, b)` with `f` is a
fully faithful functor for every object `d`. -/
def RepresentablyFullyFaithful (f : a ⟶ b) : Prop :=
  ∀ d : B, (postcomp d f).Full ∧ (postcomp d f).Faithful

variable {f : a ⟶ b} {g : b ⟶ a}

/-! ### The representable 2-functors `𝒯(d, -)` on an adjunction -/

/-- The image of an adjunction `f ⊣ g` under the representable 2-functor `𝒯(d, -)`: the
adjunction `postcomp d f ⊣ postcomp d g` in `Cat`, with unit `x ⟶ (x ≫ f) ≫ g` given by
`x ◁ η` and counit `(y ≫ g) ≫ f ⟶ y` given by `y ◁ ε` (up to unitors and associators). -/
def postcompAdjunction (adj : CategoryTheory.Bicategory.Adjunction f g) (d : B) :
    postcomp d f ⊣ postcomp d g :=
  CategoryTheory.Adjunction.mkOfUnitCounit
    { unit :=
        { app x := (ρ_ x).inv ≫ x ◁ adj.unit ≫ (α_ x f g).inv
          naturality x x' η := by
            change η ≫ (ρ_ x').inv ≫ x' ◁ adj.unit ≫ (α_ x' f g).inv =
              ((ρ_ x).inv ≫ x ◁ adj.unit ≫ (α_ x f g).inv) ≫ η ▷ f ▷ g
            rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
              associator_inv_naturality_left]
            simp only [Category.assoc] }
      counit :=
        { app y := (α_ y g f).hom ≫ y ◁ adj.counit ≫ (ρ_ y).hom
          naturality y y' η := by
            change η ▷ g ▷ f ≫ (α_ y' g f).hom ≫ y' ◁ adj.counit ≫ (ρ_ y').hom =
              ((α_ y g f).hom ≫ y ◁ adj.counit ≫ (ρ_ y).hom) ≫ η
            rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
              rightUnitor_naturality]
            simp only [Category.assoc] }
      left_triangle := by
        ext x
        simp only [Functor.id_obj, Functor.comp_obj, NatTrans.comp_app,
          Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
          postcomp_map, Category.id_comp]
        calc _ = 𝟙 _ ⊗≫ x ◁ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 (x ≫ f) := by rw [adj.left_triangle]; bicategory
      right_triangle := by
        ext y
        simp only [Functor.id_obj, Functor.comp_obj, NatTrans.comp_app,
          Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
          postcomp_map]
        calc _ = 𝟙 _ ⊗≫ y ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 (y ≫ g) := by rw [adj.right_triangle]; bicategory }

@[simp] lemma postcompAdjunction_unit_app (adj : CategoryTheory.Bicategory.Adjunction f g)
    (d : B) (x : d ⟶ a) :
    (postcompAdjunction adj d).unit.app x = (ρ_ x).inv ≫ x ◁ adj.unit ≫ (α_ x f g).inv := rfl

@[simp] lemma postcompAdjunction_counit_app (adj : CategoryTheory.Bicategory.Adjunction f g)
    (d : B) (y : d ⟶ b) :
    (postcompAdjunction adj d).counit.app y = (α_ y g f).hom ≫ y ◁ adj.counit ≫ (ρ_ y).hom :=
  rfl

/-- Step of the proof of Lemma-Definition 7.10 (`def:adj_equiv`), in a bicategory: a left
adjoint is representably fully faithful iff the unit is an isomorphism. -/
theorem representablyFullyFaithful_left_iff_isIso_unit
    (adj : CategoryTheory.Bicategory.Adjunction f g) :
    RepresentablyFullyFaithful f ↔ IsIso adj.unit := by
  constructor
  · intro h
    obtain ⟨_, _⟩ := h a
    have hu₀ : IsIso ((postcompAdjunction adj a).unit.app (𝟙 a)) := inferInstance
    have hu : IsIso ((ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ adj.unit ≫ (α_ (𝟙 a) f g).inv) := hu₀
    have : IsIso (𝟙 a ◁ adj.unit ≫ (α_ (𝟙 a) f g).inv) :=
      IsIso.of_isIso_comp_left (ρ_ (𝟙 a)).inv _
    have h₁ : IsIso (𝟙 a ◁ adj.unit) := IsIso.of_isIso_comp_right _ (α_ (𝟙 a) f g).inv
    rw [id_whiskerLeft] at h₁
    have : IsIso (adj.unit ≫ (λ_ (f ≫ g)).inv) := IsIso.of_isIso_comp_left (λ_ (𝟙 a)).hom _
    exact IsIso.of_isIso_comp_right adj.unit (λ_ (f ≫ g)).inv
  · intro _ d
    have : ∀ x, IsIso ((postcompAdjunction adj d).unit.app x) := fun x =>
      inferInstanceAs (IsIso ((ρ_ x).inv ≫ x ◁ adj.unit ≫ (α_ x f g).inv))
    have : IsIso (postcompAdjunction adj d).unit := NatIso.isIso_of_isIso_app _
    exact ⟨(postcompAdjunction adj d).fullyFaithfulLOfIsIsoUnit.full,
      (postcompAdjunction adj d).fullyFaithfulLOfIsIsoUnit.faithful⟩

/-- Step of the proof of Lemma-Definition 7.10 (`def:adj_equiv`), in a bicategory: a right
adjoint is representably fully faithful iff the counit is an isomorphism. -/
theorem representablyFullyFaithful_right_iff_isIso_counit
    (adj : CategoryTheory.Bicategory.Adjunction f g) :
    RepresentablyFullyFaithful g ↔ IsIso adj.counit := by
  constructor
  · intro h
    obtain ⟨_, _⟩ := h b
    have hc₀ : IsIso ((postcompAdjunction adj b).counit.app (𝟙 b)) := inferInstance
    have hc : IsIso ((α_ (𝟙 b) g f).hom ≫ 𝟙 b ◁ adj.counit ≫ (ρ_ (𝟙 b)).hom) := hc₀
    have : IsIso (𝟙 b ◁ adj.counit ≫ (ρ_ (𝟙 b)).hom) :=
      IsIso.of_isIso_comp_left (α_ (𝟙 b) g f).hom _
    have h₁ : IsIso (𝟙 b ◁ adj.counit) := IsIso.of_isIso_comp_right _ (ρ_ (𝟙 b)).hom
    rw [id_whiskerLeft] at h₁
    have : IsIso (adj.counit ≫ (λ_ (𝟙 b)).inv) := IsIso.of_isIso_comp_left (λ_ (g ≫ f)).hom _
    exact IsIso.of_isIso_comp_right adj.counit (λ_ (𝟙 b)).inv
  · intro _ d
    have : ∀ y, IsIso ((postcompAdjunction adj d).counit.app y) := fun y =>
      inferInstanceAs (IsIso ((α_ y g f).hom ≫ y ◁ adj.counit ≫ (ρ_ y).hom))
    have : IsIso (postcompAdjunction adj d).counit := NatIso.isIso_of_isIso_app _
    exact ⟨(postcompAdjunction adj d).fullyFaithfulROfIsIsoCounit.full,
      (postcompAdjunction adj d).fullyFaithfulROfIsIsoCounit.faithful⟩

/-! ### Comparison of two left adjoints of `g` -/

/-- For adjunctions `adj : f ⊣ g` and `adj' : f' ⊣ g` with the same right adjoint, the
comparison `f' ⟶ f`, `(fε') ∘ (ηf')` (the dual of `unitsComparison`). -/
def leftComparison {f' : a ⟶ b} (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f' g) : f' ⟶ f :=
  (λ_ f').inv ≫ adj.unit ▷ f' ≫ (α_ f g f').hom ≫ f ◁ adj'.counit ≫ (ρ_ f).hom

/-- `leftComparison adj adj'` is the inverse conjugate of `𝟙 g`, hence invertible. -/
theorem leftComparison_eq_conjugateEquiv_symm {f' : a ⟶ b}
    (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f' g) :
    leftComparison adj adj' = (conjugateEquiv adj adj').symm (𝟙 g) := by
  simp [conjugateEquiv_symm_apply', leftComparison]

instance {f' : a ⟶ b} (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f' g) : IsIso (leftComparison adj adj') := by
  rw [leftComparison_eq_conjugateEquiv_symm]; infer_instance

/-- The unit formula for `leftComparison`: `η = (δg) ∘ η'`. -/
theorem unit_comp_leftComparison_whiskerRight {f' : a ⟶ b}
    (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f' g) :
    adj'.unit ≫ leftComparison adj adj' ▷ g = adj.unit :=
  calc adj'.unit ≫ leftComparison adj adj' ▷ g
      = 𝟙 _ ⊗≫ (𝟙 a ◁ adj'.unit ≫ adj.unit ▷ (f' ≫ g)) ⊗≫ f ◁ adj'.counit ▷ g ⊗≫ 𝟙 _ := by
        rw [leftComparison]; bicategory
    _ = 𝟙 _ ⊗≫ (adj.unit ▷ 𝟙 a ≫ (f ≫ g) ◁ adj'.unit) ⊗≫ f ◁ adj'.counit ▷ g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = adj.unit ⊗≫ f ◁ rightZigzag adj'.unit adj'.counit ⊗≫ 𝟙 _ := by
        bicategory
    _ = adj.unit := by
        rw [adj'.right_triangle]; bicategory

/-- The counit formula for `leftComparison`: `ε' = ε ∘ (gδ)`. -/
theorem whiskerLeft_leftComparison_comp_counit {f' : a ⟶ b}
    (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f' g) :
    g ◁ leftComparison adj adj' ≫ adj.counit = adj'.counit :=
  calc g ◁ leftComparison adj adj' ≫ adj.counit
      = 𝟙 _ ⊗≫ g ◁ adj.unit ▷ f' ⊗≫ ((g ≫ f) ◁ adj'.counit ≫ adj.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
        rw [leftComparison]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ adj.unit ▷ f' ⊗≫ (adj.counit ▷ (g ≫ f') ≫ 𝟙 b ◁ adj'.counit) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ f' ⊗≫ adj'.counit := by
        bicategory
    _ = adj'.counit := by
        rw [adj.right_triangle]; bicategory

/-! ### Lemma-Definition 7.10 -/

/-- (1) ⇒ (4) of Lemma-Definition 7.10: if `f` is an equivalence, the unit and counit of any
adjunction `f ⊣ g` are isomorphisms. -/
theorem isIso_unit_counit_of_isEquivalence_left
    (adj : CategoryTheory.Bicategory.Adjunction f g) (hf : IsEquivalence f) :
    IsIso adj.unit ∧ IsIso adj.counit := by
  obtain ⟨g', ⟨η⟩, ⟨ε⟩⟩ := hf
  let e := Equivalence.mkOfAdjointifyCounit η ε
  let adj' : CategoryTheory.Bicategory.Adjunction f g' := e.adj
  have hu : IsIso adj'.unit := inferInstanceAs (IsIso e.unit.hom)
  have hc : IsIso adj'.counit := inferInstanceAs (IsIso e.counit.hom)
  have h₁ := unit_comp_whiskerLeft_unitsComparison adj adj'
  have h₂ := unitsComparison_whiskerRight_comp_counit adj adj'
  refine ⟨?_, ?_⟩
  · have : IsIso (adj.unit ≫ f ◁ unitsComparison adj adj') := by rw [h₁]; exact hu
    exact IsIso.of_isIso_comp_right adj.unit (f ◁ unitsComparison adj adj')
  · rw [← h₂]; infer_instance

/-- (2) ⇒ (4) of Lemma-Definition 7.10: if `g` is an equivalence, the unit and counit of any
adjunction `f ⊣ g` are isomorphisms. -/
theorem isIso_unit_counit_of_isEquivalence_right
    (adj : CategoryTheory.Bicategory.Adjunction f g) (hg : IsEquivalence g) :
    IsIso adj.unit ∧ IsIso adj.counit := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hg
  let e := Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  let adj' : CategoryTheory.Bicategory.Adjunction f' g := e.adj
  have hu : IsIso adj'.unit := inferInstanceAs (IsIso e.unit.hom)
  have hc : IsIso adj'.counit := inferInstanceAs (IsIso e.counit.hom)
  have h₁ := unit_comp_leftComparison_whiskerRight adj adj'
  have h₂ := whiskerLeft_leftComparison_comp_counit adj adj'
  refine ⟨?_, ?_⟩
  · rw [← h₁]; infer_instance
  · have : IsIso (g ◁ leftComparison adj adj' ≫ adj.counit) := by rw [h₂]; exact hc
    exact IsIso.of_isIso_comp_left (g ◁ leftComparison adj adj') adj.counit

/-- **Lemma-Definition 7.10** (`def:adj_equiv`) in an arbitrary bicategory `𝒯`.  For an
adjunction `f ⊣ g` with unit `η` and counit `ε`, the following are equivalent:
(1) `f` is an equivalence; (2) `g` is an equivalence; (3) `f` and `g` are representably fully
faithful; (4) `η` and `ε` are isomorphisms. -/
@[paper GL26 "def:adj_equiv"]
theorem adjunction_isEquivalence_tfae (adj : CategoryTheory.Bicategory.Adjunction f g) :
    List.TFAE [IsEquivalence f, IsEquivalence g,
      RepresentablyFullyFaithful f ∧ RepresentablyFullyFaithful g,
      IsIso adj.unit ∧ IsIso adj.counit] := by
  tfae_have 1 → 4 := isIso_unit_counit_of_isEquivalence_left adj
  tfae_have 2 → 4 := isIso_unit_counit_of_isEquivalence_right adj
  tfae_have 4 → 1 := fun ⟨_, _⟩ => ⟨g, ⟨asIso adj.unit⟩, ⟨asIso adj.counit⟩⟩
  tfae_have 4 → 2 := fun ⟨_, _⟩ => ⟨f, ⟨(asIso adj.counit).symm⟩, ⟨(asIso adj.unit).symm⟩⟩
  tfae_have 3 ↔ 4 := by
    rw [representablyFullyFaithful_left_iff_isIso_unit adj,
      representablyFullyFaithful_right_iff_isIso_counit adj]
  tfae_finish

/-! ### Lemma 7.11 -/

section MatesOfIsomorphisms

section Conjugacy

variable {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}

/-- **Lemma 7.11(1)** (`lem:when_mate_correspondence_preserves_isos1`) in a bicategory: a
2-morphism `α : l₂ ⟶ l₁` between left adjoints is an isomorphism if and only if its conjugate
`r₁ ⟶ r₂` is.  As in the paper this is the functoriality of conjugacy (Lemma 7.9,
`lem:conjugates_are_functorial`): Mathlib's `Bicategory.conjugateEquiv_iso` and
`Bicategory.conjugateEquiv_of_iso`, both from `Bicategory.conjugateEquiv_comp` and
`Bicategory.conjugateEquiv_id`. -/
@[paper GL26 "lem:when_mate_correspondence_preserves_isos1"]
theorem isIso_conjugateEquiv_iff (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    IsIso (conjugateEquiv adj₁ adj₂ α) ↔ IsIso α :=
  ⟨fun _ => conjugateEquiv_of_iso adj₁ adj₂ α, fun _ => inferInstance⟩

/-- **Lemma 7.11(1)** (`lem:when_mate_correspondence_preserves_isos1`) in a bicategory, the
formula `\overline{α⁻¹} = \overline{α}⁻¹`: the conjugate of the inverse of an isomorphism is the
inverse of its conjugate (Mathlib's `Bicategory.conjugateEquiv_comm`, that is, Lemma 7.9). -/
@[paper GL26 "lem:when_mate_correspondence_preserves_isos1" "(inverse)"]
theorem conjugateEquiv_inv_eq_inv (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) [IsIso α] :
    conjugateEquiv adj₂ adj₁ (inv α) = inv (conjugateEquiv adj₁ adj₂ α) :=
  IsIso.eq_inv_of_hom_inv_id (conjugateEquiv_comm adj₁ adj₂ (IsIso.inv_hom_id α))

/-- **Remark after Lemma C.1** (`cmp:lem:units`): taking conjugates gives an anti-isomorphism
`Aut(F) ≅ Aut(G)^op` for an adjunction `F ⊣ G` in a 2-category (Lemma 7.11(1),
`lem:when_mate_correspondence_preserves_isos`: Mathlib's `Bicategory.conjugateIsoEquiv`, which
reverses composition by Lemma 7.9). -/
@[paper GL26 "cmp:lem:units" "remark after it: anti-isomorphism by conjugates"]
def conjugateAutMulEquiv {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : CategoryTheory.Bicategory.Adjunction f g) : Aut f ≃* (Aut g)ᵐᵒᵖ where
  toFun α := MulOpposite.op (.of (Bicategory.conjugateIsoEquiv adj adj α.asIso))
  invFun β := .of ((Bicategory.conjugateIsoEquiv adj adj).symm β.unop.asIso)
  left_inv α := by
    ext : 1
    exact (Bicategory.conjugateIsoEquiv adj adj).symm_apply_apply α.asIso
  right_inv β := by
    apply MulOpposite.unop_injective
    ext : 1
    exact (Bicategory.conjugateIsoEquiv adj adj).apply_symm_apply β.unop.asIso
  map_mul' α α' := by
    apply MulOpposite.unop_injective
    ext : 2
    simp

end Conjugacy

variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos`) in a bicategory, from `α`
to its right mate: the formula of Lemma 7.2(2) for the right mate involves only the unit of
`l₂ ⊣ r₂` and the counit of `l₁ ⊣ r₁`, and whiskering preserves 2-isomorphisms. -/
theorem isIso_mateEquiv (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) [IsIso α]
    [IsIso adj₂.unit] [IsIso adj₁.counit] : IsIso (mateEquiv adj₁ adj₂ α) := by
  rw [mateEquiv_apply']
  dsimp only [bicategoricalComp]
  infer_instance

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos`) in a bicategory, from `β`
to its left mate: the formula of Lemma 7.2(2) for the left mate involves only the unit of
`l₁ ⊣ r₁` and the counit of `l₂ ⊣ r₂`. -/
theorem isIso_mateEquiv_symm (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (β : r₁ ≫ g ⟶ h ≫ r₂) [IsIso β]
    [IsIso adj₁.unit] [IsIso adj₂.counit] : IsIso ((mateEquiv adj₁ adj₂).symm β) := by
  rw [mateEquiv_symm_apply']
  dsimp only [bicategoricalComp]
  infer_instance

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos2`) in a bicategory: if
`l₁ ⊣ r₁` and `l₂ ⊣ r₂` are adjoint equivalences (Lemma-Definition 7.10, `def:adj_equiv`: unit
and counit are isomorphisms), then `α` is an isomorphism if and only if its right mate is. -/
@[paper GL26 "lem:when_mate_correspondence_preserves_isos2"]
theorem isIso_mateEquiv_iff (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    [IsIso adj₁.unit] [IsIso adj₁.counit] [IsIso adj₂.unit] [IsIso adj₂.counit] :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso α :=
  ⟨fun _ => by
    rw [← (mateEquiv adj₁ adj₂).symm_apply_apply α]
    exact isIso_mateEquiv_symm adj₁ adj₂ _, fun _ => isIso_mateEquiv adj₁ adj₂ α⟩

/-- An equivalence has a left adjoint quasi-inverse: an adjunction `f' ⊣ f` whose unit and counit
are isomorphisms (Riehl, Corollary 4.3.6 and Remark 4.3.9; Mathlib's
`Bicategory.Equivalence.mkOfAdjointifyCounit`). -/
theorem IsEquivalence.exists_leftAdjoint {a b : B} {f : a ⟶ b} (hf : IsEquivalence f) :
    ∃ (f' : b ⟶ a) (adj : f' ⊣ f), IsIso adj.unit ∧ IsIso adj.counit := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨f', (Equivalence.mkOfAdjointifyCounit ε.symm η.symm).adj,
    inferInstanceAs (IsIso (Equivalence.mkOfAdjointifyCounit ε.symm η.symm).unit.hom),
    inferInstanceAs (IsIso (Equivalence.mkOfAdjointifyCounit ε.symm η.symm).counit.hom)⟩

/-- **Lemma 7.11(3)** (`lem:when_mate_correspondence_preserves_isos3`) in a bicategory: if `g`
and `h` (the paper's `H` and `K`) are equivalences, then `α : F'H ⟶ KF` is an isomorphism if and
only if its right mate `HG ⟶ G'K` is.  The proof is the paper's: `g` and `h` have left adjoint
quasi-inverses `g'`, `h'`; by Lemma 7.6 (`mateEquiv_trans_mateEquiv`) for the square of right
adjoints `r₁`, `h`, `g`, `r₂`, the right mate of `α` is the conjugate of the left mate
`α₀ : l₂ ≫ h' ⟶ g' ≫ l₁` of `α` with respect to `g' ⊣ g` and `h' ⊣ h`; conjugation preserves and
reflects isomorphisms by (1), and so does `α₀ ↦ α` by (2). -/
@[paper GL26 "lem:when_mate_correspondence_preserves_isos3"]
theorem isIso_mateEquiv_iff_of_isEquivalence (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (hg : IsEquivalence g) (hh : IsEquivalence h) :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso α := by
  obtain ⟨g', adjg, _, _⟩ := hg.exists_leftAdjoint
  obtain ⟨h', adjh, _, _⟩ := hh.exists_leftAdjoint
  obtain ⟨α₀, rfl⟩ := (mateEquiv adjg adjh).surjective α
  have key : mateEquiv adj₁ adj₂ (mateEquiv adjg adjh α₀) =
      conjugateEquiv (adjg.comp adj₁) (adj₂.comp adjh) α₀ :=
    DFunLike.congr_fun (mateEquiv_trans_mateEquiv adjg adjh adj₂ adj₁) α₀
  rw [key, isIso_conjugateEquiv_iff, isIso_mateEquiv_iff]

end MatesOfIsomorphisms

end Bicategorical

namespace Triang

/-- **Lemma-Definition 7.10** (`def:adj_equiv`) in `𝒯 = Triang` (Definition B.8): for a
triadjunction `f ⊣ g` (Definition B.9) with unit `η` and counit `ε`, (1) `f` is an equivalence
in `Triang`; (2) `g` is an equivalence in `Triang`; (3) `f` and `g` are representably fully
faithful in `Triang`; (4) `η` and `ε` are isomorphisms in `Triang`, are equivalent. -/
@[paper GL26 "def:adj_equiv" "in Triang"]
theorem adjunction_isEquivalence_tfae {X Y : TriangCat.{v, u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (adj : CategoryTheory.Bicategory.Adjunction f g) :
    List.TFAE [Bicategorical.IsEquivalence f, Bicategorical.IsEquivalence g,
      Bicategorical.RepresentablyFullyFaithful f ∧ Bicategorical.RepresentablyFullyFaithful g,
      IsIso adj.unit ∧ IsIso adj.counit] :=
  Bicategorical.adjunction_isEquivalence_tfae adj

end Triang

end RelativeFM
