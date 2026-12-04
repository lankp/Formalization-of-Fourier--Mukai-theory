/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.AdjunctionUnits
import FourierMukai.Prelim.TriangTwoCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Lemma C.1 in an arbitrary 2-category, and in `Triang`

This file formalizes, from

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*
  (GL26), Appendix C:

* **Lemma C.1** (`cmp:lem:units`) in an arbitrary bicategory `𝒯`
(`Bicategorical.unitsComparisonIso_spec`):
  part (1) is `Bicategorical.twist` (`Prelim/AdjunctionUnits.lean`); for part (2),
  `Bicategorical.unitsComparison adj adj'` is the paper's `β = (Gε) ∘ (η'G)`, it is the
  conjugate of `𝟙 F` (`unitsComparison_eq_conjugateEquiv`, Mathlib's bicategorical
  `conjugateEquiv`), hence invertible, and an automorphism `γ` of `G` satisfies
  `η' = (γF) ∘ η` iff it satisfies `ε' = ε ∘ (Fγ⁻¹)` iff `γ = β` (`unit_eq_iff`,
  `counit_eq_iff`).
* "In particular this holds in `𝒯 = Triang`": `Triang.twist_and_unitsComparisonIso_spec` is the
instance
  `𝒯 = Triang` (Definition B.8, `Prelim/TriangTwoCategory.lean`).  In terms of functors:
  - `Adjunction.twist_commShift`: if `F ⊣ G` is a triadjunction (unit and counit commute with
    the shifts, Mathlib's `Adjunction.CommShift`; Definition B.9) and `β : G ≅ G` is
    trinatural, the twisted adjunction of part (1) is a triadjunction;
  - `Adjunction.unitsComparison_commShift`: the comparison `β` of two triadjunction structures
    on `F ⊣ G` is trinatural, so it is a 2-isomorphism of `Triang`, and it is the unique one
    satisfying the formulas of part (2) (`Triang.twist_and_unitsComparisonIso_spec`; uniqueness
    among all
    automorphisms of `G` in `Cat` is `RelativeFM.unitsComparisonIso_spec`).

Nothing is assumed.

## Implementation notes
* Bicategories are Mathlib's (weak) bicategories; the paper's strict 2-categories are a special
  case, and the coherence isomorphisms are handled by the `bicategory` tactic.
* Mathlib writes `f ≫ g` for the paper's `G ∘ F`: the unit is `η : 𝟙 a ⟶ f ≫ g`, the counit
  `ε : g ≫ f ⟶ 𝟙 b`, `(βF) ∘ η` is `η ≫ f ◁ β`, `ε ∘ (Fβ⁻¹)` is `β⁻¹ ▷ f ≫ ε`, and
  `β = (Gε) ∘ (η'G)` is `(ρ_ g).inv ≫ g ◁ η' ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom`.
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory CategoryTheory.Functor

universe w v u

/-! ### Lemma C.1 (2) in an arbitrary bicategory -/

namespace Bicategorical

open CategoryTheory.Bicategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}

/-- The paper's `β = (Gε) ∘ (η'G)` (Lemma C.1 (2), `cmp:lem:units`) for adjunctions
`adj = (η, ε) : f ⊣ g` and `adj' = (η', ε') : f ⊣ g'` in a bicategory; for `g' = g` it is the
comparison of two adjunction structures on `f ⊣ g`.  (Lemma-Definition 7.10 uses it for
`g' ≠ g`.) -/
def unitsComparison (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') : g ⟶ g' :=
  (ρ_ g).inv ≫ g ◁ adj'.unit ≫ (α_ g f g').inv ≫ adj.counit ▷ g' ≫ (λ_ g').hom

/-- `unitsComparison adj adj'` is the conjugate of `𝟙 f` with respect to `adj` and `adj'`
(the definition of `β` in the paper's proof of Lemma C.1 (2)). -/
theorem unitsComparison_eq_conjugateEquiv (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    unitsComparison adj adj' = conjugateEquiv adj adj' (𝟙 f) := by
  simp [conjugateEquiv_apply', unitsComparison]

instance (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    IsIso (unitsComparison adj adj') := by
  rw [unitsComparison_eq_conjugateEquiv]; infer_instance

/-- The comparison `β` of Lemma C.1 (2) as an isomorphism `g ≅ g'`. -/
noncomputable def unitsComparisonIso (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') : g ≅ g' :=
  asIso (unitsComparison adj adj')

@[simp]
theorem unitsComparisonIso_hom (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    (unitsComparisonIso adj adj').hom = unitsComparison adj adj' := rfl

/-- The unit formula of Lemma C.1 (2) for `β`: `η' = (βF) ∘ η`. -/
theorem unit_comp_whiskerLeft_unitsComparison (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    adj.unit ≫ f ◁ unitsComparison adj adj' = adj'.unit :=
  calc adj.unit ≫ f ◁ unitsComparison adj adj'
      = 𝟙 _ ⊗≫ (adj.unit ▷ 𝟙 a ≫ (f ≫ g) ◁ adj'.unit) ⊗≫ f ◁ adj.counit ▷ g' ⊗≫ 𝟙 _ := by
        rw [unitsComparison]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ adj'.unit ≫ adj.unit ▷ (f ≫ g')) ⊗≫ f ◁ adj.counit ▷ g' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = adj'.unit ⊗≫ leftZigzag adj.unit adj.counit ▷ g' ⊗≫ 𝟙 _ := by
        bicategory
    _ = adj'.unit := by
        rw [adj.left_triangle]; bicategory

/-- The counit formula of Lemma C.1 (2) for `β`, in the form `ε = ε' ∘ (Fβ)`. -/
theorem unitsComparison_whiskerRight_comp_counit
    (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') :
    unitsComparison adj adj' ▷ f ≫ adj'.counit = adj.counit :=
  calc unitsComparison adj adj' ▷ f ≫ adj'.counit
      = 𝟙 _ ⊗≫ g ◁ adj'.unit ▷ f ⊗≫ (adj.counit ▷ (g' ≫ f) ≫ 𝟙 b ◁ adj'.counit) ⊗≫
          𝟙 _ := by
        rw [unitsComparison]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ adj'.unit ▷ f ⊗≫ ((g ≫ f) ◁ adj'.counit ≫ adj.counit ▷ 𝟙 b) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ g ◁ leftZigzag adj'.unit adj'.counit ⊗≫ adj.counit ⊗≫ 𝟙 _ := by
        bicategory
    _ = adj.counit := by
        rw [adj'.left_triangle]; bicategory

/-- Lemma C.1 (2), the unit formula, in a bicategory: for `γ : g ≅ g`, `η' = (γF) ∘ η` iff
`γ = β`. -/
theorem unit_eq_iff (adj adj' : CategoryTheory.Bicategory.Adjunction f g) (γ : g ≅ g) :
    adj'.unit = adj.unit ≫ f ◁ γ.hom ↔ γ.hom = unitsComparison adj adj' := by
  constructor
  · intro h
    symm
    calc unitsComparison adj adj'
        = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ ((g ≫ f) ◁ γ.hom ≫ adj.counit ▷ g) ⊗≫ 𝟙 _ := by
          rw [unitsComparison, h]; bicategory
      _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ (adj.counit ▷ g ≫ 𝟙 b ◁ γ.hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = (ρ_ g).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ g).hom ≫ γ.hom := by
          bicategory
      _ = γ.hom := by
          rw [adj.right_triangle]; simp
  · intro h
    rw [h, unit_comp_whiskerLeft_unitsComparison]

/-- Lemma C.1 (2), the counit formula, in a bicategory: for `γ : g ≅ g`, `ε' = ε ∘ (Fγ⁻¹)`
iff `γ = β`. -/
theorem counit_eq_iff (adj adj' : CategoryTheory.Bicategory.Adjunction f g) (γ : g ≅ g) :
    adj'.counit = γ.inv ▷ f ≫ adj.counit ↔ γ.hom = unitsComparison adj adj' := by
  have key : adj'.counit = γ.inv ▷ f ≫ adj.counit ↔ γ.hom ▷ f ≫ adj'.counit = adj.counit := by
    constructor
    · intro h
      rw [h, ← Category.assoc, ← comp_whiskerRight, γ.hom_inv_id, id_whiskerRight,
        Category.id_comp]
    · intro h
      rw [← h, ← Category.assoc, ← comp_whiskerRight, γ.inv_hom_id, id_whiskerRight,
        Category.id_comp]
  rw [key]
  constructor
  · intro h
    symm
    calc unitsComparison adj adj'
        = 𝟙 _ ⊗≫ (g ◁ adj'.unit ≫ γ.hom ▷ (f ≫ g)) ⊗≫ adj'.counit ▷ g ⊗≫ 𝟙 _ := by
          rw [unitsComparison, ← h]; bicategory
      _ = 𝟙 _ ⊗≫ (γ.hom ▷ 𝟙 a ≫ g ◁ adj'.unit) ⊗≫ adj'.counit ▷ g ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = (ρ_ g).inv ≫ γ.hom ▷ 𝟙 a ≫ rightZigzag adj'.unit adj'.counit ≫ (λ_ g).hom := by
          bicategory
      _ = γ.hom := by
          rw [adj'.right_triangle]; simp
  · intro h
    rw [h, unitsComparison_whiskerRight_comp_counit]

/-- **Lemma C.1** (`cmp:lem:units`), part (2), in an arbitrary bicategory `𝒯`.  Let
`adj = (η, ε)` and `adj' = (η', ε')` be two adjunction structures on `f ⊣ g`, and
`β = (Gε) ∘ (η'G)` (`unitsComparison adj adj'`).  Then `β` is invertible, and an automorphism
`γ` of `g` satisfies `η' = (γF) ∘ η` iff it satisfies `ε' = ε ∘ (Fγ⁻¹)` iff `γ = β`; `β`
satisfies both.  Part (1) is `Bicategorical.twist`. -/
@[paper GL26 "cmp:lem:units" "(2)"]
theorem unitsComparisonIso_spec (adj adj' : CategoryTheory.Bicategory.Adjunction f g) :
    IsIso (unitsComparison adj adj') ∧
    adj'.unit = adj.unit ≫ f ◁ (unitsComparisonIso adj adj').hom ∧
    adj'.counit = (unitsComparisonIso adj adj').inv ▷ f ≫ adj.counit ∧
    ∀ γ : g ≅ g,
      (adj'.unit = adj.unit ≫ f ◁ γ.hom ↔ γ.hom = unitsComparison adj adj') ∧
      (adj'.counit = γ.inv ▷ f ≫ adj.counit ↔ γ.hom = unitsComparison adj adj') :=
  ⟨inferInstance, (unit_eq_iff adj adj' _).2 rfl, (counit_eq_iff adj adj' _).2 rfl,
    fun γ => ⟨unit_eq_iff adj adj' γ, counit_eq_iff adj adj' γ⟩⟩

end Bicategorical

/-! ### Lemma C.1 in `Triang` -/

namespace Triang

open CategoryTheory.Bicategory

variable {X Y : TriangCat.{v, u}} {f : X ⟶ Y} {g : Y ⟶ X}

/-- **Lemma C.1** (`cmp:lem:units`) in `𝒯 = Triang` (Definition B.8, `def:triang`), for two
triadjunctions `adj, adj' : f ⊣ g` (adjunctions in the 2-category `Triang`, Definition B.9):
(1) for an invertible 2-morphism `β : g ≅ g` of `Triang` (a trinatural automorphism),
`Bicategorical.twist adj β` is a triadjunction with unit `(βF) ∘ η` and counit `ε ∘ (Fβ⁻¹)`;
(2) `β = (Gε) ∘ (η'G)` is an invertible 2-morphism of `Triang`, and it is the unique one with
`η' = (βF) ∘ η`, equivalently `ε' = ε ∘ (Fβ⁻¹)`. -/
@[paper GL26 "cmp:lem:units" "in Triang"]
theorem twist_and_unitsComparisonIso_spec (adj adj' : Bicategory.Adjunction f g) :
    (∀ β : g ≅ g, (Bicategorical.twist adj β).unit = adj.unit ≫ f ◁ β.hom ∧
      (Bicategorical.twist adj β).counit = β.inv ▷ f ≫ adj.counit) ∧
    IsIso (Bicategorical.unitsComparison adj adj') ∧
    adj'.unit = adj.unit ≫ f ◁ (Bicategorical.unitsComparisonIso adj adj').hom ∧
    adj'.counit = (Bicategorical.unitsComparisonIso adj adj').inv ▷ f ≫ adj.counit ∧
    ∀ γ : g ≅ g,
      (adj'.unit = adj.unit ≫ f ◁ γ.hom ↔ γ.hom = Bicategorical.unitsComparison adj adj') ∧
      (adj'.counit = γ.inv ▷ f ≫ adj.counit ↔
        γ.hom = Bicategorical.unitsComparison adj adj') :=
  ⟨fun _ => ⟨rfl, rfl⟩, Bicategorical.unitsComparisonIso_spec adj adj'⟩

/-- The comparison `β` of two triadjunctions is, under the forgetful 2-functor to `Cat`, the
comparison `RelativeFM.Adjunction.unitsComparison` of the underlying adjunctions. -/
@[simp]
theorem unitsComparison_τ (adj adj' : Bicategory.Adjunction f g) :
    (Bicategorical.unitsComparison adj adj').τ =
      RelativeFM.Adjunction.unitsComparison (Adjunction.toCat adj) (Adjunction.toCat adj') := by
  ext c
  simp [Bicategorical.unitsComparison]

end Triang

/-! ### Lemma C.1 in `Triang`, in terms of functors -/

namespace Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasShift C ℤ] [HasShift D ℤ] {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [G.CommShift ℤ]

/-- **Lemma C.1 (1)** (`cmp:lem:units`) in `Triang`: if the unit and counit of `F ⊣ G` commute
with the shifts and `β : G ≅ G` does, then so do the unit `(βF) ∘ η` and counit `ε ∘ (Fβ⁻¹)` of
the twisted adjunction. -/
instance twist_commShift (adj : F ⊣ G) [adj.CommShift ℤ] (β : G ≅ G)
    [NatTrans.CommShift β.hom ℤ] : (twist adj β).CommShift ℤ :=
  CategoryTheory.Adjunction.CommShift.mk' _ ℤ
    (inferInstanceAs (NatTrans.CommShift (adj.unit ≫ whiskerLeft F β.hom) ℤ))

omit [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ] [G.CommShift ℤ] in
/-- `unitsComparison adj adj'` is the composite `(Gε) ∘ (η'G)` of whiskerings, with the
unitors and associator of `Cat`. -/
theorem unitsComparison_eq (adj adj' : F ⊣ G) :
    unitsComparison adj adj' = G.rightUnitor.inv ≫ whiskerLeft G adj'.unit ≫
      (Functor.associator G F G).inv ≫ whiskerRight adj.counit G ≫ G.leftUnitor.hom := by
  ext Y; simp

/-- **Lemma C.1 (2)** (`cmp:lem:units`) in `Triang`: the comparison `β = (Gε) ∘ (η'G)` of two
adjunction structures on `F ⊣ G` whose units and counits commute with the shifts commutes with
the shifts, i.e. is a (trinatural) 2-morphism of `Triang`. -/
instance unitsComparison_commShift (adj adj' : F ⊣ G) [adj.CommShift ℤ] [adj'.CommShift ℤ] :
    NatTrans.CommShift (unitsComparison adj adj') ℤ := by
  rw [unitsComparison_eq]; infer_instance

end Adjunction

end RelativeFM
