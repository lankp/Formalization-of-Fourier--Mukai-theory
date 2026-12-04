/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The evaluation along the diagonal and the counit (category theory)

Used for GL26 Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): for `π : C ⟶ P` with
projections `p₁, p₂ : C ×_P C ⟶ C` and diagonal `Δ`, the transform with kernel `𝒪_{C ×_P C}` is
`Rp₂_*Lp₁^*`, its map to the identity induced by `𝒪 ⟶ RΔ_*𝒪` is "restriction to the diagonal", and
the base change map `Lπ^*Rπ_* ⟶ Rp₂_*Lp₁^*` identifies it with the counit of `Lπ^* ⊣ Rπ_*`.

This file proves the last statement for adjunctions `Lπ ⊣ Rπ`, `L₂ ⊣ R₂`, `LΔ ⊣ RΔ` with
`RΔ ⋙ R₂` an equivalence (`Δ ≫ p₂ = 𝟙`), a functor `L₁`, and isomorphisms
`Ξ : L₁ ⋙ LΔ ⋙ RΔ ⋙ R₂ ≅ 𝟭`, `σ : Lπ ⋙ L₂ ≅ Lπ ⋙ L₁` (pseudofunctoriality of pullback and
pushforward for `Δ ≫ p₁ = 𝟙`, `Δ ≫ p₂ = 𝟙`, `p₂ ≫ π = p₁ ≫ π`), **without any coherence between
`Ξ` and `σ`**:

* `diagEval`: the natural transformation `L₁ ⋙ R₂ ⟶ 𝟭`, `R₂(η^Δ)` followed by `Ξ`;
* `exists_counit_lift`: for a natural transformation `lam : Rπ ⋙ Lπ ⟶ L₁ ⋙ R₂` whose transposes
  are `σ ≫ L₁ ε^π` (a base change map), there is `lam'` with `lam' ≫ diagEval = ε^π`, differing
  from `lam` by a natural automorphism of `Lπ`; so `lam'` is invertible wherever `lam` is.

The automorphism is the composite `Lπ ⟶ Lπ ⋙ L₂ ⋙ LΔ ⋙ RΔ ⋙ R₂ ⟶ Lπ ⋙ L₁ ⋙ LΔ ⋙ RΔ ⋙ R₂ ⟶ Lπ` of
the unit of `L₂ ⋙ LΔ ⊣ RΔ ⋙ R₂`, of `σ` and of `Ξ`; the unit is invertible because `RΔ ⋙ R₂` is an
equivalence.
-/

open CategoryTheory CategoryTheory.Functor

namespace RelativeFM.Spaces.Elliptic

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {P₀ : Type u₁} {D₀ : Type u₂} {W₀ : Type u₃} [Category.{v₁} P₀] [Category.{v₂} D₀]
  [Category.{v₃} W₀]
  {Lπ : P₀ ⥤ D₀} {Rπ : D₀ ⥤ P₀} (adjπ : Lπ ⊣ Rπ)
  {L₂ : D₀ ⥤ W₀} {R₂ : W₀ ⥤ D₀} (adj₂ : L₂ ⊣ R₂)
  {LΔ : W₀ ⥤ D₀} {RΔ : D₀ ⥤ W₀} (adjΔ : LΔ ⊣ RΔ)
  (L₁ : D₀ ⥤ W₀) (Ξ : L₁ ⋙ LΔ ⋙ RΔ ⋙ R₂ ≅ 𝟭 D₀)

/-- **The evaluation along the diagonal** `L₁ ⋙ R₂ ⟶ 𝟭`: `R₂` of the unit of `LΔ ⊣ RΔ` at `L₁ F`,
followed by `Ξ : L₁ ⋙ LΔ ⋙ RΔ ⋙ R₂ ≅ 𝟭`. -/
def diagEval : L₁ ⋙ R₂ ⟶ 𝟭 D₀ where
  app F := R₂.map (adjΔ.unit.app (L₁.obj F)) ≫ Ξ.hom.app F
  naturality F F' φ := by
    have h1 := adjΔ.unit.naturality (L₁.map φ)
    have h2 := Ξ.hom.naturality φ
    simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at h1 h2 ⊢
    rw [← R₂.map_comp_assoc, h1, R₂.map_comp_assoc, h2, Category.assoc]

variable (σ : Lπ ⋙ L₂ ≅ Lπ ⋙ L₁)

/-- The natural endomorphism of `Lπ` that measures the difference between a base change map and
the counit: `Lπ ⟶ Lπ ⋙ L₂ ⋙ LΔ ⋙ RΔ ⋙ R₂ ⟶ Lπ ⋙ L₁ ⋙ LΔ ⋙ RΔ ⋙ R₂ ⟶ Lπ`. -/
def diagTwist : Lπ ⟶ Lπ where
  app N := (adj₂.comp adjΔ).unit.app (Lπ.obj N) ≫ R₂.map (RΔ.map (LΔ.map (σ.hom.app N))) ≫
    Ξ.hom.app (Lπ.obj N)
  naturality N N' ν := by
    have h1 := (adj₂.comp adjΔ).unit.naturality (Lπ.map ν)
    have h2 := σ.hom.naturality ν
    have h3 := Ξ.hom.naturality (Lπ.map ν)
    simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at h1 h2 h3
    rw [reassoc_of% h1, ← R₂.map_comp_assoc, ← RΔ.map_comp, ← LΔ.map_comp, h2, LΔ.map_comp,
      RΔ.map_comp, R₂.map_comp_assoc, h3, Category.assoc, Category.assoc]

/-- `diagTwist` is invertible when `RΔ ⋙ R₂` is an equivalence: the unit of its left adjoint is
then invertible. -/
instance isIso_diagTwist [(RΔ ⋙ R₂).IsEquivalence] : IsIso (diagTwist adj₂ adjΔ L₁ Ξ σ) := by
  have := (adj₂.comp adjΔ).isEquivalence_left_of_isEquivalence_right
  have : ∀ N, IsIso ((diagTwist adj₂ adjΔ L₁ Ξ σ).app N) := fun N => by
    dsimp only [diagTwist]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- A base change map followed by the evaluation along the diagonal is the counit, up to the
endomorphism `diagTwist` of `Lπ`. -/
theorem baseChange_comp_diagEval (lam : Rπ ⋙ Lπ ⟶ L₁ ⋙ R₂)
    (hlam : ∀ F : D₀, (adj₂.homEquiv _ _).symm (lam.app F) =
      σ.hom.app (Rπ.obj F) ≫ L₁.map (adjπ.counit.app F)) (F : D₀) :
    lam.app F ≫ (diagEval adjΔ L₁ Ξ).app F =
      (diagTwist adj₂ adjΔ L₁ Ξ σ).app (Rπ.obj F) ≫ adjπ.counit.app F := by
  have hl : lam.app F = adj₂.unit.app _ ≫
      R₂.map (σ.hom.app (Rπ.obj F) ≫ L₁.map (adjπ.counit.app F)) := by
    rw [← hlam F]
    exact ((adj₂.homEquiv _ _).apply_symm_apply (lam.app F)).symm.trans
      (Adjunction.homEquiv_unit _ _ _ _)
  have h1 := adjΔ.unit.naturality (σ.hom.app (Rπ.obj F) ≫ L₁.map (adjπ.counit.app F))
  have h2 := Ξ.hom.naturality (adjπ.counit.app F)
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at h1 h2
  dsimp only [diagEval, diagTwist]
  rw [hl, Category.assoc, ← R₂.map_comp_assoc, h1, R₂.map_comp_assoc, LΔ.map_comp, RΔ.map_comp,
    R₂.map_comp_assoc, h2, Adjunction.comp_unit_app]
  simp only [Functor.comp_obj, Functor.id_obj, Category.assoc]

/-- **The base change map can be corrected to lift the counit**: there is a natural
transformation `lam' : Rπ ⋙ Lπ ⟶ L₁ ⋙ R₂` with `lam' ≫ diagEval = ε^π`, invertible at every object
at which `lam` is. -/
theorem exists_counit_lift [(RΔ ⋙ R₂).IsEquivalence] (lam : Rπ ⋙ Lπ ⟶ L₁ ⋙ R₂)
    (hlam : ∀ F : D₀, (adj₂.homEquiv _ _).symm (lam.app F) =
      σ.hom.app (Rπ.obj F) ≫ L₁.map (adjπ.counit.app F)) :
    ∃ lam' : Rπ ⋙ Lπ ⟶ L₁ ⋙ R₂, lam' ≫ diagEval adjΔ L₁ Ξ = adjπ.counit ∧
      ∀ F : D₀, IsIso (lam.app F) → IsIso (lam'.app F) := by
  refine ⟨whiskerLeft Rπ (inv (diagTwist adj₂ adjΔ L₁ Ξ σ)) ≫ lam, ?_, fun F hF => ?_⟩
  · ext F
    rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc,
      baseChange_comp_diagEval adjπ adj₂ adjΔ L₁ Ξ σ lam hlam F, whiskerLeft_app,
      ← NatTrans.comp_app_assoc, IsIso.inv_hom_id, NatTrans.id_app, Category.id_comp]
  · rw [NatTrans.comp_app]
    infer_instance

end RelativeFM.Spaces.Elliptic
