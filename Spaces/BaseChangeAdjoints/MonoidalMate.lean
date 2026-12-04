/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Adjunction.Mates
import StacksFrontier.CategoryTheory.Monoidal.ConjugateMonoidal

/-!
# Mates of monoidal transformations are monoidal (doctrinal adjunction)

Let `L₁ ⊣ R₁` and `L₂ ⊣ R₂` be adjunctions whose left adjoints are strong monoidal, so that the
right adjoints are lax monoidal (Mathlib's `Adjunction.rightAdjointLaxMonoidal`: the tensorator of
`R` is adjoint to `L(R X ⊗ R Y) ≅ L R X ⊗ L R Y ⟶ X ⊗ Y`).  For strong monoidal `G`, `H` and a
monoidal natural transformation `α : G ⋙ L₂ ⟶ L₁ ⋙ H`, the mate `R₁ ⋙ G ⟶ H ⋙ R₂` of `α`
(Mathlib's `mateEquiv`) is a monoidal natural transformation for these lax structures.  This is
the 2-cell half of Kelly's doctrinal adjunction (G. M. Kelly, *Doctrinal adjunction*, LNM 420,
1974).

GL26 (Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*) uses it in the
proof of **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`) with `Lᵢ` the derived
pullbacks `Lf^*`, `Lf'^*` of a square, `G = Lg^*`, `H = Lg'^*` and `α` the pseudofunctoriality
isomorphism of `(-)^*`.  The mate is the base change map `θ : Lg^* Rf_* ⟶ Rf'_* Lg'^*`, which is
therefore compatible with the lax monoidal structures of `Rf_*` and `Rf'_*` (the cup product
`Rf_*K ⊗ Rf_*L ⟶ Rf_*(K ⊗ L)`, Stacks 0B6C), as in Stacks 0H9A.  With `G = H = 𝟭` it says that
the conjugate of a monoidal isomorphism of left adjoints is monoidal; for instance, with `α` the
composition isomorphism `d_{f,g}` of `(-)^*`, the composition isomorphism of `R(-)_*`.

## Main results

* `map_rightAdjointLaxMonoidal_μ_comp_counit`, `map_rightAdjointLaxMonoidal_ε_comp_counit`: the
  structure maps of `R` followed by the counit.
* `isMonoidal_mateEquiv`: the mate of a monoidal natural transformation is monoidal.
* `isMonoidal_conjugateEquiv`: the conjugate of a monoidal natural transformation of strong
  monoidal left adjoints is monoidal for lax structures compatible with the adjunctions.
* `app_unit_comp_η_of_δ`, `isMonoidal_of_δ`: between strong monoidal functors, a natural
  transformation compatible with the comparison morphisms `δ` and invertible at `𝟙` is compatible
  with the counits `η`, hence monoidal.  (AxiomMath's `isMonoidal_of_η_of_δ` asks for both; the
  composition isomorphisms of derived pullback are only known to be compatible with `δ`, Stacks
  07A4 with 0D6D.)

Mathlib, and AxiomMath's `CategoryTheory.NatTrans.isMonoidal_of_η_of_δ`.
-/

open CategoryTheory MonoidalCategory Functor Functor.LaxMonoidal Functor.OplaxMonoidal

namespace RelativeFM.Spaces.BaseChangeAdjoints

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄} [Category.{v₁} C]
  [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D'] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']

section RightAdjoint

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.Monoidal]

/-- The tensorator of the right adjoint `R` (`Adjunction.rightAdjointLaxMonoidal`), mapped by `L`
and followed by the counit, is `L(R X ⊗ R Y) ≅ L R X ⊗ L R Y ⟶ X ⊗ Y`. -/
theorem map_rightAdjointLaxMonoidal_μ_comp_counit (X Y : D) :
    letI := adj.rightAdjointLaxMonoidal
    L.map (μ R X Y) ≫ adj.counit.app (X ⊗ Y) =
      δ L _ _ ≫ (adj.counit.app X ⊗ₘ adj.counit.app Y) := by
  let := adj.rightAdjointLaxMonoidal
  rw [Adjunction.rightAdjointLaxMonoidal_μ]
  simp [Adjunction.homEquiv_unit]

/-- The unit of the right adjoint `R` (`Adjunction.rightAdjointLaxMonoidal`), mapped by `L` and
followed by the counit, is `η : L 𝟙 ⟶ 𝟙`. -/
theorem map_rightAdjointLaxMonoidal_ε_comp_counit :
    letI := adj.rightAdjointLaxMonoidal
    L.map (ε R) ≫ adj.counit.app (𝟙_ D) = η L := by
  let := adj.rightAdjointLaxMonoidal
  rw [Adjunction.rightAdjointLaxMonoidal_ε]
  simp [Adjunction.homEquiv_unit]

end RightAdjoint

section StrongMonoidal

variable {F₁ F₂ : C ⥤ D} [F₁.Monoidal] [F₂.Monoidal]

/-- **The unit axiom follows from the tensor axiom**: between strong monoidal functors, a natural
transformation `σ` invertible at `𝟙` and compatible with the comparison morphisms `δ` at
`(𝟙, 𝟙)` is compatible with the counits `η`.  (Both `σ_𝟙 ≫ η F₂` and `η F₁` satisfy the left
unit law of `F₁` at `𝟙`, which determines a morphism `F₁ 𝟙 ⟶ 𝟙` since `F₁ 𝟙 ≅ 𝟙`.) -/
theorem app_unit_comp_η_of_δ (σ : F₁ ⟶ F₂) [IsIso (σ.app (𝟙_ C))]
    (hδ : σ.app (𝟙_ C ⊗ 𝟙_ C) ≫ δ F₂ (𝟙_ C) (𝟙_ C) =
      δ F₁ (𝟙_ C) (𝟙_ C) ≫ (σ.app (𝟙_ C) ⊗ₘ σ.app (𝟙_ C))) :
    σ.app (𝟙_ C) ≫ η F₂ = η F₁ := by
  have key : (σ.app (𝟙_ C) ≫ η F₂) ▷ F₁.obj (𝟙_ C) = η F₁ ▷ F₁.obj (𝟙_ C) := by
    rw [← cancel_epi (δ F₁ (𝟙_ C) (𝟙_ C)), ← cancel_mono (λ_ (F₁.obj (𝟙_ C))).hom,
      Category.assoc, Category.assoc, left_unitality_hom]
    have h1 : σ.app (𝟙_ C) ▷ F₁.obj (𝟙_ C) =
        (σ.app (𝟙_ C) ⊗ₘ σ.app (𝟙_ C)) ≫ F₂.obj (𝟙_ C) ◁ inv (σ.app (𝟙_ C)) := by
      rw [tensorHom_def_assoc, ← MonoidalCategory.whiskerLeft_comp]
      simp
    rw [comp_whiskerRight, h1, Category.assoc, Category.assoc, reassoc_of% hδ.symm,
      whisker_exchange_assoc, leftUnitor_naturality, left_unitality_hom_assoc,
      ← NatTrans.naturality_assoc]
    simp
  have key2 := congrArg (fun t => t ≫ 𝟙_ D ◁ η F₁) key
  simp only [← whisker_exchange] at key2
  rw [← whiskerRight_iff]
  exact (cancel_epi _).1 key2

/-- Between strong monoidal functors, a natural transformation invertible at `𝟙` and compatible
with the comparison morphisms `δ` is monoidal. -/
theorem isMonoidal_of_δ (σ : F₁ ⟶ F₂) [IsIso (σ.app (𝟙_ C))]
    (hδ : ∀ X Y : C, σ.app (X ⊗ Y) ≫ δ F₂ X Y = δ F₁ X Y ≫ (σ.app X ⊗ₘ σ.app Y)) :
    NatTrans.IsMonoidal σ :=
  NatTrans.isMonoidal_of_η_of_δ σ (app_unit_comp_η_of_δ σ (hδ _ _)) hδ

end StrongMonoidal

variable {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : C' ⥤ D'} {R₂ : D' ⥤ C'} {G : C ⥤ C'} {H : D ⥤ D'}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) [L₁.Monoidal] [L₂.Monoidal] [G.Monoidal] [H.Monoidal]

/-- **Doctrinal adjunction, for 2-cells.**  If `L₁ ⊣ R₁` and `L₂ ⊣ R₂` have strong monoidal left
adjoints, `G`, `H` are strong monoidal and `α : G ⋙ L₂ ⟶ L₁ ⋙ H` is a monoidal natural
transformation, then its mate `R₁ ⋙ G ⟶ H ⋙ R₂` is monoidal for the lax monoidal structures
`Adjunction.rightAdjointLaxMonoidal` of `R₁` and `R₂`. -/
theorem isMonoidal_mateEquiv (α : G ⋙ L₂ ⟶ L₁ ⋙ H) [NatTrans.IsMonoidal α] :
    letI := adj₁.rightAdjointLaxMonoidal
    letI := adj₂.rightAdjointLaxMonoidal
    NatTrans.IsMonoidal (mateEquiv adj₁ adj₂ α) := by
  let := adj₁.rightAdjointLaxMonoidal
  let := adj₂.rightAdjointLaxMonoidal
  have hθ := mateEquiv_counit adj₁ adj₂ α
  constructor
  · apply (adj₂.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, hθ,
      LaxMonoidal.comp_ε]
    have hu := NatTrans.IsMonoidal.unit (τ := α)
    simp only [LaxMonoidal.comp_ε, Category.assoc] at hu
    have e1 : L₂.map (G.map (ε R₁)) ≫ α.app (R₁.obj (𝟙_ D)) =
        α.app _ ≫ H.map (L₁.map (ε R₁)) := α.naturality (ε R₁)
    have e2 : L₂.map (ε G) ≫ α.app (𝟙_ C) = η L₂ ≫ ε H ≫ H.map (ε L₁) := by
      rw [← hu, Monoidal.η_ε_assoc]
    rw [reassoc_of% e1, ← H.map_comp, map_rightAdjointLaxMonoidal_ε_comp_counit, reassoc_of% e2,
      ← H.map_comp, Monoidal.ε_η, H.map_id, Category.comp_id, adj₂.counit_naturality,
      ← Category.assoc, map_rightAdjointLaxMonoidal_ε_comp_counit]
  · intro X Y
    apply (adj₂.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, hθ,
      LaxMonoidal.comp_μ]
    have hα := NatTrans.IsMonoidal.tensor (τ := α) (R₁.obj X) (R₁.obj Y)
    simp only [LaxMonoidal.comp_μ, Category.assoc] at hα
    have e1 : L₂.map (G.map (μ R₁ X Y)) ≫ α.app (R₁.obj (X ⊗ Y)) =
        α.app _ ≫ H.map (L₁.map (μ R₁ X Y)) := α.naturality (μ R₁ X Y)
    have e3 : L₂.map (μ G (R₁.obj X) (R₁.obj Y)) ≫ α.app _ =
        δ L₂ _ _ ≫ (α.app (R₁.obj X) ⊗ₘ α.app (R₁.obj Y)) ≫ μ H _ _ ≫
          H.map (μ L₁ (R₁.obj X) (R₁.obj Y)) := by
      rw [← hα, Monoidal.δ_μ_assoc]
    rw [reassoc_of% e1, ← H.map_comp, map_rightAdjointLaxMonoidal_μ_comp_counit, reassoc_of% e3,
      ← H.map_comp, Monoidal.μ_δ_assoc, ← LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
      adj₂.counit_naturality, ← Category.assoc (L₂.map (μ R₂ _ _)),
      map_rightAdjointLaxMonoidal_μ_comp_counit, Category.assoc]
    -- `δ_natural` holds up to unfolding `(R₁ ⋙ G).obj X = G.obj (R₁.obj X)`.
    erw [← δ_natural_assoc]
    rw [tensorHom_comp_tensorHom_assoc, hθ, hθ]
    rfl

section Conjugate

variable {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  [L₁.Monoidal] [L₂.Monoidal] [R₁.LaxMonoidal] [R₂.LaxMonoidal] [adj₁.IsMonoidal] [adj₂.IsMonoidal]

/-- **Doctrinal adjunction, for conjugates.**  If `L₁ ⊣ R₁` and `L₂ ⊣ R₂` have strong monoidal
left adjoints and lax monoidal right adjoints compatible with the adjunctions
(`Adjunction.IsMonoidal`, e.g. `Adjunction.rightAdjointLaxMonoidal`), the conjugate
`R₁ ⟶ R₂` of a monoidal natural transformation `σ : L₂ ⟶ L₁` is monoidal.  (The converse is
AxiomMath's `Adjunction.isMonoidal_conjugateEquiv_symm`.) -/
theorem isMonoidal_conjugateEquiv (σ : L₂ ⟶ L₁) [NatTrans.IsMonoidal σ] :
    NatTrans.IsMonoidal (conjugateEquiv adj₁ adj₂ σ) := by
  constructor
  · apply (adj₂.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
      conjugateEquiv_counit, Adjunction.map_ε_comp_counit_app_unit]
    rw [σ.naturality_assoc, Adjunction.map_ε_comp_counit_app_unit,
      NatTrans.IsMonoidal.app_unit_comp_η]
  · intro X Y
    apply (adj₂.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
      conjugateEquiv_counit, Adjunction.map_μ_comp_counit_app_tensor]
    rw [σ.naturality_assoc, Adjunction.map_μ_comp_counit_app_tensor,
      NatTrans.IsMonoidal.app_tensor_comp_δ_assoc, ← δ_natural_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, conjugateEquiv_counit,
      conjugateEquiv_counit]

end Conjugate

end RelativeFM.Spaces.BaseChangeAdjoints
