/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import StacksFrontier.CategoryTheory.Monoidal.ProjectionFormulaDualizable
import StacksFrontier.CategoryTheory.Monoidal.InternalHomStrengthTensorDual

/-!
# The canonical morphism of GL26 Proposition 5.12, for monoidal categories

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`): the categorical
part of its proof for perfect `B`.  Mathlib and the statements about monoidal categories of
AxiomMath's Stacks Project (Stacks 0A9T, 0ATN); nothing is assumed.

## Setting

`C`, `D` braided monoidal categories (`D_qc(X)`, `D_qc(Y)`), `F : C ⥤ D` a braided monoidal
functor (`Lf^*`) with a right adjoint `G` (`Rf_*`), which has a right adjoint `a` (`f^×`); an
object `E` of `D` and a right adjoint `H` of `- ⊗ E` (`𝐑𝓗om(E, -)`).

* `projectionMapRight adj E K : G E ⊗ K ⟶ G (E ⊗ F K)`, the projection map with the pulled back
  factor on the right (the shape of Stacks 08IN in the repository,
  `Spaces.BaseChange.projectionFormulaMap`): the adjoint of `δ : F (G E ⊗ K) ⟶ F G E ⊗ F K`
  followed by the counit.
* `projectionFormulaMap_eq`: AxiomMath's projection map `K ⊗ G E ⟶ G (F K ⊗ E)` (factor on the
  left) is `projectionMapRight` conjugated by the braidings, because `F` is braided.
* `tensorComparison adj adj' adjE G B : H (a G) ⊗ F B ⟶ H (a (G ⊗ B))`, **the canonical morphism
  of Proposition 5.12**, defined when the projection maps are invertible: the composite

  `H (a G) ⊗ F B ≅ F B ⊗ H (a G) ⟶ H (F B ⊗ a G) ⟶ H (a (B ⊗ G)) ≅ H (a (G ⊗ B))`

  of the braiding, the strength of the internal Hom (the tensor–Hom diagonal of Stacks 0BYS:
  the adjoint of the associator followed by the evaluation), `H` of the comparison
  `F B ⊗ a G ⟶ a (B ⊗ G)` of Stacks 0A9S (48.8.0.1 in two variables: the adjoint of the inverse
  projection map followed by the counit of `G ⊣ a`), and the braiding.
* `tensorComparison_naturality`, `tensorComparisonNatTrans`: it is natural in `B`;
  `tensorComparison_naturality_left`: it is natural in `G` (from the naturality of the strength,
  `internalHomStrength_naturality_right`, and of the comparison, `comparison_naturality_right`).
* `homEquiv_symm_tensorComparison`: its adjoint is the composite of GL26 (below).
* **`isIso_tensorComparison`: if `B` has a dual, the canonical morphism is an isomorphism.**

## Relation to GL26

GL26 defines the morphism as the adjoint, for `Rf_*(E ⊗ -) ⊣ 𝐑𝓗om(E, f^×(-))`, of
`Rf_*(E ⊗ 𝐑𝓗om(E, f^×G) ⊗ Lf^*B) ≅ Rf_*(E ⊗ 𝐑𝓗om(E, f^×G)) ⊗ B ⟶ G ⊗ B` (the projection formula
and the counit), and proves that it is invertible for perfect `B` by a chain of adjunction
isomorphisms whose compatibility with the morphism is left to the reader.  Here the adjunction
`Rf_*(- ⊗ E) ⊣ 𝐑𝓗om(E, f^×(-))` is a composite of two adjunctions, and the morphism is written
as the composite of the two corresponding canonical maps (for `- ⊗ E ⊣ 𝐑𝓗om(E, -)` and for
`Rf_* ⊣ f^×`), with the symmetry of `⊗` written out.  `homEquiv_symm_tensorComparison` proves that
this is GL26's morphism: its adjoint for `Rf_*(- ⊗ E) ⊣ 𝐑𝓗om(E, f^×(-))` is the interchange
`Rf_*((𝐑𝓗om(E, f^×G) ⊗ Lf^*B) ⊗ E) ≅ Rf_*((𝐑𝓗om(E, f^×G) ⊗ E) ⊗ Lf^*B)`, the inverse of the
projection map, and the counit tensored with `B`.  (GL26 writes `E` on the left; the adjunction
`- ⊗ E ⊣ 𝐑𝓗om(E, -)` of the repository, AxiomMath's Stacks 08J8, has it on the right.)

## Non-vacuity

The hypotheses are type classes and adjunctions; they are instantiated at `D_qc` of algebraic
spaces in `Spaces/QuasiPerfectRest/Prop512Perfect.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal

namespace RelativeFM.Spaces.QuasiPerfectRest

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  {F : C ⥤ D} [F.Braided] {G : D ⥤ C} (adj : F ⊣ G)

/-- **The projection map with the pulled back factor on the right**, `G E ⊗ K ⟶ G (E ⊗ F K)`:
the adjoint of `δ : F (G E ⊗ K) ⟶ F G E ⊗ F K` followed by the counit in the first factor. -/
def projectionMapRight (E : D) (K : C) : G.obj E ⊗ K ⟶ G.obj (E ⊗ F.obj K) :=
  adj.homEquiv _ _ (δ F (G.obj E) K ≫ adj.counit.app E ▷ F.obj K)

/-- The projection map with the factor on the right is natural in the pushed-forward
variable. -/
theorem projectionMapRight_naturality_left {E E' : D} (g : E ⟶ E') (K : C) :
    G.map g ▷ K ≫ projectionMapRight adj E' K =
      projectionMapRight adj E K ≫ G.map (g ▷ F.obj K) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  simp only [projectionMapRight, Equiv.symm_apply_apply, Category.assoc]
  rw [← δ_natural_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  exact congrArg (fun φ => δ F (G.obj E) K ≫ φ ▷ F.obj K) (adj.counit.naturality g)

/-- The projection map with the factor on the left (AxiomMath's
`MonoidalProjectionFormula.projectionFormulaMap`) is the one with the factor on the right
conjugated by the braidings, for a braided monoidal functor. -/
theorem projectionFormulaMap_eq (E : D) (K : C) :
    MonoidalProjectionFormula.projectionFormulaMap adj E K =
      (β_ K (G.obj E)).hom ≫ projectionMapRight adj E K ≫ G.map (β_ (F.obj K) E).inv := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, MonoidalProjectionFormula.map_projectionFormulaMap_comp_counit,
    Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    projectionMapRight, Equiv.symm_apply_apply, Functor.map_braiding_assoc]
  simp only [Category.assoc]
  rw [Functor.Monoidal.μ_δ_assoc, ← BraidedCategory.braiding_naturality_right_assoc]
  exact (congrArg (fun φ => δ F K (G.obj E) ≫ F.obj K ◁ adj.counit.app E ≫ φ)
    (β_ (F.obj K) E).hom_inv_id).trans
      (congrArg (fun φ => δ F K (G.obj E) ≫ φ) (Category.comp_id _)) |>.symm

/-- If the projection maps with the factor on the right are invertible, so are those with the
factor on the left. -/
theorem isIso_projectionFormulaMap [∀ (E : D) (K : C), IsIso (projectionMapRight adj E K)]
    (E : D) (K : C) : IsIso (MonoidalProjectionFormula.projectionFormulaMap adj E K) := by
  rw [projectionFormulaMap_eq]
  infer_instance

omit [BraidedCategory D] in
/-- The strength `K ⊗ H(L) ⟶ H(K ⊗ L)` of an internal-hom adjunction is natural in `L`. -/
@[reassoc]
theorem internalHomStrength_naturality_right {M : D} {H : D ⥤ D} (a : tensorRight M ⊣ H) (K : D)
    {L L' : D} (l : L ⟶ L') :
    K ◁ H.map l ≫ internalHomStrength a K L' = internalHomStrength a K L ≫ H.map (K ◁ l) := by
  apply (a.homEquiv _ _).symm.injective
  rw [a.homEquiv_naturality_left_symm, a.homEquiv_naturality_right_symm]
  simp only [internalHomStrength, Equiv.symm_apply_apply]
  change (K ◁ H.map l) ▷ M ≫ (α_ K (H.obj L') M).hom ≫ K ◁ a.counit.app L' =
    ((α_ K (H.obj L) M).hom ≫ K ◁ a.counit.app L) ≫ K ◁ l
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun φ => (α_ K (H.obj L) M).hom ≫ K ◁ φ) (a.counit.naturality l)

/-- The comparison map `F K ⊗ a L ⟶ a (K ⊗ L)` (Stacks 0A9S) is natural in `L`. -/
@[reassoc]
theorem comparison_naturality_right {a : C ⥤ D} (adj' : G ⊣ a)
    [∀ (E : D) (K : C), IsIso (MonoidalProjectionFormula.projectionFormulaMap adj E K)]
    (K : C) {L L' : C} (l : L ⟶ L') :
    F.obj K ◁ a.map l ≫ MonoidalProjectionFormula.comparison adj adj' K L' =
      MonoidalProjectionFormula.comparison adj adj' K L ≫ a.map (K ◁ l) := by
  apply (adj'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    MonoidalProjectionFormula.map_comparison_comp_counit,
    MonoidalProjectionFormula.map_comparison_comp_counit]
  have h' : G.map (F.obj K ◁ a.map l) ≫
      inv (MonoidalProjectionFormula.projectionFormulaMap adj (a.obj L') K) =
      inv (MonoidalProjectionFormula.projectionFormulaMap adj (a.obj L) K) ≫
        K ◁ G.map (a.map l) := by
    rw [IsIso.comp_inv_eq, Category.assoc,
      MonoidalProjectionFormula.projectionFormulaMap_naturality_right, IsIso.inv_hom_id_assoc]
  rw [reassoc_of% h', ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun φ => inv (MonoidalProjectionFormula.projectionFormulaMap adj (a.obj L) K) ≫
    K ◁ φ) (adj'.counit.naturality l)

variable {a : C ⥤ D} (adj' : G ⊣ a) {E : D} {H : D ⥤ D} (adjE : tensorRight E ⊣ H)
  [∀ (E : D) (K : C), IsIso (projectionMapRight adj E K)]

/-- **The canonical morphism of GL26 Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), for monoidal
categories: `H (a G) ⊗ F B ⟶ H (a (G ⊗ B))`, i.e. `𝐑𝓗om(E, f^×G) ⊗ Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗ B))`.
The braiding, followed by the strength `F B ⊗ H (a G) ⟶ H (F B ⊗ a G)` of the internal Hom, by
`H` of the comparison `F B ⊗ a G ⟶ a (B ⊗ G)` (the adjoint of the inverse projection map followed
by the counit of `G ⊣ a`), and by `H a` of the braiding. -/
def tensorComparison (G₀ B : C) : H.obj (a.obj G₀) ⊗ F.obj B ⟶ H.obj (a.obj (G₀ ⊗ B)) :=
  haveI := isIso_projectionFormulaMap adj
  (β_ (H.obj (a.obj G₀)) (F.obj B)).hom ≫ internalHomStrength adjE (F.obj B) (a.obj G₀) ≫
    H.map (MonoidalProjectionFormula.comparison adj adj' B G₀ ≫ a.map (β_ B G₀).hom)

/-- The canonical morphism of Proposition 5.12 is natural in `B`. -/
theorem tensorComparison_naturality (G₀ : C) {B B' : C} (b : B ⟶ B') :
    H.obj (a.obj G₀) ◁ F.map b ≫ tensorComparison adj adj' adjE G₀ B' =
      tensorComparison adj adj' adjE G₀ B ≫ H.map (a.map (G₀ ◁ b)) := by
  have := isIso_projectionFormulaMap adj
  simp only [tensorComparison, Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    reassoc_of% (internalHomStrength_naturality_left adjE (F.map b) (a.obj G₀)), ← H.map_comp,
    ← H.map_comp, MonoidalProjectionFormula.comparison_naturality_left_assoc, ← a.map_comp,
    BraidedCategory.braiding_naturality_left, a.map_comp, Category.assoc]

/-- The canonical morphism of Proposition 5.12 as a morphism of functors of `B`:
`H (a G) ⊗ F(-) ⟶ H (a (G ⊗ -))`. -/
@[simps]
def tensorComparisonNatTrans (G₀ : C) :
    F ⋙ tensorLeft (H.obj (a.obj G₀)) ⟶ tensorLeft G₀ ⋙ a ⋙ H where
  app B := tensorComparison adj adj' adjE G₀ B
  naturality _ _ b := tensorComparison_naturality adj adj' adjE G₀ b

/-- The canonical morphism of Proposition 5.12 is natural in `G`. -/
@[reassoc]
theorem tensorComparison_naturality_left {G₀ G₀' : C} (g : G₀ ⟶ G₀') (B : C) :
    H.map (a.map g) ▷ F.obj B ≫ tensorComparison adj adj' adjE G₀' B =
      tensorComparison adj adj' adjE G₀ B ≫ H.map (a.map (g ▷ B)) := by
  have := isIso_projectionFormulaMap adj
  simp only [tensorComparison, Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc,
    reassoc_of% (internalHomStrength_naturality_right adjE (F.obj B) (a.map g)), ← H.map_comp,
    ← H.map_comp, comparison_naturality_right_assoc, ← a.map_comp,
    BraidedCategory.braiding_naturality_right, a.map_comp, Category.assoc]

/-- **Proposition 5.12 for a dualizable `B`**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`, the case of a
perfect `B`), for monoidal categories: if `B` has a dual `B'`, the canonical morphism
`H (a G) ⊗ F B ⟶ H (a (G ⊗ B))` is an isomorphism.  The strength is invertible because `F B` is
dualizable (Stacks 0ATN, AxiomMath's `isIso_internalHomStrength_of_dual`), and the comparison
because `B` is (Stacks 0A9T, AxiomMath's `isIso_comparison_of_exactPairing`). -/
theorem isIso_tensorComparison (G₀ B B' : C) [ExactPairing B B'] :
    IsIso (tensorComparison adj adj' adjE G₀ B) := by
  have := isIso_projectionFormulaMap adj
  let _ := ExactPairing.map F B B'
  have := isIso_internalHomStrength_of_dual adjE (F.obj B) (F.obj B') (a.obj G₀)
  have := MonoidalProjectionFormula.isIso_comparison_of_exactPairing adj adj' B B' G₀
  unfold tensorComparison
  infer_instance

/-- **The canonical morphism is GL26's**: its adjoint, for the composite adjunction
`G (- ⊗ E) ⊣ H (a (-))` (`Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))`), is

`G ((H (a G₀) ⊗ F B) ⊗ E) ≅ G ((H (a G₀) ⊗ E) ⊗ F B) ≅ G (H (a G₀) ⊗ E) ⊗ B ⟶ G₀ ⊗ B`,

the interchange of the last two factors (written with the braidings and the associator),
followed by the inverse of the projection map and by the counit of the composite adjunction
tensored with `B`.  This is the definition in the proof of Proposition 5.12
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`). -/
theorem homEquiv_symm_tensorComparison (G₀ B : C) :
    ((adjE.comp adj').homEquiv _ _).symm (tensorComparison adj adj' adjE G₀ B) =
      G.map ((β_ (H.obj (a.obj G₀)) (F.obj B)).hom ▷ E ≫
          (α_ (F.obj B) (H.obj (a.obj G₀)) E).hom ≫
          (β_ (F.obj B) (H.obj (a.obj G₀) ⊗ E)).hom) ≫
        inv (projectionMapRight adj (H.obj (a.obj G₀) ⊗ E) B) ≫
        (adjE.comp adj').counit.app G₀ ▷ B := by
  have := isIso_projectionFormulaMap adj
  -- the strength, transposed
  have hs : internalHomStrength adjE (F.obj B) (a.obj G₀) ▷ E ≫
      adjE.counit.app (F.obj B ⊗ a.obj G₀) =
        (α_ (F.obj B) (H.obj (a.obj G₀)) E).hom ≫ F.obj B ◁ adjE.counit.app (a.obj G₀) :=
    (adjE.homEquiv_counit (g := internalHomStrength adjE (F.obj B) (a.obj G₀))).symm.trans
      (Equiv.symm_apply_apply _ _)
  -- the comparison, transposed
  have hc : G.map (MonoidalProjectionFormula.comparison adj adj' B G₀ ≫ a.map (β_ B G₀).hom) ≫
      adj'.counit.app (G₀ ⊗ B) =
        G.map (β_ (F.obj B) (a.obj G₀)).hom ≫ inv (projectionMapRight adj (a.obj G₀) B) ≫
          adj'.counit.app G₀ ▷ B := by
    have hinv : inv (MonoidalProjectionFormula.projectionFormulaMap adj (a.obj G₀) B) =
        G.map (β_ (F.obj B) (a.obj G₀)).hom ≫ inv (projectionMapRight adj (a.obj G₀) B) ≫
          (β_ B (G.obj (a.obj G₀))).inv := by
      apply IsIso.inv_eq_of_hom_inv_id
      rw [projectionFormulaMap_eq]
      simp only [Category.assoc, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp,
        IsIso.hom_inv_id_assoc, Iso.hom_inv_id]
    have hn := adj'.counit.naturality (β_ B G₀).hom
    simp only [Functor.comp_map, Functor.id_map] at hn
    rw [G.map_comp, Category.assoc, hn,
      reassoc_of% (MonoidalProjectionFormula.map_comparison_comp_counit adj adj' B G₀), hinv]
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  -- naturality of the inverse projection map
  have hp : G.map (adjE.counit.app (a.obj G₀) ▷ F.obj B) ≫
      inv (projectionMapRight adj (a.obj G₀) B) =
        inv (projectionMapRight adj (H.obj (a.obj G₀) ⊗ E) B) ≫
          G.map (adjE.counit.app (a.obj G₀)) ▷ B := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (projectionMapRight_naturality_left adj (adjE.counit.app (a.obj G₀)) B).symm
  have hm := adjE.counit.naturality
    (MonoidalProjectionFormula.comparison adj adj' B G₀ ≫ a.map (β_ B G₀).hom)
  simp only [Functor.comp_map, Functor.id_map, Functor.flip_obj_map, curriedTensor_map_app] at hm
  rw [Adjunction.homEquiv_counit, Adjunction.comp_counit_app, Adjunction.comp_counit_app]
  simp only [Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app, tensorComparison,
    comp_whiskerRight, Category.assoc, ← G.map_comp_assoc]
  rw [hm, reassoc_of% hs]
  simp only [G.map_comp, Category.assoc]
  have hb : F.obj B ◁ adjE.counit.app (a.obj G₀) ≫ (β_ (F.obj B) (a.obj G₀)).hom =
      (β_ (F.obj B) (H.obj (a.obj G₀) ⊗ E)).hom ≫ adjE.counit.app (a.obj G₀) ▷ F.obj B :=
    BraidedCategory.braiding_naturality_right _ _
  rw [← G.map_comp_assoc (MonoidalProjectionFormula.comparison adj adj' B G₀), hc,
    ← G.map_comp_assoc (F.obj B ◁ adjE.counit.app (a.obj G₀)), hb, G.map_comp, Category.assoc,
    reassoc_of% hp]

end RelativeFM.Spaces.QuasiPerfectRest
