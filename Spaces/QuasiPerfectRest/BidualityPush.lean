/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.TensorComparison
import StacksFrontier.CategoryTheory.Monoidal.InternalHomOfDualizable

/-!
# The pushforward of a biduality morphism, for monoidal categories

The categorical core of GL26 **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`): for
an `f`-quasi-perfect `E` and a perfect `P`, `Rf_*(P ⊗ ν_E)` is an isomorphism, where
`ν_E : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, ω), ω)` is the biduality morphism (`ω = f^×𝒪`).  GL26 obtains this from
`ν_E ⊗ P ≅ ν_{E ⊗ P}` and the identification of `Rf_*(ν_{E ⊗ P})` with the biduality morphism of the
perfect object `Rf_*(E ⊗ P)`; here the same facts are used through the universal property of
internal Homs (an evaluation `e : I ⊗ K ⟶ L` with `g ↦ g ▷ K ≫ e` bijective, the hypothesis shape of
AxiomMath's `StacksFrontier.CategoryTheory.Monoidal.InternalHomOfDualizable`).  Mathlib and the
monoidal-category statements of AxiomMath only; nothing is assumed.

## Setting

`C`, `D` braided monoidal categories (`D_qc(X)`, `D_qc(Y)`), `F : C ⥤ D` braided monoidal (`Lf^*`)
with right adjoint `G` (`Rf_*`), which has a right adjoint `a` (`f^×`); the projection maps of
`F ⊣ G` are invertible (Stacks 08IN).

## Main results

* `bijective_whiskerLeft_comp_of_tensorHomBijective`: for `K` dualizable and an internal Hom
  `(N, e)` from `K` to `𝟙`, morphisms `Z ⟶ K` are morphisms `N ⊗ Z ⟶ 𝟙` (`x ↦ N ◁ x ≫ e`).
* `bijective_twistEvaluation`: an internal Hom `I` from `E` gives the internal Hom `I ⊗ P'` from
  `P ⊗ E` for an exact pairing `P ⊣ P'` (Lemma 2.10 / Stacks 08J9 in this form);
  `whiskerLeft_tensorLeftHomEquiv_twistEvaluation` is the zigzag identity relating it to `I`.
* `bijective_pushEvaluation`: `G` carries an internal Hom into `a 𝟙` to an internal Hom into `𝟙`
  (the content of Lemma 5.9 used here), through the pairing `pushPairing`.
* `isIso_map_whiskerLeft_of_biduality`: **`G (P ◁ ν)` is an isomorphism** for `ν` a biduality
  morphism into `a 𝟙`, `P` dualizable and `G (P ⊗ E)` dualizable.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal

namespace RelativeFM.Spaces.QuasiPerfectRest

universe v₁ v₂ u₁ u₂

/-! ### Internal Homs out of a dualizable object -/

section Dual

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- For an exact pairing `K ⊣ K'`, the evaluation `K' ⊗ K ⟶ 𝟙` exhibits `K'` as an internal Hom
from `K` to `𝟙`. -/
theorem bijective_whiskerRight_comp_evaluation (K K' : C) [ExactPairing K K'] (T : C) :
    Function.Bijective fun g : T ⟶ K' => g ▷ K ≫ ε_ K K' := by
  have h : (fun g : T ⟶ K' => g ▷ K ≫ ε_ K K') =
      (tensorRightHomEquiv T K K' (𝟙_ C)).symm ∘ fun g => g ≫ (λ_ K').inv := by
    funext g
    simp only [Function.comp_apply, tensorRightHomEquiv, Equiv.coe_fn_symm_mk, comp_whiskerRight,
      Category.assoc]
    monoidal
  rw [h]
  exact (Equiv.bijective _).comp ⟨fun a b hab => by simpa using congrArg (· ≫ (λ_ K').hom) hab,
    fun y => ⟨y ≫ (λ_ K').hom, by simp⟩⟩

/-- For an exact pairing `K ⊣ K'`, morphisms `Z ⟶ K` are morphisms `K' ⊗ Z ⟶ 𝟙`, by
`x ↦ K' ◁ x ≫ ε`. -/
theorem bijective_whiskerLeft_comp_evaluation (K K' : C) [ExactPairing K K'] (Z : C) :
    Function.Bijective fun x : Z ⟶ K => K' ◁ x ≫ ε_ K K' := by
  have h : (fun x : Z ⟶ K => K' ◁ x ≫ ε_ K K') =
      (tensorLeftHomEquiv Z K K' (𝟙_ C)).symm ∘ fun x => x ≫ (ρ_ K).inv := by
    funext x
    simp only [Function.comp_apply, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  rw [h]
  exact (Equiv.bijective _).comp ⟨fun a b hab => by simpa using congrArg (· ≫ (ρ_ K).hom) hab,
    fun y => ⟨y ≫ (ρ_ K).hom, by simp⟩⟩

/-- The counit of `- ⊗ K ⊣ H` exhibits `H L` as an internal Hom from `K` to `L`. -/
theorem bijective_whiskerRight_comp_counit {K : C} {H : C ⥤ C} (adj : tensorRight K ⊣ H) (L T : C) :
    Function.Bijective fun g : T ⟶ H.obj L => g ▷ K ≫ adj.counit.app L := by
  have h : (fun g : T ⟶ H.obj L => g ▷ K ≫ adj.counit.app L) = (adj.homEquiv T L).symm := by
    funext g
    rw [Adjunction.homEquiv_counit]
    rfl
  rw [h]
  exact (adj.homEquiv T L).symm.bijective

/-- **Internal Homs into `𝟙` out of a dualizable object, read the other way.**  If `K` has a right
dual and `e : N ⊗ K ⟶ 𝟙` exhibits `N` as an internal Hom from `K` to `𝟙`, then morphisms
`Z ⟶ K` are morphisms `N ⊗ Z ⟶ 𝟙`, by `x ↦ N ◁ x ≫ e`. -/
theorem bijective_whiskerLeft_comp_of_tensorHomBijective (K K' : C) [ExactPairing K K'] {N : C}
    {e : N ⊗ K ⟶ 𝟙_ C} (h : ∀ T : C, Function.Bijective fun g : T ⟶ N => g ▷ K ≫ e) (Z : C) :
    Function.Bijective fun x : Z ⟶ K => N ◁ x ≫ e := by
  obtain ⟨θ, hθ⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective e (ε_ K K') h
    (bijective_whiskerRight_comp_evaluation K K')
  have hf : (fun x : Z ⟶ K => N ◁ x ≫ e) =
      (fun y => θ.hom ▷ Z ≫ y) ∘ fun x : Z ⟶ K => K' ◁ x ≫ ε_ K K' := by
    funext x
    simp only [Function.comp_apply, ← hθ, whisker_exchange_assoc]
  rw [hf]
  refine Function.Bijective.comp ⟨fun a b hab => ?_, fun y => ⟨inv (θ.hom ▷ Z) ≫ y, by simp⟩⟩
    (bijective_whiskerLeft_comp_evaluation K K' Z)
  simpa using congrArg (fun y => inv (θ.hom ▷ Z) ≫ y) hab

/-- **Twisting an internal Hom by a dualizable object.**  If `e : I ⊗ E ⟶ L` exhibits `I` as an
internal Hom from `E` to `L` and `P ⊣ P'` is an exact pairing, then `I ⊗ P'` is an internal Hom
from `P ⊗ E` to `L`, with evaluation `twistEvaluation`. -/
def twistEvaluation {E I L : C} (e : I ⊗ E ⟶ L) (P P' : C) [ExactPairing P P'] :
    (I ⊗ P') ⊗ (P ⊗ E) ⟶ L :=
  (α_ (I ⊗ P') P E).inv ≫ (tensorRightHomEquiv (I ⊗ P') P P' I).symm (𝟙 _) ▷ E ≫ e

theorem bijective_twistEvaluation {E I L : C} {e : I ⊗ E ⟶ L}
    (h : ∀ T : C, Function.Bijective fun g : T ⟶ I => g ▷ E ≫ e) (P P' : C) [ExactPairing P P']
    (T : C) :
    Function.Bijective fun g : T ⟶ I ⊗ P' => g ▷ (P ⊗ E) ≫ twistEvaluation e P P' := by
  have hf : (fun g : T ⟶ I ⊗ P' => g ▷ (P ⊗ E) ≫ twistEvaluation e P P') =
      (fun w => (α_ T P E).inv ≫ w) ∘ (fun g' : T ⊗ P ⟶ I => g' ▷ E ≫ e) ∘
        (tensorRightHomEquiv T P P' I).symm := by
    funext g
    have h₁ := tensorRightHomEquiv_symm_naturality (Y := P) (Y' := P') (Z := I) g (𝟙 _)
    rw [Category.comp_id] at h₁
    simp only [Function.comp_apply, twistEvaluation, h₁, comp_whiskerRight, Category.assoc,
      associator_inv_naturality_left_assoc]
  rw [hf]
  refine Function.Bijective.comp ⟨fun a b hab => ?_, fun y => ⟨(α_ T P E).hom ≫ y, by simp⟩⟩
    ((h (T ⊗ P)).comp (Equiv.bijective _))
  simpa using congrArg (fun y => (α_ T P E).hom ≫ y) hab

/-- **The twisted evaluation against a dual transpose** (a zigzag identity): for `u : P' ⊗ Z ⟶ E`
with transpose `x̃ : Z ⟶ P ⊗ E` (`tensorLeftHomEquiv`), `(I ⊗ P') ◁ x̃` followed by the twisted
evaluation is `I ◁ u` followed by the evaluation, up to the associator. -/
theorem whiskerLeft_tensorLeftHomEquiv_twistEvaluation {E I L Z : C} (e : I ⊗ E ⟶ L)
    (P P' : C) [ExactPairing P P'] (u : P' ⊗ Z ⟶ E) :
    (I ⊗ P') ◁ tensorLeftHomEquiv Z P P' E u ≫ twistEvaluation e P P' =
      (α_ I P' Z).hom ≫ I ◁ u ≫ e := by
  have key : (I ⊗ P') ◁ tensorLeftHomEquiv Z P P' E u ≫ (α_ (I ⊗ P') P E).inv ≫
      (tensorRightHomEquiv (I ⊗ P') P P' I).symm (𝟙 _) ▷ E = (α_ I P' Z).hom ≫ I ◁ u := by
    simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      id_whiskerRight, Category.id_comp]
    calc _ = 𝟙 _ ⊗≫ I ◁ P' ◁ η_ P P' ▷ Z ⊗≫
          (I ◁ (P' ⊗ P) ◁ u ≫ I ◁ ε_ P P' ▷ E) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ I ◁ (P' ◁ η_ P P' ⊗≫ ε_ P P' ▷ P') ▷ Z ⊗≫ I ◁ u := by
          rw [← whiskerLeft_comp, whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [twistEvaluation, reassoc_of% key]

end Dual

/-! ### Internal Homs pushed forward along a right adjoint -/

section Transport

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D}
  [F.Braided] {G : D ⥤ C} (adj : F ⊣ G) {a : C ⥤ D} (adj' : G ⊣ a)

/-- The pairing `G I ⊗ G K ⟶ G (I ⊗ K)` of the right adjoint `G` of the monoidal functor `F`: the
projection map followed by `G` of the counit tensored with `K`. -/
def pushPairing (I K : D) : G.obj I ⊗ G.obj K ⟶ G.obj (I ⊗ K) :=
  MonoidalProjectionFormula.projectionFormulaMap adj K (G.obj I) ≫ G.map (adj.counit.app I ▷ K)

theorem whiskerRight_pushPairing {Z : C} {I : D} (g : Z ⟶ G.obj I) (K : D) :
    g ▷ G.obj K ≫ pushPairing adj I K =
      MonoidalProjectionFormula.projectionFormulaMap adj K Z ≫
        G.map ((F.map g ≫ adj.counit.app I) ▷ K) := by
  rw [pushPairing, MonoidalProjectionFormula.projectionFormulaMap_naturality_left_assoc,
    ← G.map_comp, comp_whiskerRight]

@[reassoc]
theorem whiskerLeft_pushPairing (I : D) {L : C} {K : D} (x : L ⟶ G.obj K) :
    G.obj I ◁ x ≫ pushPairing adj I K =
      projectionMapRight adj I L ≫ G.map (I ◁ (F.map x ≫ adj.counit.app K)) := by
  apply MonoidalProjectionFormula.ext_of_counit adj
  simp only [pushPairing, Functor.map_comp, Category.assoc]
  rw [MonoidalProjectionFormula.counit_naturality' adj,
    MonoidalProjectionFormula.map_projectionFormulaMap_comp_counit_assoc]
  erw [adj.counit.naturality (I ◁ (F.map x ≫ adj.counit.app K))]
  have hp : F.map (projectionMapRight adj I L) ≫ adj.counit.app (I ⊗ F.obj L) =
      δ F (G.obj I) L ≫ adj.counit.app I ▷ F.obj L := by
    have h := (adj.homEquiv (G.obj I ⊗ L) (I ⊗ F.obj L)).symm_apply_apply
      (δ F (G.obj I) L ≫ adj.counit.app I ▷ F.obj L)
    rwa [Adjunction.homEquiv_counit] at h
  rw [Functor.id_map, reassoc_of% hp, ← δ_natural_right_assoc]
  congr 1
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange]
  rfl

/-- **An internal Hom into `a 𝟙` is carried by `G` to an internal Hom into `𝟙`.**  If
`e : I ⊗ K ⟶ a 𝟙` exhibits `I` as an internal Hom from `K` to `a 𝟙` and the projection maps
`Z ⊗ G K ⟶ G (F Z ⊗ K)` are invertible, then `G I` is an internal Hom from `G K` to `𝟙`, with
evaluation `G I ⊗ G K ⟶ G (I ⊗ K) ⟶ G a 𝟙 ⟶ 𝟙`. -/
theorem bijective_pushEvaluation {I K : D} {e : I ⊗ K ⟶ a.obj (𝟙_ C)}
    (h : ∀ T : D, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e)
    [∀ Z : C, IsIso (MonoidalProjectionFormula.projectionFormulaMap adj K Z)] (T : C) :
    Function.Bijective fun g : T ⟶ G.obj I =>
      g ▷ G.obj K ≫ pushPairing adj I K ≫ G.map e ≫ adj'.counit.app (𝟙_ C) := by
  have hf : (fun g : T ⟶ G.obj I =>
      g ▷ G.obj K ≫ pushPairing adj I K ≫ G.map e ≫ adj'.counit.app (𝟙_ C)) =
      (fun w => MonoidalProjectionFormula.projectionFormulaMap adj K T ≫ w) ∘
        (adj'.homEquiv (F.obj T ⊗ K) (𝟙_ C)).symm ∘ (fun g₁ : F.obj T ⟶ I => g₁ ▷ K ≫ e) ∘
          (adj.homEquiv T I).symm := by
    funext g
    simp only [Function.comp_apply, Adjunction.homEquiv_counit, ← Category.assoc,
      whiskerRight_pushPairing, Functor.map_comp]
  rw [hf]
  refine Function.Bijective.comp ⟨fun x y hxy => ?_, fun y => ⟨inv
    (MonoidalProjectionFormula.projectionFormulaMap adj K T) ≫ y, by simp⟩⟩
    ((Equiv.bijective _).comp ((h _).comp (Equiv.bijective _)))
  simpa using congrArg (fun w => inv (MonoidalProjectionFormula.projectionFormulaMap adj K T) ≫ w)
    hxy

end Transport

/-! ### The pushforward of a biduality morphism -/

section Main

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D}
  [F.Braided] {G : D ⥤ C} (adj : F ⊣ G) {a : C ⥤ D} (adj' : G ⊣ a)
  [∀ (K : D) (Z : C), IsIso (MonoidalProjectionFormula.projectionFormulaMap adj K Z)]
  [∀ (I : D) (L : C), IsIso (projectionMapRight adj I L)]

include adj adj' in
/-- **The pushforward of a twisted biduality morphism is invertible.**  Let `F ⊣ G ⊣ a` with `F`
braided monoidal and the projection maps invertible, `ω = a 𝟙`, let `e₁ : I₁ ⊗ E ⟶ ω` and
`e₂ : I₂ ⊗ I₁ ⟶ ω` exhibit internal Homs (from `E`, resp. `I₁`, to `ω`), and let `ν : E ⟶ I₂` be
the biduality morphism (`ν ▷ I₁ ≫ e₂ = β ≫ e₁`).  If `P` is dualizable and `G (P ⊗ E)` is
dualizable, then `G (P ◁ ν)` is an isomorphism.

The argument (GL26, proof of Proposition 5.16): by Yoneda, it suffices that composition with
`P ◁ ν` is bijective on morphisms out of `F L`, i.e. (duality of `P`, internal Hom `I₂`) that
`u ↦ I₁ ◁ u ≫ e₁` is bijective on morphisms `P' ⊗ F L ⟶ E`; under the projection formula and
`G ⊣ a` this is `x ↦ N ◁ x ≫ e''` on morphisms `L ⟶ G (P ⊗ E)`, where `N = G (I₁ ⊗ P')` with
`e''` is the internal Hom from `G (P ⊗ E)` to `𝟙` obtained from `I₁` by twisting with `P`
(`bijective_twistEvaluation`) and pushing forward (`bijective_pushEvaluation`); it is bijective
because `G (P ⊗ E)` is dualizable (`bijective_whiskerLeft_comp_of_tensorHomBijective`). -/
theorem isIso_map_whiskerLeft_of_biduality (P P' : D) [ExactPairing P P'] {E I₁ I₂ : D}
    {e₁ : I₁ ⊗ E ⟶ a.obj (𝟙_ C)} (he₁ : ∀ T : D, Function.Bijective fun g : T ⟶ I₁ => g ▷ E ≫ e₁)
    {e₂ : I₂ ⊗ I₁ ⟶ a.obj (𝟙_ C)}
    (he₂ : ∀ T : D, Function.Bijective fun g : T ⟶ I₂ => g ▷ I₁ ≫ e₂)
    (ν : E ⟶ I₂) (hν : ν ▷ I₁ ≫ e₂ = (β_ E I₁).hom ≫ e₁)
    (K' : C) [ExactPairing (G.obj (P ⊗ E)) K'] :
    IsIso (G.map (P ◁ ν)) := by
  have hN := bijective_pushEvaluation adj adj' (bijective_twistEvaluation he₁ P P')
  have hB := bijective_whiskerLeft_comp_of_tensorHomBijective (G.obj (P ⊗ E)) K' hN
  rw [isIso_iff_yoneda_map_bijective]
  intro L
  let s : (P' ⊗ F.obj L ⟶ E) ≃ (L ⟶ G.obj (P ⊗ E)) :=
    (tensorLeftHomEquiv (F.obj L) P P' E).trans (adj.homEquiv L (P ⊗ E))
  let s₂ : (P' ⊗ F.obj L ⟶ I₂) ≃ (L ⟶ G.obj (P ⊗ I₂)) :=
    (tensorLeftHomEquiv (F.obj L) P P' I₂).trans (adj.homEquiv L (P ⊗ I₂))
  have hs : ∀ u, s₂ (u ≫ ν) = s u ≫ G.map (P ◁ ν) := fun u => by
    simp only [s, s₂, Equiv.trans_apply, tensorLeftHomEquiv_naturality,
      Adjunction.homEquiv_naturality_right]
  have h₁ : (fun x : L ⟶ G.obj (P ⊗ E) => x ≫ G.map (P ◁ ν)) =
      s₂ ∘ (fun u => u ≫ ν) ∘ s.symm := by
    funext x
    simp only [Function.comp_apply, hs, Equiv.apply_symm_apply]
  rw [h₁]
  refine s₂.bijective.comp (Function.Bijective.comp ?_ s.symm.bijective)
  -- composition with `ν`, read through the internal Hom `I₂`
  rw [← Function.Bijective.of_comp_iff' (he₂ (P' ⊗ F.obj L))]
  have h₂ : ((fun g : P' ⊗ F.obj L ⟶ I₂ => g ▷ I₁ ≫ e₂) ∘ fun u => u ≫ ν) =
      (fun w => (β_ (P' ⊗ F.obj L) I₁).hom ≫ w) ∘ fun u : P' ⊗ F.obj L ⟶ E => I₁ ◁ u ≫ e₁ := by
    funext u
    simp only [Function.comp_apply, comp_whiskerRight, Category.assoc, hν,
      BraidedCategory.braiding_naturality_left_assoc]
  rw [h₂]
  refine Function.Bijective.comp ⟨fun x y hxy => ?_, fun y =>
    ⟨(β_ (P' ⊗ F.obj L) I₁).inv ≫ y, by simp⟩⟩ ?_
  · simpa using congrArg (fun w => (β_ (P' ⊗ F.obj L) I₁).inv ≫ w) hxy
  -- the pairing `u ↦ I₁ ◁ u ≫ e₁`, read in `C`
  let T : (I₁ ⊗ (P' ⊗ F.obj L) ⟶ a.obj (𝟙_ C)) → (G.obj (I₁ ⊗ P') ⊗ L ⟶ 𝟙_ C) := fun w =>
    projectionMapRight adj (I₁ ⊗ P') L ≫
      (adj'.homEquiv _ _).symm ((α_ I₁ P' (F.obj L)).hom ≫ w)
  have hT : Function.Bijective T := by
    have b₁ : Function.Bijective fun w : G.obj ((I₁ ⊗ P') ⊗ F.obj L) ⟶ 𝟙_ C =>
        projectionMapRight adj (I₁ ⊗ P') L ≫ w :=
      ⟨fun x y hxy => by
        simpa using congrArg (fun w => inv (projectionMapRight adj (I₁ ⊗ P') L) ≫ w) hxy,
        fun y => ⟨inv (projectionMapRight adj (I₁ ⊗ P') L) ≫ y, by simp⟩⟩
    have b₃ : Function.Bijective fun w : I₁ ⊗ (P' ⊗ F.obj L) ⟶ a.obj (𝟙_ C) =>
        (α_ I₁ P' (F.obj L)).hom ≫ w :=
      ⟨fun x y hxy => by simpa using congrArg (fun w => (α_ I₁ P' (F.obj L)).inv ≫ w) hxy,
        fun y => ⟨(α_ I₁ P' (F.obj L)).inv ≫ y, by simp⟩⟩
    exact b₁.comp ((Equiv.bijective _).comp b₃)
  have h₃ : T ∘ (fun u : P' ⊗ F.obj L ⟶ E => I₁ ◁ u ≫ e₁) =
      (fun x : L ⟶ G.obj (P ⊗ E) => G.obj (I₁ ⊗ P') ◁ x ≫ pushPairing adj (I₁ ⊗ P') (P ⊗ E) ≫
        G.map (twistEvaluation e₁ P P') ≫ adj'.counit.app (𝟙_ C)) ∘ s := by
    funext u
    have hx : F.map (s u) ≫ adj.counit.app (P ⊗ E) = tensorLeftHomEquiv (F.obj L) P P' E u := by
      have h := (adj.homEquiv L (P ⊗ E)).symm_apply_apply (tensorLeftHomEquiv (F.obj L) P P' E u)
      rwa [Adjunction.homEquiv_counit] at h
    simp only [Function.comp_apply, T, Adjunction.homEquiv_counit]
    rw [whiskerLeft_pushPairing_assoc, hx, ← G.map_comp_assoc,
      whiskerLeft_tensorLeftHomEquiv_twistEvaluation]
  rw [← Function.Bijective.of_comp_iff' hT, h₃]
  exact (hB L).comp s.bijective

end Main

end RelativeFM.Spaces.QuasiPerfectRest
