/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Reflexive.Inputs
import Spaces.InternalHom.Pullback
import Spaces.Mates.MonoidalPull

/-!
# The canonical morphism of GL26 Definition 8.1 commutes with derived pullback

For a morphism `f : Y ⟶ X` of algebraic spaces and `E, A ∈ D(X)`, write `D = R𝓗om(E, A)`,
`δ_E : E ⟶ R𝓗om(D, A)` for the canonical morphism (`reflexMap`) and
`ρ_f : Lf^*R𝓗om(K, L) ⟶ R𝓗om(Lf^*K, Lf^*L)` for the map of Stacks 08I3
(`Spaces.sheafHomPullbackMap`).  The square

```
Lf^*E ──Lf^*δ_E──> Lf^*R𝓗om(D, A) ──ρ_f──> R𝓗om(Lf^*D, Lf^*A)
  ‖                                                ^
  ‖                                                │ R𝓗om(ρ_f(E, A), Lf^*A)
Lf^*E ─────────δ_{Lf^*E}────────> R𝓗om(R𝓗om(Lf^*E, Lf^*A), Lf^*A)
```

commutes (`pull_map_reflexMap_comp`).  This is the compatibility GL26 uses, without comment, in
the proof of Lemma 8.3 (`lem:derived_reflexive_by_covers`) when it identifies the pullback of the
cone of the canonical morphism with the cone of the canonical morphism of the pullbacks.

## Proof

On transposes under `- ⊗^L Lf^*D ⊣ R𝓗om(Lf^*D, -)` (Stacks 08J8): the transpose of `ρ_f` is the
comparison `μ` of Stacks 07A4 followed by the pullback of the evaluation (AxiomMath's
`smallEtaleTensorHomEquiv_smallEtaleDerivedPullbackSheafHomMap`); the dinaturality of 08J8 in the
internal-Hom variable, the naturality of `μ` (`Mates.pullTensorIso_naturality_left`) and of the
symmetry reduce the claim to the compatibility of `μ` with the symmetries, the tagged input
`Mates.PullTensorBraidingInput` (AxiomMath's `smallEtaleDerivedPullbackTensorIso_braiding`).

## Consequence

For `f` étale, `ρ_f` is invertible (`EtalePullbackSheafHomInput`, Stacks 08JB via 04LX), so
`Lf^*δ_E` is invertible iff `δ_{Lf^*E}` is (`isIso_pull_map_reflexMap_iff`).

## Assumptions

`Mates.PullTensorBraidingInput` (`Spaces/Mates/Inputs.lean`); for the consequence,
`EtalePullbackSheafHomInput` (`Spaces/Reflexive/Inputs.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- The comparison `μ : Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` of Stacks 07A4 at `(K, L)`. -/
abbrev pullTensor (f : Y ⟶ X) (K L : D B S hS X) :
    (pull f).obj (tensorObj K L) ≅ tensorObj ((pull f).obj K) ((pull f).obj L) :=
  (smallEtaleDerivedPullbackTensorIso f).app (K, L)

/-- The transpose of a map into `R𝓗om(P, C)` under Stacks 08J8. -/
abbrev transpose {Z : AlgebraicSpaces B S hS} {A P C : D B S hS Z}
    (φ : A ⟶ sheafHomObj P C) : tensorObj A P ⟶ C :=
  ((tensorSheafHomAdj P).homEquiv A C).symm φ

/-- `smallEtaleTensorHomEquiv` (AxiomMath's bijection of Stacks 08J8) is `transpose`. -/
theorem smallEtaleTensorHomEquiv_eq {Z : AlgebraicSpaces B S hS} {A P C : D B S hS Z}
    (φ : A ⟶ sheafHomObj P C) : smallEtaleTensorHomEquiv B S hS Z A P C φ = transpose φ :=
  rfl

/-- The evaluation is the transpose of the identity. -/
theorem transpose_id (K L : D B S hS X) : transpose (𝟙 (sheafHomObj K L)) = evalMap K L := by
  rw [transpose, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

-- The unifier needs a deeper recursion to match the instance arguments of AxiomMath's statement
-- (elaborated in its own instance environment) with those of `Spaces`.
set_option maxRecDepth 10000 in
/-- The transpose of `ρ_f(K, L)` is `μ⁻¹` followed by the pullback of the evaluation (AxiomMath's
`smallEtaleTensorHomEquiv_smallEtaleDerivedPullbackSheafHomMap`). -/
theorem transpose_sheafHomPullbackMap (f : Y ⟶ X) (K L : D B S hS X) :
    transpose (sheafHomPullbackMap f K L) =
      (pullTensor f (sheafHomObj K L) K).inv ≫ (pull f).map (evalMap K L) := by
  rw [← transpose_id, ← smallEtaleTensorHomEquiv_eq, ← smallEtaleTensorHomEquiv_eq, Iso.app_inv]
  exact smallEtaleTensorHomEquiv_smallEtaleDerivedPullbackSheafHomMap f K L

/-- The transpose of a composite `φ ≫ ρ_f(K, L)`: `Lf^*`-image of the transpose, conjugated by
`μ`. -/
theorem transpose_pull_map_comp (f : Y ⟶ X) {M K L : D B S hS X}
    (φ : M ⟶ sheafHomObj K L) :
    transpose ((pull f).map φ ≫ sheafHomPullbackMap f K L) =
      (pullTensor f M K).inv ≫ (pull f).map (transpose φ) := by
  rw [transpose, Adjunction.homEquiv_naturality_left_symm]
  change ((tensor Y).map ((pull f).map φ)).app ((pull f).obj K) ≫
    transpose (sheafHomPullbackMap f K L) = _
  rw [transpose_sheafHomPullbackMap]
  have h1 := Mates.pullTensorIso_naturality_left f φ K
  have h2 : ((tensor Y).map ((pull f).map φ)).app ((pull f).obj K) ≫
      (pullTensor f (sheafHomObj K L) K).inv =
      (pullTensor f M K).inv ≫ (pull f).map (((tensor X).map φ).app K) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h1
  rw [← Category.assoc, h2, Category.assoc, ← Functor.map_comp]
  congr 2

/-- AxiomMath's commutativity constraint (`Mates.derivedTensorBraiding`, the body of
`DerivedTensorProduct.braiding`) is the symmetry `braid`. -/
theorem derivedTensorBraiding_hom (K L : D B S hS X) :
    (Mates.derivedTensorBraiding B S hS X K L).hom = (braid K L).hom :=
  rfl

variable (hbr : Mates.PullTensorBraidingInput B S hS)

include hbr in
/-- **The canonical morphism commutes with derived pullback** (module docstring): for
`f : Y ⟶ X` and `E, A ∈ D(X)`,
`Lf^*δ_E ≫ ρ_f(R𝓗om(E, A), A) = δ_{Lf^*E} ≫ R𝓗om(ρ_f(E, A), Lf^*A)`. -/
theorem pull_map_reflexMap_comp (f : Y ⟶ X) (E A : D B S hS X) :
    (pull f).map (reflexMap E A) ≫ sheafHomPullbackMap f (sheafHomObj E A) A =
      reflexMap ((pull f).obj E) ((pull f).obj A) ≫
        ((sheafHom Y).map (sheafHomPullbackMap f E A).op).app ((pull f).obj A) := by
  apply ((tensorSheafHomAdj ((pull f).obj (sheafHomObj E A))).homEquiv _ _).symm.injective
  change transpose _ = transpose _
  -- left-hand side
  rw [transpose_pull_map_comp, transpose, homEquiv_symm_reflexMap]
  -- right-hand side: dinaturality of 08J8 in the internal-Hom variable
  rw [transpose, homEquiv_symm_comp_sheafHom_map, homEquiv_symm_reflexMap]
  rw [map_comp_braid_hom_assoc]
  change _ = _ ≫ transpose (sheafHomPullbackMap f E A)
  rw [transpose_sheafHomPullbackMap, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  -- the symmetries and `μ`
  have h := hbr f E (sheafHomObj E A)
  rw [derivedTensorBraiding_hom, derivedTensorBraiding_hom] at h
  rw [Iso.inv_comp_eq, ← Category.assoc]
  erw [← h]
  rw [Category.assoc, Iso.app_inv, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

variable (het : EtalePullbackSheafHomInput B S hS)

include hbr het in
/-- For `f` étale, `Lf^*δ_E` is an isomorphism iff `δ_{Lf^*E}` is (Stacks 08JB via 04LX:
`ρ_f` is invertible). -/
theorem isIso_pull_map_reflexMap_iff (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (E A : D B S hS X) :
    IsIso ((pull f).map (reflexMap E A)) ↔ IsIso (reflexMap ((pull f).obj E) ((pull f).obj A)) := by
  have h₁ : IsIso (sheafHomPullbackMap f (sheafHomObj E A) A) := het f hf _ _
  have h₂ : IsIso (((sheafHom Y).map (sheafHomPullbackMap f E A).op).app ((pull f).obj A)) := by
    have : IsIso (sheafHomPullbackMap f E A) := het f hf _ _
    infer_instance
  have key := pull_map_reflexMap_comp hbr f E A
  constructor
  · intro h
    have : IsIso (reflexMap ((pull f).obj E) ((pull f).obj A) ≫
        ((sheafHom Y).map (sheafHomPullbackMap f E A).op).app ((pull f).obj A)) := by
      rw [← key]; infer_instance
    exact IsIso.of_isIso_comp_right _ (((sheafHom Y).map (sheafHomPullbackMap f E A).op).app _)
  · intro h
    have : IsIso ((pull f).map (reflexMap E A) ≫ sheafHomPullbackMap f (sheafHomObj E A) A) := by
      rw [key]; infer_instance
    exact IsIso.of_isIso_comp_right _ (sheafHomPullbackMap f (sheafHomObj E A) A)

end RelativeFM.Spaces.Reflexive
