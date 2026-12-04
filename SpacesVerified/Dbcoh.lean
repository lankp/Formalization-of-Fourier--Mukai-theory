/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.Coherence
import SpacesVerified.LP26Inputs
import SpacesVerified.Mates
import SpacesVerified.PerfectLocality
import SpacesVerified.Properness
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SurfaceTransfer.DominatingNormalizationReduction
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.RightTExactnessGeneral

/-!
# `D^b_coh` and integral transforms over algebraic spaces, unconditional: GL26 §6, second half

Guisado Villalgordo–Lank (GL26), §6 (`sec:properness`).  The two tagged inputs of
`Spaces/Dbcoh/Inputs.lean` are proved here by the AxiomMath/Stacks declarations they name
(commit `f56a316`); the other inputs of `Spaces/Dbcoh/` are those of
`Spaces/Properness/Inputs.lean`, discharged in `SpacesVerified/Properness.lean`, and
`Mates.TorIndependentOfFlatInput` (Stacks 08IP), discharged in `SpacesVerified/Mates.lean`:

| input | Stacks | proved by |
|---|---|---|
| `ProperNoetherianInput` | 04ZK, 03ZM | `Space.isNoetherian_of_isProper` |
| `TensorIsLEInput` | 06YU | `Stacks.SheafOfModules.DerivedTensorProduct.isLE_tensor_general` |

Then, with every input proved: **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`),
**Lemma 6.12** (`lem:pushforward_coherent_support_is_image`), **Lemma 6.13**
(`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`) and **Proposition 6.8,
(1) ⇒ (2)** (`prop:preservation_of_dbcoh`).  The statements are those of `Spaces/Dbcoh/`.

## Main results

* `properNoetherian`: Stacks 04ZK, 03ZM.
* `tensorIsLE`: Stacks 06YU.
* `isTorIndependentSquare_cube_faces_of_isFlatHom_unconditional`: Lemma 6.10
  (`lem:fm_cube_locally_finite_tor_dimension`).
* `dbCohSupported_push_of_isProper_unconditional`: Lemma 6.12
  (`lem:pushforward_coherent_support_is_image`).
* `isRelPerfOver_and_isZero_fibreTransform_of_notMem_unconditional`: Lemma 6.13
  (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`).
* `baseChangeKernel_trivial_of_not_mem_image_supp`: Lemma 6.13
  (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`).
* `transformOver_preserves_dbCoh_of_isRelativelyPerfect_unconditional`: Proposition 6.8, (1) ⇒ (2)
  (`prop:preservation_of_dbcoh`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `Spaces/Dbcoh/Inputs.lean` -/

/-- **Stacks 04ZK, 03ZM**, proved: an algebraic space proper over a Noetherian one is
Noetherian. -/
theorem properNoetherian : Dbcoh.ProperNoetherianInput B S hS := by
  intro hZ X Y hX hY hYN f hf
  exact isNoetherian_of_isProper hZ hX hY hYN f hf

/-- **Stacks 06YU**, proved: `⊗^L` is right `t`-exact in both variables. -/
theorem tensorIsLE : Dbcoh.TensorIsLEInput B S hS := by
  intro X K L a b hK hL
  exact @Stacks.SheafOfModules.DerivedTensorProduct.isLE_tensor_general _ _ _ _ _ _ _
    (smallEtaleDerivedTensorProduct B S hS X) K L a b hK hL

variable {B S hS}

/-! ### Lemma 6.10 -/

/-- **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`), second claim, unconditional: for
`f₁ : Y₁ ⟶ S'`, `f₂ : Y₂ ⟶ S'` flat and `t : T ⟶ S'`, the six faces of the base-change cube are
Tor-independent squares (`Spaces.Dbcoh.isTorIndependentSquare_cube_faces_of_isFlatHom` with Stacks
08IP proved). -/
@[paper GL26 "lem:fm_cube_locally_finite_tor_dimension" "(second claim)"]
theorem isTorIndependentSquare_cube_faces_of_isFlatHom_unconditional {S' Y₁ Y₂ T : AlgebraicSpaces B
    S hS} {f₁ : Y₁ ⟶ S'}
    {f₂ : Y₂ ⟶ S'} (hf₁ : IsFlatHom f₁) (hf₂ : IsFlatHom f₂) (t : T ⟶ S') :
    IsTorIndependentSquare (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) f₁ f₂ ∧
      IsTorIndependentSquare (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₁ t)
        (pullback.snd f₂ t) ∧
      IsTorIndependentSquare (pullback.fst f₁ t) (pullback.snd f₁ t) f₁ t ∧
      IsTorIndependentSquare (pullback.fst f₂ t) (pullback.snd f₂ t) f₂ t ∧
      IsTorIndependentSquare (cubeMap f₁ f₂ t)
        (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.fst f₁ f₂)
        (pullback.fst f₁ t) ∧
      IsTorIndependentSquare (cubeMap f₁ f₂ t)
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₁ f₂)
        (pullback.fst f₂ t) :=
  isTorIndependentSquare_cube_faces_of_isFlatHom (torIndependentOfFlat B S hS) hf₁ hf₂ t

/-! ### Lemma 6.12 -/

/-- **Lemma 6.12** (`lem:pushforward_coherent_support_is_image`), unconditional: for
`f : Y ⟶ X` proper with `X` Noetherian and `Z ⊆ |Y|` closed,
`Rf_* D^b_{coh,Z}(Y) ⊆ D^b_{coh,f(Z)}(X)` (`Spaces.Dbcoh.dbCohSupported_push_of_isProper` with every
input proved). -/
@[paper GL26 "lem:pushforward_coherent_support_is_image"]
theorem dbCohSupported_push_of_isProper_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X) (hf : IsProperHom f) {Z : Set (Pts Y)}
    (hZc : IsClosed Z) {E : D B S hS Y} (hE : DbCohSupported Y Z E) :
    DbCohSupported X (ptsMap f '' Z) ((push f).obj E) :=
  dbCohSupported_push_of_isProper (tag08IK B S hS) (properness08GK B S hS) (properFiniteTypeSupport
      B S hS)
    (coherentFiniteType B S hS) (properNoetherian B S hS) hZ f hX hf (tag08FA B S hS)
    (tag0AFJ B S hS) hZc hE

/-! ### Lemma 6.13 -/

/-- **Lemma 6.13** (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`),
unconditional: for `K ∈ D(Y₁ ×_{S'} Y₂)`, `p ∉ (f₁ ∘ p₁)(Supp(K))` (`p₁ = pullback.fst f₁ f₂`) and a
representative `x` of `p`, `L(t')^*K` is relatively perfect over both factors of the fibre and its
integral transform vanishes (`Spaces.Dbcoh.isRelPerfOver_and_isZero_fibreTransform_of_notMem` with
Stacks 08GF, 04K5 proved). -/
@[paper GL26 "lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case" "for K in D(𝒪)"]
theorem isRelPerfOver_and_isZero_fibreTransform_of_notMem_unconditional {S' Y₁ Y₂ : AlgebraicSpaces
    B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (K : D B S hS (pullback f₁ f₂)) (p : Pts S')
    (hp : p ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) (x : Representative S')
    (hx : x.Represents p) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ∧
      ∀ E : D B S hS (pullback f₁ x.hom), IsZero ((fibreTransform f₁ f₂ x.hom K).obj E) :=
  isRelPerfOver_and_isZero_fibreTransform_of_notMem f₁ f₂ (pullbackDisjoint B S hS) K p hp x hx

/-- **Lemma 6.13** (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`),
unconditional, as stated: let `f₁ : Y₁ ⟶ S'`, `f₂ : Y₂ ⟶ S'` be morphisms of algebraic spaces and
`K ∈ D_qc(Y₁ ×_{S'} Y₂)`.  For `p ∉ (f₁ ∘ p₁)(Supp(K))` and a representative `t` of `p`,
`L(t')^*K` is relatively perfect over `Y₁ ×_{S'} Spec k` and over `Y₂ ×_{S'} Spec k`;
moreover `L(t')^*K ≅ 0`, and `Φ_{L(t')^*K}(E) ≅ 0` for every `E ∈ D_qc(Y₁ ×_{S'} Spec k)`.  A
corollary of `isRelPerfOver_and_isZero_fibreTransform_of_notMem_unconditional`, which holds for
every `K` and `E` in `D(𝒪)`. -/
@[paper GL26 "lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case"]
theorem baseChangeKernel_trivial_of_not_mem_image_supp {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (K : D B S hS (pullback f₁ f₂)) (_hK : Spaces.Dqc _ K)
    (p : Pts S') (hp : p ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) (x : Representative S')
    (hx : x.Represents p) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ∧
      IsZero (baseChangeKernel f₁ f₂ x.hom K) ∧
      ∀ E : D B S hS (pullback f₁ x.hom), Spaces.Dqc _ E →
        IsZero ((fibreTransform f₁ f₂ x.hom K).obj E) := by
  obtain ⟨h₁, h₂, h₃⟩ := isRelPerfOver_and_isZero_fibreTransform_of_notMem_unconditional f₁ f₂ K p
      hp x hx
  exact ⟨h₁, h₂, isZero_baseChangeKernel f₁ f₂ (pullbackDisjoint B S hS) K x (hx ▸ hp),
    fun E _ => h₃ E⟩

/-! ### Proposition 6.8, (1) ⇒ (2) -/

/-- **Proposition 6.8, (1) ⇒ (2)** (`prop:preservation_of_dbcoh`), unconditional: for `S'`
Noetherian, `f_i : Y_i ⟶ S'` proper and `E ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and
`p₁`-perfect, `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`
(`Spaces.Dbcoh.transformOver_preserves_dbCoh_of_isRelativelyPerfect` with every
input proved). -/
theorem transformOver_preserves_dbCoh_of_isRelativelyPerfect_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hEq : Spaces.Dqc _ E) (hEpc : IsPseudoCoherent _ E)
    (hrel : Spaces.IsRelativelyPerfect (pullback.fst f₁ f₂) E) (A : D B S hS Y₁)
    (hA : DbCoh Y₁ A) : DbCoh Y₂ ((transformOver f₁ f₂ E).obj A) :=
  transformOver_preserves_dbCoh_of_isRelativelyPerfect (tag08F4 B S hS) (tag08F5 B S hS)
      (pseudoCoherentPullback B S hS)
    (tag08IK B S hS) (perfectQcoh B S hS) (tag08HP B S hS) (tag073B B S hS)
    (openSubspaceQuasiCompact B S hS) (coherentOfIso B S hS) (tensorIsLE B S hS)
    (perfectTensorPseudoCoherent B S hS) (properNoetherian B S hS) (properness08GK B S hS)
    (properFiniteTypeSupport B S hS) (coherentFiniteType B S hS) hZ f₁ f₂ hS' hf₁ hf₂ hEq
    hEpc hrel A hA

end RelativeFM.SpacesVerified
