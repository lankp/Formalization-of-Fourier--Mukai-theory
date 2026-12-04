/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.RelativeDual
import Spaces.QuasiPerfectRest.Theorem518

/-!
# Adjoints of integral transforms on `D_qc`: GL26 Proposition 9.3, Lemma 9.5, Proposition 9.6

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`): **Proposition 9.3** (`prop:right_adjoint_pullback`),
**Lemma 9.5** (`lem:left_adjoint`) and **Proposition 9.6** (`prop:left_adjoint_pullback`), in
factorized form: the adjunctions are constructed from the conclusions of the results their
proofs quote, which are explicit premises.

## Setting

For morphisms `p₁ : Z ⟶ Y₁`, `p₂ : Z ⟶ Y₂` of algebraic spaces and `K ∈ D_qc(Z)`,

`transform p₁ p₂ K : D_qc(Y₁) ⥤ D_qc(Y₂)`, `E ↦ R(p₂)_*(L(p₁)^*E ⊗^L K)`,

is the integral transform `Φ_K` of GL26 Setup 2.20 (`setup:fm_cube_pullback`: `Z = Y₁ ×_S Y₂`,
`p₁ = f'₂`, `p₂ = f'₁`; after base change `Z = Y₁ ×_S Y₂ ×_S T`, `p₁ = g'₂`, `p₂ = g'₁`, kernel
`L(t')^*K`).

## What is proved

* `transformAdj`: `Φ_K ⊣ R(p₁)_* 𝐑𝓗om(K, p₂^×(-))`, the composite of `L(p₁)^* ⊣ R(p₁)_*`,
  `- ⊗^L K ⊣ 𝐑𝓗om(K, -)` and `R(p₂)_* ⊣ p₂^×` (the first string of isomorphisms in GL26's proof
  of Proposition 9.3).  No premise.
* `transformAdjOfIso`: if the canonical morphism of Proposition 5.12 for `(p₂, K)` at `G = 𝒪`
  is invertible at every `A` (so that `𝐑𝓗om(K, p₂^×𝒪) ⊗^L L(p₂)^*A ≅ 𝐑𝓗om(K, p₂^×A)`,
  `QuasiPerfectRest.qcHomUpperTimesIso`), then, for every `K' ≅ 𝐑𝓗om(K, p₂^×𝒪)`,
  `Φ_K ⊣ (A ↦ R(p₁)_*(K' ⊗^L L(p₂)^*A))`.
* **`baseChangeTransformAdjOfIsIso`: Proposition 9.3**, from Lemma 9.2 for `K` (`h92`: the morphism
  `θ_K` of
  `RelativeDual.lean` is invertible) and Proposition 5.12 for `(g'₁, L(t')^*K)` at `G = 𝒪`
  (`h512`): `Φ_{L(t')^*K} ⊣ (A ↦ R(g'₂)_*(L(t')^*K' ⊗^L L(g'₁)^*A))` with
  `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})`, the right adjoint being `Φ_{L(t')^*K'}` as displayed in GL26's
  proof.
* `transformLeftAdjOfIso`, **`transformLeftAdjOfPushTensorAdj`: Lemma 9.5**, from the adjunction of
  Theorem 5.18
  (`thm:adjoint_dqc_for_f-quasi-perfect`) for `(p₁, K)` (`adj518`):
  `(E ↦ R(p₁)_*(L(p₂)^*E ⊗^L K')) ⊣ (G ↦ R(p₂)_*(K ⊗^L L(p₁)^*G))` with
  `K' = 𝐑𝓗om(K, p₁^×𝒪)`: the left adjoint of `Φ_K` is `Φ_{K'}`.
* **`transformLeftAdj`: Lemma 9.5 from tagged inputs**, for `K` pseudo-coherent and
  `p₁`-quasi-perfect: `transformLeftAdjOfPushTensorAdj` with
  `QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor`.
* **`baseChangeTransformLeftAdjOfPushTensorAdj`: Proposition 9.6**, from Lemma 9.2 for `K` (`h92`)
  and the adjunction of
  Theorem 5.18 for `(g'₂, L(t')^*K)` (`adj518`): `Φ_{L(t')^*K'} ⊣ Φ_{L(t')^*K}` with
  `K' = 𝐑𝓗om(K, (f'₂)^×𝒪_{Y₁})`.
* **`baseChangeTransformLeftAdjOfIsIso`: Proposition 9.6 from Lemma 9.2 alone** (`h92`), for
  `L(t')^*K` pseudo-coherent and `g'₂`-quasi-perfect: `baseChangeTransformLeftAdjOfPushTensorAdj`
  with `QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor`.

## Premises, and what remains

The premises are conclusions of GL26 results:

* `h92`: Lemma 9.2 (`lem:base_change_relative_dualizing_complex`) for `K`; proved as
  `isIso_relativeDualBaseChange_of_pullbackCompactGenerator` (`Lemma92.lean`), from Lemma A.7 and
  Lemma 5.7.
* `h512`: Proposition 5.12 at `G = 𝒪` for all `B`; proved for `B` perfect
  (`QuasiPerfectRest.isIso_tensorComparisonQc_of_perf`); the general case is its part (II), which
  needs `L(t')^*K` to be `g'₁`-quasi-perfect (GL26:
  `thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine` and `thm:stacky_all_coincide`,
  for `K` pseudo-coherent and relatively perfect over `Y₂`).
* `adj518`: Theorem 5.18, an adjunction, hence data.  **Proved**:
  `QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor`
  (`Spaces/QuasiPerfectRest/Theorem518.lean`), for a pseudo-coherent quasi-perfect kernel;
  `transformLeftAdj` and `baseChangeTransformLeftAdjOfIsIso` use it.

The geometric hypotheses of GL26 (Noetherian spaces, `f₁`, `f₂` proper and flat, `t`
quasi-affine, `K` pseudo-coherent and relatively perfect) enter only through these premises.
The "in particular" clauses (`K'` is bounded and pseudo-coherent, resp. in `D^b_coh`) need
Lemma 5.15 and are not rendered.

## Rendering

* `f^×` is written for `f^!` (`f` proper, Lemma 2.22).
* The order of the factors of `⊗^L` is the one of GL26's displayed formulas in each proof:
  `Φ_K(E) = R(p₂)_*(L(p₁)^*E ⊗ K)` on the left adjoint side of 9.3 and
  `R(p₂)_*(K ⊗ L(p₁)^*G)` in 9.5; passing between the two orders is the symmetry of `⊗^L`
  (`Mates.symmetricDqc`), not inserted here.

## Inputs

`Mates.PullTensorAssocInput`, `Mates.PullTensorBraidingInput`, `Spaces.Tag08F4Input`,
`Spaces.Tag08F5Input`, `Spaces.Tag08FAInput`, `BaseChange.Tag08INInput`, `Duality.Tag0E55Input`;
for `transformLeftAdj` and `baseChangeTransformLeftAdjOfIsIso`, those of
`QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor`.

## Non-vacuity

`transformAdj` has no premise beyond data that exist for quasi-compact quasi-separated spaces
(`Spaces/BaseChangeAdjoints/NonVacuity.lean`).  The premises `h92`, `h512` are statements of GL26;
`h92` is `isIso_relativeDualBaseChange_of_pullbackCompactGenerator`, and the proved instances of
`h512` are listed above.  The hypotheses of `transformLeftAdj` are those of Theorem 5.18
(`QuasiPerfectRest.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`: `p₁ = 𝟙`, `K = 0`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Duality
  RelativeFM.Spaces.QuasiPerfect RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable (hassoc : PullTensorAssocInput B S hS) (hbraid : PullTensorBraidingInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h08IN : Tag08INInput B S hS) (h0E55 : Tag0E55Input B S hS)

variable {Z Y₁ Y₂ : AlgebraicSpaces B S hS} (p₁ : Z ⟶ Y₁) (p₂ : Z ⟶ Y₂)

/-- **The integral transform** `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)`, `E ↦ R(p₂)_*(L(p₁)^*E ⊗^L K)`, of a
kernel `K ∈ D_qc(Z)` on a span `p₁ : Z ⟶ Y₁`, `p₂ : Z ⟶ Y₂` (GL26 Setup 2.20,
`setup:fm_cube_pullback`). -/
def transform (hp₂qc : IsQuasiCompact B S hS p₂.hom) (hp₂qs : IsQuasiSeparated B S hS p₂.hom)
    (K : (Dqc Z).FullSubcategory) : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory :=
  pullQc h08F4 p₁ ⋙ tensorQcRight h08F5 K ⋙ pushQc h08FA p₂ hp₂qc hp₂qs

/-- **`Φ_K ⊣ R(p₁)_* 𝐑𝓗om(K, p₂^×(-))`** on `D_qc` (GL26, proof of Proposition 9.3,
`prop:right_adjoint_pullback`): the composite of `L(p₁)^* ⊣ R(p₁)_*`, `- ⊗^L K ⊣ 𝐑𝓗om(K, -)`
and `R(p₂)_* ⊣ p₂^×`. -/
def transformAdj (hp₁qc : IsQuasiCompact B S hS p₁.hom) (hp₁qs : IsQuasiSeparated B S hS p₁.hom)
    (hp₂ : IsQcqsHom hZ p₂) {Q : D B S hS Z ⥤ (Dqc Z).FullSubcategory} (adjZ : (Dqc Z).ι ⊣ Q)
    (K : (Dqc Z).FullSubcategory) :
    transform h08F4 h08F5 h08FA p₁ p₂ hp₂.qc hp₂.qs K ⊣
      upperTimes h08FA h0E55 p₂ hp₂ ⋙ qcHom adjZ K ⋙ pushQc h08FA p₁ hp₁qc hp₁qs :=
  (pullQcPushQcAdj h08F4 h08FA p₁ hp₁qc hp₁qs).comp
    ((tensorQcRightQcHomAdj h08F5 adjZ K).comp (upperTimesAdj h08FA h0E55 p₂ hp₂))

variable {hp₂ : IsQcqsHom hZ p₂} {Q : D B S hS Z ⥤ (Dqc Z).FullSubcategory}
  (adjZ : (Dqc Z).ι ⊣ Q) (K : (Dqc Z).FullSubcategory)

/-- **The right adjoint of `Φ_K` as an integral transform**: if Proposition 5.12 holds for
`(p₂, K)` at `G = 𝒪` (`h512`) and `K' ≅ 𝐑𝓗om(K, p₂^×𝒪)`, then
`Φ_K ⊣ (A ↦ R(p₁)_*(K' ⊗^L L(p₂)^*A))` on `D_qc`. -/
def transformAdjOfIso (hp₁qc : IsQuasiCompact B S hS p₁.hom)
    (hp₁qs : IsQuasiSeparated B S hS p₁.hom)
    (h512 : ∀ A : (Dqc Y₂).FullSubcategory, IsIso (tensorComparisonQc hassoc hbraid h08F4 h08F5
      h08FA h08IN p₂ h0E55 hp₂ adjZ K (structureQcObj Y₂) A))
    (K' : (Dqc Z).FullSubcategory)
    (e : K' ≅ (qcHom adjZ K).obj ((upperTimes h08FA h0E55 p₂ hp₂).obj (structureQcObj Y₂))) :
    transform h08F4 h08F5 h08FA p₁ p₂ hp₂.qc hp₂.qs K ⊣
      pullQc h08F4 p₂ ⋙ tensorQc h08F5 K' ⋙ pushQc h08FA p₁ hp₁qc hp₁qs :=
  (transformAdj h08F4 h08F5 h08FA h0E55 p₁ p₂ hp₁qc hp₁qs hp₂ adjZ K).ofNatIsoRight
    (isoWhiskerRight ((qcHomUpperTimesIso hassoc hbraid h08F4 h08F5 h08FA h08IN h0E55 p₂ adjZ K
        h512).symm ≪≫ isoWhiskerLeft (pullQc h08F4 p₂)
          (tensorQcMapIso h08F5 e.symm)) (pushQc h08FA p₁ hp₁qc hp₁qs))

/-- **The left adjoint of an integral transform** (GL26, proof of Lemma 9.5): from an
adjunction `R(p₁)_*(- ⊗^L K₀) ⊣ K ⊗^L L(p₁)^*(-)` (Theorem 5.18 for `(p₁, K)`, with
`K₀ = 𝐑𝓗om(K, p₁^×𝒪)`) and `K' ≅ K₀`, the adjunction
`(E ↦ R(p₁)_*(L(p₂)^*E ⊗^L K')) ⊣ (G ↦ R(p₂)_*(K ⊗^L L(p₁)^*G))`: the composite with
`L(p₂)^* ⊣ R(p₂)_*`. -/
def transformLeftAdjOfIso (hp₁qc : IsQuasiCompact B S hS p₁.hom)
    (hp₁qs : IsQuasiSeparated B S hS p₁.hom) (hp₂qc : IsQuasiCompact B S hS p₂.hom)
    (hp₂qs : IsQuasiSeparated B S hS p₂.hom) (K K₀ K' : (Dqc Z).FullSubcategory)
    (adj518 : tensorQcRight h08F5 K₀ ⋙ pushQc h08FA p₁ hp₁qc hp₁qs ⊣
      pullQc h08F4 p₁ ⋙ tensorQc h08F5 K)
    (e : K' ≅ K₀) :
    transform h08F4 h08F5 h08FA p₂ p₁ hp₁qc hp₁qs K' ⊣
      pullQc h08F4 p₁ ⋙ tensorQc h08F5 K ⋙ pushQc h08FA p₂ hp₂qc hp₂qs :=
  ((pullQcPushQcAdj h08F4 h08FA p₂ hp₂qc hp₂qs).comp adj518).ofNatIsoLeft
    (isoWhiskerLeft (pullQc h08F4 p₂)
      (isoWhiskerRight (tensorQcRightMapIso h08F5 e.symm) (pushQc h08FA p₁ hp₁qc hp₁qs)))

/-- **Lemma 9.5** (`lem:left_adjoint`), from Theorem 5.18: for a span `p₁ : Z ⟶ Y₁`,
`p₂ : Z ⟶ Y₂` (`Z = Y₁ ×_S Y₂`, `p₁ = f'₂`, `p₂ = f'₁`), `K ∈ D_qc(Z)` and
`K' := 𝐑𝓗om(K, p₁^×𝒪_{Y₁})`, if `adj518` is the adjunction
`R(p₁)_*(- ⊗^L K') ⊣ K ⊗^L L(p₁)^*(-)` of Theorem 5.18 (`thm:adjoint_dqc_for_f-quasi-perfect`)
for `(p₁, K)`, then `Φ_{K'} ⊣ Φ_K` on `D_qc`:
`(E ↦ R(p₁)_*(L(p₂)^*E ⊗^L K')) ⊣ (G ↦ R(p₂)_*(K ⊗^L L(p₁)^*G))`.  GL26 assumes `K`
pseudo-coherent and relatively perfect over `Y₁`, which gives `adj518`. -/
def transformLeftAdjOfPushTensorAdj (hp₁ : IsQcqsHom hZ p₁) (hp₂qc : IsQuasiCompact B S hS p₂.hom)
    (hp₂qs : IsQuasiSeparated B S hS p₂.hom)
    (adj518 : tensorQcRight h08F5 ((qcHom adjZ K).obj
          ((upperTimes h08FA h0E55 p₁ hp₁).obj (structureQcObj Y₁))) ⋙
        pushQc h08FA p₁ hp₁.qc hp₁.qs ⊣ pullQc h08F4 p₁ ⋙ tensorQc h08F5 K) :
    transform h08F4 h08F5 h08FA p₂ p₁ hp₁.qc hp₁.qs
        ((qcHom adjZ K).obj ((upperTimes h08FA h0E55 p₁ hp₁).obj (structureQcObj Y₁))) ⊣
      pullQc h08F4 p₁ ⋙ tensorQc h08F5 K ⋙ pushQc h08FA p₂ hp₂qc hp₂qs :=
  transformLeftAdjOfIso h08F4 h08F5 h08FA p₁ p₂ hp₁.qc hp₁.qs hp₂qc hp₂qs K _ _ adj518
    (Iso.refl _)

/-! ### Lemma 9.5 with Theorem 5.18 -/

variable (h0CR4 : Tag0CR4Input B S hS) (h0A8A : Tag0A8AInput B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (htr : QcohTruncLEInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h09JB : Tag09JBInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (hT : TensorHomDiagonalPerfectInput B S hS)
  (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h0GFD : Supported.Tag0GFDInput B S hS)

/-- **Lemma 9.5** (`lem:left_adjoint`), from tagged AxiomMath inputs: for a span `p₁ : Z ⟶ Y₁`,
`p₂ : Z ⟶ Y₂` of algebraic spaces with `p₁` as in Stacks 0E55 and `Y₁` quasi-compact
(`Z = Y₁ ×_S Y₂`, `p₁ = f'₂`, `p₂ = f'₁`), and `K ∈ D_qc(Z)` pseudo-coherent and
`p₁`-quasi-perfect, `Φ_{K'} ⊣ Φ_K` on `D_qc`, with `K' := 𝐑𝓗om(K, p₁^×𝒪_{Y₁})`:

`(E ↦ R(p₁)_*(L(p₂)^*E ⊗^L K')) ⊣ (G ↦ R(p₂)_*(K ⊗^L L(p₁)^*G))`.

`transformLeftAdjOfPushTensorAdj` with the adjunction of Theorem 5.18
(`QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor`).  GL26 writes `p₁^!` for `p₁^×` (Lemma
2.22, `p₁` proper).

General form: GL26 assumes Setup 2.20 and `K` relatively perfect over `Y₁`, and deduces
that `K` is `p₁`-quasi-perfect (Corollary 1.4, `cor:preservation`; Lemma 5.7,
`lem:f_perf_implies_perf_preserved`, `p₁` being proper between Noetherian spaces); the hypothesis
here is that conclusion, with `p₁` as in Stacks 0E55 and `Y₁` quasi-compact.  The statement as
printed is `SpacesVerified.BaseChangeAdjoints.exists_adjunction_leftAdjointKernel`. -/
@[paper GL26 "lem:left_adjoint" "K quasi-perfect over p₁ in place of relatively perfect"]
def transformLeftAdj (hp₁ : IsQcqsHom hZ p₁) (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hp₂qc : IsQuasiCompact B S hS p₂.hom) (hp₂qs : IsQuasiSeparated B S hS p₂.hom)
    (hK : IsQuasiPerfect p₁ K.obj) (hKpc : IsPseudoCoherent Z K.obj) :
    transform h08F4 h08F5 h08FA p₂ p₁ hp₁.qc hp₁.qs
        ((qcHom adjZ K).obj ((upperTimes h08FA h0E55 p₁ hp₁).obj (structureQcObj Y₁))) ⊣
      pullQc h08F4 p₁ ⋙ tensorQc h08F5 K ⋙ pushQc h08FA p₂ hp₂qc hp₂qs :=
  transformLeftAdjOfPushTensorAdj h08F4 h08F5 h08FA h0E55 p₁ p₂ adjZ K hp₁ hp₂qc hp₂qs
    (pushTensorQcHomDualizingAdjPullTensor hassoc hbraid h08F4 h08F5 h08FA h0E55 h08IN h0CR4 h0A8A
        h08FAb htr hPq h09JB
      hGEt hpt hT h06 h08F3 h09M8 hsuppT h0AEC h0AED h0GFD p₁ hp₁ hY₁qc adjZ K hK hKpc)

/-! ### Proposition 9.3, Lemma 9.5, Proposition 9.6 -/

section Cube

variable {Y X X' Y' W : Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (sq : IsPullback g'.hom f'.hom f.hom g.hom)
  (hθ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
  {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
  {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')
  (q : Y' ⟶ W) (K : (Dqc Y.obj).FullSubcategory)

/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), from Lemma 9.2 and Proposition 5.12.
For a fibered square `g' = t' : Y' ⟶ Y`, `f' = g'₁ : Y' ⟶ X'`, `f = f'₁ : Y ⟶ X`,
`g = t₂ : X' ⟶ X` of quasi-compact quasi-separated spaces (`Y = Y₁ ×_S Y₂`, `X = Y₂`,
`Y' = Y₁ ×_S Y₂ ×_S T`, `X' = Y₂ ×_S T`), `q = g'₂ : Y' ⟶ W` (`W = Y₁ ×_S T`) and `K ∈ D_qc(Y)`,
put `K' := 𝐑𝓗om(K, f^×𝒪_X)`.  If `θ_K` is invertible (Lemma 9.2, `h92`) and the morphism of
Proposition 5.12 for `(f', L(g')^*K)` at `G = 𝒪` is invertible at every `A` (`h512`), then

`Φ_{L(t')^*K} ⊣ (A ↦ R(g'₂)_*(L(t')^*K' ⊗^L L(g'₁)^*A)) = Φ_{L(t')^*K'}`

on `D_qc`.  GL26 assumes Noetherian spaces, `f₁`, `f₂` proper flat, `t` quasi-affine and `K`
pseudo-coherent and relatively perfect over `Y₂`; these give `h92` and `h512` (module
docstring). -/
def baseChangeTransformAdjOfIsIso
    (h92 : IsIso (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' K))
    (h512 : ∀ A : (Dqc X'.obj).FullSubcategory, IsIso (tensorComparisonQc hassoc hbraid h08F4
      h08F5 h08FA h08IN f'.hom h0E55 (isQcqsHom f') adjY' ((pullQc h08F4 g'.hom).obj K)
      (structureQcObj X'.obj) A)) :
    transform h08F4 h08F5 h08FA q.hom f'.hom (isQcqsHom f').qc (isQcqsHom f').qs
        ((pullQc h08F4 g'.hom).obj K) ⊣
      pullQc h08F4 f'.hom ⋙ tensorQc h08F5 ((pullQc h08F4 g'.hom).obj
        ((qcHom adjY K).obj ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj)))) ⋙
        pushQc h08FA q.hom (isQcqsHom q).qc (isQcqsHom q).qs :=
  transformAdjOfIso hassoc hbraid h08F4 h08F5 h08FA h08IN h0E55 q.hom f'.hom
    (hp₂ := isQcqsHom f') adjY' ((pullQc h08F4 g'.hom).obj K) (isQcqsHom q).qc (isQcqsHom q).qs
    h512 _ (@asIso _ _ _ _ _ h92)

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`), from Lemma 9.2 and Theorem 5.18.  For a
fibered square `g' = t' : Y' ⟶ Y`, `f' = g'₂ : Y' ⟶ X'`, `f = f'₂ : Y ⟶ X`, `g = t₁ : X' ⟶ X`
(`Y = Y₁ ×_S Y₂`, `X = Y₁`, `X' = Y₁ ×_S T`), `q = g'₁ : Y' ⟶ W` (`W = Y₂ ×_S T`) and
`K ∈ D_qc(Y)`, put `K' := 𝐑𝓗om(K, f^×𝒪_X)`.  If `θ_K` is invertible (Lemma 9.2, `h92`) and
`adj518` is the adjunction of Theorem 5.18 for `(f', L(t')^*K)`, then
`Φ_{L(t')^*K'} ⊣ Φ_{L(t')^*K}` on `D_qc`:

`(E ↦ R(g'₂)_*(L(g'₁)^*E ⊗^L L(t')^*K')) ⊣ (G ↦ R(g'₁)_*(L(t')^*K ⊗^L L(g'₂)^*G))`. -/
def baseChangeTransformLeftAdjOfPushTensorAdj
    (h92 : IsIso (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' K))
    (adj518 : tensorQcRight h08F5 ((qcHom adjY' ((pullQc h08F4 g'.hom).obj K)).obj
          ((upperTimes h08FA h0E55 f').obj (structureQcObj X'.obj))) ⋙
        pushQc h08FA f'.hom (isQcqsHom f').qc (isQcqsHom f').qs ⊣
      pullQc h08F4 f'.hom ⋙ tensorQc h08F5 ((pullQc h08F4 g'.hom).obj K)) :
    transform h08F4 h08F5 h08FA q.hom f'.hom (isQcqsHom f').qc (isQcqsHom f').qs
        ((pullQc h08F4 g'.hom).obj
          ((qcHom adjY K).obj ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj)))) ⊣
      pullQc h08F4 f'.hom ⋙ tensorQc h08F5 ((pullQc h08F4 g'.hom).obj K) ⋙
        pushQc h08FA q.hom (isQcqsHom q).qc (isQcqsHom q).qs :=
  transformLeftAdjOfIso h08F4 h08F5 h08FA f'.hom q.hom (isQcqsHom f').qc (isQcqsHom f').qs
    (isQcqsHom q).qc (isQcqsHom q).qs _ _ _ adj518 (@asIso _ _ _ _ _ h92)

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`), from Lemma 9.2 alone (`h92`), the adjunction
of Theorem 5.18 for `(f', L(t')^*K)` being `QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor`:
in the situation of `baseChangeTransformLeftAdjOfPushTensorAdj`, if `θ_K` is invertible and
`L(t')^*K` is `f'`-quasi-perfect and pseudo-coherent, then `Φ_{L(t')^*K'} ⊣ Φ_{L(t')^*K}` on `D_qc`.
In GL26's setting (`t` quasi-affine, `K` pseudo-coherent and relatively perfect over `Y₁`)
`L(t')^*K` is pseudo-coherent (Stacks 08H4) and relatively perfect over `Y₁ ×_S T`
(`Dbcoh.isRelPerfOverFst_baseChangeKernel`), hence `f'`-quasi-perfect (GL26 Lemma 5.7). -/
def baseChangeTransformLeftAdjOfIsIso
    (h92 : IsIso (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' K))
    (hK' : IsQuasiPerfect f'.hom ((pullQc h08F4 g'.hom).obj K).obj)
    (hKpc' : IsPseudoCoherent Y'.obj ((pullQc h08F4 g'.hom).obj K).obj) :
    transform h08F4 h08F5 h08FA q.hom f'.hom (isQcqsHom f').qc (isQcqsHom f').qs
        ((pullQc h08F4 g'.hom).obj
          ((qcHom adjY K).obj ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj)))) ⊣
      pullQc h08F4 f'.hom ⋙ tensorQc h08F5 ((pullQc h08F4 g'.hom).obj K) ⋙
        pushQc h08FA q.hom (isQcqsHom q).qc (isQcqsHom q).qs :=
  baseChangeTransformLeftAdjOfPushTensorAdj h08F4 h08F5 h08FA h0E55 sq hθ adjY adjY' q K h92
    (pushTensorQcHomDualizingAdjPullTensor hassoc hbraid h08F4 h08F5 h08FA h0E55 h08IN h0CR4 h0A8A
        h08FAb htr hPq h09JB
      hGEt hpt hT h06 h08F3 h09M8 hsuppT h0AEC h0AED h0GFD f'.hom (isQcqsHom f') X'.property.1
      adjY' ((pullQc h08F4 g'.hom).obj K) hK' hKpc')

end Cube

end RelativeFM.Spaces.BaseChangeAdjoints
