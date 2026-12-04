/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Proposition1012
import Spaces.BaseChangeAdjoints.Proposition93AsStated

/-!
# Setup 2.20 and the cube hypotheses; GL26 Lemma 10.2 and Proposition 10.5 as printed

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Setup 2.20 (`setup:fm_cube_pullback`) and §10.1 (`sec:fully_faithful_equivalence`).

## Main results

* `pushQcqs_setupCube`, `pushQcqs_swapCube_setupCube`, `isFlat_setupCube_f'₁`,
  `isFlat_setupCube_f'₂`, `isQuasiCompact_setupCube_t'`, `isQuasiSeparated_setupCube_t'`: in
  Setup 2.20 (`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` proper and
  flat), the cube `setupCube f₁ f₂ t` has the properties used by Lemmas 6.11, 10.1, 10.2 and
  Proposition 10.5: the base changes `f'_i`, `g'_i` of the `f_i` are proper (so quasi-compact and
  quasi-separated) and flat, and `t_i`, `t'` are quasi-compact and quasi-separated, their sources
  being Noetherian (proper over a Noetherian space) and their targets quasi-separated.
* `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_setup`: **Lemma 10.2**
  (`lem:integral_transform_is_morphism_of_adjoints`) as printed.
* `isIso_leftMate_alphaQc_rightAdjointKernel`: **Proposition 10.5**
  (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`) as printed.

## Implementation notes

The as-printed forms are the general forms (`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat`,
`isIso_mateEquiv_symm_alphaQc`, which assume the cube hypotheses) at `setupCube`, with the cube
hypotheses derived here.  In Proposition 10.5 the two adjunctions `Φ_K ⊣ Φ_{K^r}` and
`Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K^r}` "which make sense by Proposition 9.3" are arguments (they exist by
Proposition 9.3, `BaseChangeAdjoints.exists_adjunction_rightAdjointKernel` and
`BaseChangeAdjoints.rightAdjointKernel_baseChange`; the conclusion holds for every such pair), and
`K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` is `BaseChangeAdjoints.rightAdjointKernel`.  The hypotheses
"`t` quasi-affine", "`K ∈ D^b_coh`" and "relatively perfect over `Y₂`" of the proposition are
those under which Proposition 9.3 provides the adjunctions; the proof does not use them.

Tagged inputs: Stacks 08F4, 08F5, 08FA (1), 0A1K/08IR, 0D6D, "flat ⟹ Tor independent" and its
symmetry, 08IN (as for the general forms), and for the cube hypotheses
`Dbcoh.ProperNoetherianInput` (a space proper over a Noetherian space is Noetherian),
`LP26.Tag073BInput`, `LP26.Tag073BTwoInput` (Stacks 073B, 03KR).

## Tags

Fourier–Mukai transform, base change, mates
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeFM.FMCube

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Setup 2.20 implies the cube hypotheses -/

section Hypotheses

variable (hN : ProperNoetherianInput B S hS) (h073B : LP26.Tag073BInput B S hS)
  (h073B2 : LP26.Tag073BTwoInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

include hN h073B h073B2 in
/-- In Setup 2.20 (`setup:fm_cube_pullback`), the pushforwards along `f'₁`, `g'₁`, `t₁`, `t₂` of
`setupCube f₁ f₂ t` are taken along quasi-compact quasi-separated morphisms: `f'₁`, `g'₁` are base
changes of the proper `f₁`, and `Y_i ×_{S'} T` is Noetherian (proper over `T`), so `t_i` is
quasi-compact (Stacks 073B) and quasi-separated (03KR). -/
theorem pushQcqs_setupCube (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) : PushQcqs (setupCube f₁ f₂ t) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  exact ⟨Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁),
    Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁),
    Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
    Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
    h073B hZ Y₁.2 hY₁.2.1 hY₁T.1 _, h073B2 hZ (pullback f₁ t).2 hY₁T.2.1 _,
    h073B hZ Y₂.2 hY₂.2.1 hY₂T.1 _, h073B2 hZ (pullback f₂ t).2 hY₂T.2.1 _⟩

include hN h073B h073B2 in
/-- `pushQcqs_setupCube` for the cube with `Y₁` and `Y₂` exchanged. -/
theorem pushQcqs_swapCube_setupCube (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) :
    PushQcqs (swapCube (setupCube f₁ f₂ t)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  exact ⟨Kernels.isQuasiCompact_of_isProper (isProperHom_fst hf₂),
    Kernels.isQuasiSeparated_of_isProper (isProperHom_fst hf₂),
    Kernels.isQuasiCompact_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
    Kernels.isQuasiSeparated_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
    h073B hZ Y₂.2 hY₂.2.1 hY₂T.1 _, h073B2 hZ (pullback f₂ t).2 hY₂T.2.1 _,
    h073B hZ Y₁.2 hY₁.2.1 hY₁T.1 _, h073B2 hZ (pullback f₁ t).2 hY₁T.2.1 _⟩

/-- In Setup 2.20, `f'₁ : Y₁ ×_{S'} Y₂ ⟶ Y₂` is flat, as a base change of the flat `f₁`. -/
theorem isFlat_setupCube_f'₁ (hfl₁ : IsFlatHom f₁) :
    IsFlat B S hS (setupCube f₁ f₂ t).f'₁.hom :=
  Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁

/-- In Setup 2.20, `f'₂ : Y₁ ×_{S'} Y₂ ⟶ Y₁` is flat, as a base change of the flat `f₂`. -/
theorem isFlat_setupCube_f'₂ (hfl₂ : IsFlatHom f₂) :
    IsFlat B S hS (setupCube f₁ f₂ t).f'₂.hom :=
  Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂

include hN h073B in
/-- In Setup 2.20, `t' : Y₁ ×_{S'} Y₂ ×_{S'} T ⟶ Y₁ ×_{S'} Y₂` is quasi-compact: its source is
Noetherian (proper over `Y₂ ×_{S'} T`) and its target quasi-separated (Stacks 073B). -/
theorem isQuasiCompact_setupCube_t' (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) :
    IsQuasiCompact B S hS (setupCube f₁ f₂ t).t'.hom := by
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom hN hZ
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  exact h073B hZ (pullback f₁ f₂).2 hW.2.1 hWT.1 (cubeMap f₁ f₂ t).hom

include hN h073B2 in
/-- In Setup 2.20, `t'` is quasi-separated: its source is quasi-separated (Stacks 03KR). -/
theorem isQuasiSeparated_setupCube_t' (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) :
    IsQuasiSeparated B S hS (setupCube f₁ f₂ t).t'.hom := by
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom hN hZ
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  exact h073B2 hZ (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)).2 hWT.2.1
    (cubeMap f₁ f₂ t).hom

end Hypotheses

/-! ### Lemma 10.2 and Proposition 10.5 as printed -/

section AsPrinted

variable (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS) (hFA : Tag08FAInput B S hS)
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS) (hIN : Tag08INInput B S hS)
  (hN : ProperNoetherianInput B S hS) (h073B : LP26.Tag073BInput B S hS)
  (h073B2 : LP26.Tag073BTwoInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

include hF hA h08IR hTF hTS hIN in
/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`).  Consider Setup 2.20
(`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` proper and flat) and
`K ∈ D_qc(Y₁ ×_{S'} Y₂)`.  The isomorphisms `α^K : L t₂^* Φ_K ⟶ Φ_{L(t')^*K} L t₁^*`
(Lemma 6.11) and `β^K : Φ_K R(t₁)_* ⟶ R(t₂)_* Φ_{L(t')^*K}` (Lemma 10.1) of functors between the
categories `D_qc` are respectively left and right mates under `L t₁^* ⊣ R(t₁)_*` and
`L t₂^* ⊣ R(t₂)_*`. -/
@[paper GL26 "lem:integral_transform_is_morphism_of_adjoints"]
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_of_setup (hS' : IsNoetherianSpace hZ S')
    (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc (pullback f₁ f₂) K) :
    let hC := pushQcqs_setupCube hN h073B h073B2 hZ f₁ f₂ t hS' hT hf₁ hf₂
    IsIso (alphaQc h4 h5 hFA hC hK) ∧ IsIso (betaQc h4 h5 hFA hC hK) ∧
      mateEquiv (adjQc h4 hFA (setupCube f₁ f₂ t).t₁ hC.qc_t₁ hC.qs_t₁)
          (adjQc h4 hFA (setupCube f₁ f₂ t).t₂ hC.qc_t₂ hC.qs_t₂) (alphaQc h4 h5 hFA hC hK) =
        betaQc h4 h5 hFA hC hK :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat h4 h5 hFA
    (pushQcqs_setupCube hN h073B h073B2 hZ f₁ f₂ t hS' hT hf₁ hf₂) hK hF hA h08IR hTF hTS hIN
    (isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) (isFlat_setupCube_f'₂ f₁ f₂ t hfl₂)
    (isQuasiCompact_setupCube_t' hN h073B hZ f₁ f₂ t hS' hT hf₁ hf₂)
    (isQuasiSeparated_setupCube_t' hN h073B2 hZ f₁ f₂ t hT hf₁ hf₂)

variable (h0E55 : Duality.Tag0E55Input B S hS)

include hF hA h08IR hTF hTS hIN in
/-- **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`).
Consider Setup 2.20 (`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'`
proper and flat) with `t` quasi-affine, and let `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` be relatively perfect
over `Y₂`, with right-adjoint kernel `K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` (Proposition 9.3,
`BaseChangeAdjoints.rightAdjointKernel`).  For the adjunctions `Φ_K ⊣ Φ_{K^r}` and
`Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K^r}` on `D_qc` of Proposition 9.3, the left mate
`λ^K : Φ_{L(t')^*K} L t₁^* ⟶ L t₂^* Φ_K` of the isomorphism
`α^{K^r} : L t₁^* Φ_{K^r} ⟶ Φ_{L(t')^*K^r} L t₂^*` (Lemma 6.11) is an isomorphism. -/
@[paper GL26 "prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms"]
theorem isIso_leftMate_alphaQc_rightAdjointKernel (hS' : IsNoetherianSpace hZ S')
    (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (_ht : IsQuasiAffineHom t)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (_hKdb : DbCoh _ K.obj)
    (_h2 : IsRelPerfOverSnd f₁ f₂ K.obj) (hp : Duality.IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) :
    let hC := pushQcqs_setupCube hN h073B h073B2 hZ f₁ f₂ t hS' hT hf₁ hf₂
    let hC' := pushQcqs_swapCube_setupCube hN h073B h073B2 hZ f₁ f₂ t hS' hT hf₁ hf₂
    let Kr := BaseChangeAdjoints.rightAdjointKernel hFA h0E55 f₁ f₂ hp adjZ K
    ∀ (adj : PhiQc h4 h5 hFA hC K.property ⊣ PhiQc h4 h5 hFA hC' Kr.property)
      (adj' : PhiTQc h4 h5 hFA hC K.property ⊣ PhiTQc h4 h5 hFA hC' Kr.property),
      IsIso ((mateEquiv adj adj').symm (alphaQc h4 h5 hFA hC' Kr.property)) := by
  intro _ _ _ adj adj'
  exact isIso_mateEquiv_symm_alphaQc h4 h5 hFA hF hA h08IR hTF hTS hIN (setupCube f₁ f₂ t)
      (pushQcqs_setupCube hN h073B h073B2 hZ f₁ f₂ t hS' hT hf₁ hf₂)
      (pushQcqs_swapCube_setupCube hN h073B h073B2 hZ f₁ f₂ t hS' hT hf₁ hf₂) K.property
      (BaseChangeAdjoints.rightAdjointKernel hFA h0E55 f₁ f₂ hp adjZ K).property
      (isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) (isFlat_setupCube_f'₂ f₁ f₂ t hfl₂)
      (isQuasiCompact_setupCube_t' hN h073B hZ f₁ f₂ t hS' hT hf₁ hf₂)
      (isQuasiSeparated_setupCube_t' hN h073B2 hZ f₁ f₂ t hT hf₁ hf₂) adj adj'

end AsPrinted

end RelativeFM.Spaces.DescentAscent
