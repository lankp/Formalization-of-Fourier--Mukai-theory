/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Openness.Corollary125
import Spaces.Openness.Remark27

/-!
# GL26 Corollary 12.5 (1), "in particular": base change of Fourier–Mukai partners

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1,
over algebraic spaces.

**Corollary 12.5 (1), last sentence** (`cor:FM_partners_detects_surjectivity`): in Setup 2.20
(`t : T ⟶ S` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S` proper flat), if `Y₁` and
`Y₂` are Fourier–Mukai `S`-partners, then `Y₁ ×_S T` and `Y₂ ×_S T` are Fourier–Mukai
`T`-partners.

## What is proved

* `AreFourierMukaiPartners f₁ f₂`: the definition of GL26 §1 (before Theorem 1.2): there is
  `K ∈ D^b_coh(Y₁ ×_S Y₂)` such that `Φ_K : D_qc(Y₁) ⟶ D_qc(Y₂)` is an equivalence.  (GL26 makes
  the definition for `f₁`, `f₂` proper and flat; these are hypotheses of the results.)
* `areFourierMukaiPartners_baseChange`: the statement above.

## Proof

Let `K ∈ D^b_coh` with `Φ_K` an equivalence on `D_qc`.  By Remark 2.7
(`isRelPerfOver_of_isEquivalenceOn_dqc`), `K` is relatively perfect over each `Y_i`; so `Φ_K` is an
equivalence on `D^b_coh` (Lemma 10.9, with Corollary 9.4), hence so is `Φ_{L(t')^*K}` (Corollary
12.5 (1)), hence `Φ_{L(t')^*K}` is an equivalence on `D_qc` (Lemma 10.9 over `T`, `L(t')^*K` being
pseudo-coherent and relatively perfect over each `Y_i ×_S T` by Corollary 6.18), and
`L(t')^*K ∈ D^b_coh` (Remark 4.2 (1)).  GL26 gives no separate argument ("In particular"); the use
of Remark 2.7 is implicit there.

## Premises

Those of `fFOrEquivOn_dbCoh_baseChange_and_surjective_descent` (Proposition 10.12, Theorem 10.13,
Corollary 12.4, Corollary 9.4) and of `isRelPerfOver_of_isEquivalenceOn_dqc` (Corollary 1.4, Lemma
6.1).

## Non-vacuity

`Spaces/Openness/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.DescentAscent

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Fourier–Mukai `S'`-partners** (GL26 §1, before Theorem 1.2, `thm:fm_locus`): `Y₁` and `Y₂`
(over `S'` by `f₁`, `f₂`) are Fourier–Mukai `S'`-partners if there exists
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` such that `Φ_K : D_qc(Y₁) ⟶ D_qc(Y₂)` is an equivalence.  GL26 makes
the definition for `f₁`, `f₂` proper and flat. -/
def AreFourierMukaiPartners {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') :
    Prop :=
  ∃ K : D B S hS (pullback f₁ f₂), DbCoh _ K ∧
    IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)

section Partners

variable (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h0E55 : Duality.Tag0E55Input B S hS)
  (h0CR4 : Tag0CR4Input B S hS)
  (h312 : Properness.PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hFA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (hIN : Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : Perfectness.AffinePushforwardLEInput B S hS) (hGE : Perfectness.PushforwardGEInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS) (hLEt : Perfectness.PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h44 : ∀ hZ, RelPerfect.QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp
  h08IR hTF hTS h073B2 hsrc h44 hqs hex hsupp hempty in
/-- **Corollary 12.5 (1), "in particular"** (`cor:FM_partners_detects_surjectivity`): in
Setup 2.20 (`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` proper
flat), if `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners, then `Y₁ ×_{S'} T` and `Y₂ ×_{S'} T` are
Fourier–Mukai `T`-partners; the kernel is `L(t')^*K`.

From Remark 2.7 for `D_qc` (`isRelPerfOver_of_isEquivalenceOn_dqc`: Corollary 1.4, `h14`, and Lemma
6.1, `h61`), Proposition 10.12 (`h1012`), Theorem 10.13 (`h1013`), Corollary 12.4 (`h124`) and
Corollary 9.4 (`h94`); module docstring. -/
theorem areFourierMukaiPartners_baseChange (h14 : RelativelyPerfectIffPreservesStatement B S hS)
    (h61 : ExistsIsGEIffHomShiftEqZeroStatement B S hS)
    (hpush : ProperPushforwardMinusCohInput B S hS)
    (h1012 : AscentDbCohQuasiAffineStatement B S hS) (h1013 : DescentAscentTFAEStatement B S hS)
    (h124 : FMLociBaseChangeStatement B S hS)
    (h94 : BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS)
    (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (h : AreFourierMukaiPartners f₁ f₂) :
    AreFourierMukaiPartners (pullback.snd f₁ t) (pullback.snd f₂ t) := by
  obtain ⟨K, hK, hKe⟩ := h
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  -- Remark 2.7: `K` is relatively perfect over each `Y_i`
  obtain ⟨h1, h2⟩ := isRelPerfOver_of_isEquivalenceOn_dqc h14 h61 hpush h06 h09M8 hsuppT h0AEC h0AED
      h4 h5 hFA h08H4
    h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN hGEt hLEt hO hZ f₁ f₂ hS' hf₁ hf₂
    (Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hW hK.1.2 hK.2) hKe
  -- `Φ_K` is an equivalence on `D^b_coh` (Lemma 10.9)
  have hL := tfae_fFOrEquivOn_dqc_dbCoh_perf_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4
      h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ f₁ f₂ hS' hY₁ hY₂ hf₁ hfl₁ hf₂ hfl₂ hK.1.2 hK.2 h1 h2
  have hKb : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) :=
    ((hL.2.2 h94).out 1 2).1 hKe
  -- so is `Φ_{L(t')^*K}` (Corollary 12.5 (1))
  have hKtb : IsEquivalenceOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) :=
    (fFOrEquivOn_dbCoh_baseChange_and_surjective_descent h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55
        h0CR4 h312 h4 h5 h08H4 h08IK
      h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE
      hGEt hLEt hpp h08IR hTF hTS h073B2 hsrc h44 hqs hex hsupp hempty hZ f₁ f₂ t h1012
      h1013 h124 hS' hT hf₁ hfl₁ hf₂ hfl₂ hK.1.2 hK.2 h1 h2 true (fun _ => h94)).1 hKb
  -- `L(t')^*K` over `T` satisfies the hypotheses of Lemma 10.9 (Corollary 6.18)
  have hKt₁ := isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace h4 h5 hFA h08FAb h08IR hIN hZ
      h073B h073B2 hsrc (h44 hZ) hTF hTS
    hN hex hsupp hempty hqs f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h1
  have hKt₂ := isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace h4 h5 hFA h08FAb h08IR hIN hZ
      h073B h073B2 hsrc (h44 hZ) hTF hTS
    hN hex hsupp hempty hqs f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ h2
  have hKtq : Dqc _ (baseChangeKernel f₁ f₂ t K) := h4 (cubeMap f₁ f₂ t) K hK.1.2
  have hKtpc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ t K) := h08H4 (cubeMap f₁ f₂ t) K hK.2
  have hLT := tfae_fFOrEquivOn_dqc_dbCoh_perf_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4
      h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ (pullback.snd f₁ t) (pullback.snd f₂ t) hT
    (isNoetherianSpace_of_isProperHom hN hZ _ hT (isProperHom_snd hf₁))
    (isNoetherianSpace_of_isProperHom hN hZ _ hT (isProperHom_snd hf₂)) (isProperHom_snd hf₁)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t) hfl₁) (isProperHom_snd hf₂)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t) hfl₂) hKtq hKtpc hKt₁ hKt₂
  exact ⟨baseChangeKernel f₁ f₂ t K, ⟨RelPerfect.dbqc_of_isRelativelyPerfect hO _ hKt₁, hKtpc⟩,
      hLT.2.1 hKtb⟩

end Partners

end RelativeFM.Spaces.Openness
