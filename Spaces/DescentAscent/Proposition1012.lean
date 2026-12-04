/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Ascent
import Spaces.DescentAscent.Lemma109
import Spaces.BaseChange.Lemma102
import Spaces.Dbcoh.Lemma614
import Spaces.Conservative.QuasiAffine

/-!
# GL26 Propositions 10.5 and 10.12: base change of adjoint integral transforms; ascent

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.

## What is proved

* `setupCube f₁ f₂ t`: the cube of Setup 2.20 (`setup:fm_cube_pullback`) built from the fibre
  products of `Statements/Notions.lean`, as an `FMCube`; its `Φ` and `ΦT` are definitionally
  `transformOver f₁ f₂ K` and `fibreTransform f₁ f₂ t K`.  `swapCube C`: the cube with `Y₁`, `Y₂`
  exchanged (same `Y₁ ×_S Y₂`), in which a kernel `K'` on `Y₁ ×_S Y₂` gives
  `Φ_{K'} : D(Y₂) ⥤ D(Y₁)`.
* **`isIso_mateEquiv_symm_alphaQc`: Proposition 10.5**
  (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`), for every pair of adjunctions
  `Φ_K ⊣ Φ_{K'}`, `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` on `D_qc` (GL26: those of Proposition 9.3): the
  left mate `λ^K` of `α^{K'}` is an isomorphism.  From Lemma 10.2 for `K'` and the categorical
  `isIso_mateEquiv_symm_of_isIso`.
* GL26 Lemma 3.2 (`lem:quasi-affine_is_conservative`) is the premise
  `Conservative.QuasiAffinePushConservativeStatement` (proved in `SpacesVerified`,
  `isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`).
* `ascent_dqc`: if `Φ_K` is fully faithful (an equivalence) on `D_qc`, so is `Φ_{L(t')^*K}`.
* **`AscentDbCohQuasiAffineStatement`, `ascent_dbCoh_quasiAffine_fullyFaithful`,
  `ascent_dbCoh_quasiAffine_of_rightAdjoint_dbCoh`: Proposition 10.12** (`prop:ascending`): the
  fully faithful case from the premises `h312`, `h44`, `h32`, and both cases from Corollary 9.4
  in addition (used only for equivalences).  All four premises are proved in `SpacesVerified`
  (Corollary 9.4: `rightAdjointPreservesDbCoh_unconditional`); the statement as printed is
  `SpacesVerified.ascent_dbCoh_quasiAffine_unconditional`.

## Proof of Proposition 10.12

GL26's proof.  `L(t')^*K` is pseudo-coherent (Stacks 08H4, the first claim of
`lem:pseudocoherence_affine_faithfully_flat_cover`) and relatively perfect over each
`Y_i ×_{S'} T` (Theorem 6.16, (1) ⇒ (2): `isRelPerfOverFst_baseChangeKernel`,
`isRelPerfOverSnd_baseChangeKernel`), so Lemma 10.9 applies to `K` over `S'` and to `L(t')^*K` over
`T`.  On `D_qc` (`ascent_dqc`, `Spaces/DescentAscent/Ascent.lean`): the essential image of `Lt_i^*`
detects zero (Lemma 3.2 for the quasi-affine `t_i`), and `α^K`, `β^K` are isomorphisms and mates
(Lemmas 6.11, 10.1, 10.2), so by Lemma 7.4 (4) the unit (resp. the unit and the counit) of a right
adjoint of `Φ_{L(t')^*K}` is invertible when `Φ_K` is fully faithful (resp. an equivalence) on
`D_qc` (Stacks 07RB).  For equivalences, Lemma 10.9 over `T` uses Corollary 9.4, as in GL26.

## Hypotheses

* Proposition 10.5 is proved here for every `K, K' ∈ D_qc` and every pair of adjunctions (a
  variant); flatness of `f'₁`, `f'₂` and quasi-compactness/quasi-separatedness of the cube's
  morphisms are what Lemma 10.2 uses (`PushQcqs`; in Setup 2.20 they hold,
  `pushQcqs_setupCube`).  The statement as printed is `isIso_leftMate_alphaQc_rightAdjointKernel`
  (`Spaces/DescentAscent/SetupCube.lean`).
* Proposition 10.12 takes GL26's hypotheses (`K ∈ D_qc` pseudo-coherent, relatively perfect over
  each `Y_i`, `t` quasi-affine, Setup 2.20).
* Lemma 3.2 is a premise `Conservative.QuasiAffinePushConservativeStatement`, stated as
  `SpacesVerified.isZero_of_isZero_push_of_isQuasiAffineHom_unconditional` proves it (no
  quasi-compactness of `X`).

## Inputs

Tagged AxiomMath inputs of Lemma 10.9 (`Lemma109.lean`), of
`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat` and of
`Dbcoh.isRelPerfOverFst_baseChangeKernel`; premises `h312`, `h44`, `h32` (proved in
`SpacesVerified`) and, for equivalences, `BaseChangeAdjoints.RightAdjointPreservesDbCohStatement`.

## Non-vacuity

The hypotheses are those of Lemma 6.14, satisfied by the zero kernel
(`Dbcoh.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`); `PushQcqs` holds for the identity cube
(`BaseChange.pushQcqs_constFMCube`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeFM.FMCube

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The cube of Setup 2.20 -/

section Cube

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **The cube of Setup 2.20** (`setup:fm_cube_pullback`) as an `FMCube`: the fibre products of
`Statements/Notions.lean` (`Y_i ×_{S'} T = pullback f_i t`, `t_i = pullback.fst f_i t`,
`g_i = pullback.snd f_i t`, `t' = cubeMap f₁ f₂ t`), with the faces over `Y₁`, `Y₂` cartesian
(`isPullback_cubeMap_fst`, `isPullback_cubeMap_snd`). -/
abbrev setupCube : FMCube (AlgebraicSpaces B S hS) where
  S₀ := S'
  T := T
  Y₁ := Y₁
  Y₂ := Y₂
  Y₁₂ := pullback f₁ f₂
  Y₁T := pullback f₁ t
  Y₂T := pullback f₂ t
  Y₁₂T := pullback (pullback.snd f₁ t) (pullback.snd f₂ t)
  t := t
  f₁ := f₁
  f₂ := f₂
  f'₁ := pullback.snd f₁ f₂
  f'₂ := pullback.fst f₁ f₂
  t₁ := pullback.fst f₁ t
  t₂ := pullback.fst f₂ t
  t' := cubeMap f₁ f₂ t
  g₁ := pullback.snd f₁ t
  g₂ := pullback.snd f₂ t
  g'₁ := pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)
  g'₂ := pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)
  isPullback_Y₁₂ := IsPullback.of_hasPullback f₁ f₂
  isPullback_Y₁T := IsPullback.of_hasPullback f₁ t
  isPullback_Y₂T := IsPullback.of_hasPullback f₂ t
  isPullback₁ := isPullback_cubeMap_fst f₁ f₂ t
  isPullback₂ := isPullback_cubeMap_snd f₁ f₂ t
  comm_T := pullback.condition

end Cube

/-- **The cube with `Y₁` and `Y₂` exchanged**: same base `S₀`, same `T`, same `Y₁ ×_S Y₂` and
`Y₁ ×_S Y₂ ×_S T`; the projections and the faces are exchanged.  For a kernel `K'` on
`Y₁ ×_S Y₂`, `(swapCube C).Φ P K'` is `Φ_{K'} : D(Y₂) ⥤ D(Y₁)`, the direction of the right adjoint
of `Φ_K` (Proposition 9.3). -/
def swapCube {C₀ : Type*} [Category C₀] (C : FMCube C₀) : FMCube C₀ where
  S₀ := C.S₀
  T := C.T
  Y₁ := C.Y₂
  Y₂ := C.Y₁
  Y₁₂ := C.Y₁₂
  Y₁T := C.Y₂T
  Y₂T := C.Y₁T
  Y₁₂T := C.Y₁₂T
  t := C.t
  f₁ := C.f₂
  f₂ := C.f₁
  f'₁ := C.f'₂
  f'₂ := C.f'₁
  t₁ := C.t₂
  t₂ := C.t₁
  t' := C.t'
  g₁ := C.g₂
  g₂ := C.g₁
  g'₁ := C.g'₂
  g'₂ := C.g'₁
  isPullback_Y₁₂ := C.isPullback_Y₁₂.flip
  isPullback_Y₁T := C.isPullback_Y₂T
  isPullback_Y₂T := C.isPullback_Y₁T
  isPullback₁ := C.isPullback₂
  isPullback₂ := C.isPullback₁
  comm_T := C.comm_T.symm

/-! ### Proposition 10.5 -/

section Proposition105

variable (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS) (hFA : Tag08FAInput B S hS)
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS) (hIN : Tag08INInput B S hS)

include hF hA h08IR hTF hTS hIN in
/-- **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`).  Let `C`
be a cube of algebraic spaces (Setup 2.20) with `f'₁`, `f'₂` flat and `f'_i`, `g'_i`, `t_i`, `t'`
quasi-compact and quasi-separated, and `K, K' ∈ D_qc(Y₁ ×_S Y₂)`.  For **every** pair of
adjunctions `Φ_K ⊣ Φ_{K'}` on `D_qc` and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` on `D_qc`, the left mate
`λ^K : Φ_{L(t')^*K} L t₁^* ⟶ L t₂^* Φ_K` of the isomorphism
`α^{K'} : L t₁^* Φ_{K'} ⟶ Φ_{L(t')^*K'} L t₂^*` (Lemma 6.11 for `K'`, in the exchanged cube) is an
isomorphism.

The proof (`isIso_mateEquiv_symm_of_isIso`, Lemma 10.2 for `K'`) uses only that `β^{K'}`
(Lemma 10.1 for `K'`) is invertible and is the mate of `α^{K'}`.  Inputs: those of
`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat`.

General form: GL26 states this for `t` quasi-affine, `K ∈ D^b_coh` relatively perfect
over `Y₂`, `K' = K^r` the right-adjoint kernel and the adjunctions of Proposition 9.3
(`prop:right_adjoint_pullback`); it holds for every `K, K' ∈ D_qc` and every pair of adjunctions
`Φ_K ⊣ Φ_{K'}`, `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` (Proposition 9.3 provides them:
`BaseChangeAdjoints.exists_adjunction_rightAdjointKernel`,
`BaseChangeAdjoints.rightAdjointKernel_baseChange`). -/
@[paper GL26 "prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms"
  "any K, K' ∈ D_qc and any adjunctions"]
theorem isIso_mateEquiv_symm_alphaQc (C : FMCube (AlgebraicSpaces B S hS)) (hC : PushQcqs C)
    (hC' : PushQcqs (swapCube C)) {K K' : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K)
    (hK' : Dqc C.Y₁₂ K') (hfl₁ : IsFlat B S hS C.f'₁.hom) (hfl₂ : IsFlat B S hS C.f'₂.hom)
    (hqc : IsQuasiCompact B S hS C.t'.hom) (hqs : IsQuasiSeparated B S hS C.t'.hom)
    (adj : PhiQc h4 h5 hFA hC hK ⊣ PhiQc h4 h5 hFA hC' hK')
    (adj' : PhiTQc h4 h5 hFA hC hK ⊣ PhiTQc h4 h5 hFA hC' hK') :
    IsIso ((mateEquiv adj adj').symm (alphaQc h4 h5 hFA hC' hK')) := by
  obtain ⟨-, hβ, hmate⟩ := isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat h4 h5 hFA hC' hK' hF hA
      h08IR hTF hTS hIN hfl₂
    hfl₁ hqc hqs
  have hβ' : IsIso (mateEquiv (adjQc h4 hFA (swapCube C).t₁ hC'.qc_t₁ hC'.qs_t₁)
      (adjQc h4 hFA (swapCube C).t₂ hC'.qc_t₂ hC'.qs_t₂) (alphaQc h4 h5 hFA hC' hK')) := by
    rw [hmate]
    exact hβ
  exact isIso_mateEquiv_symm_of_isIso adj adj' (adjQc h4 hFA (swapCube C).t₂ hC'.qc_t₂ hC'.qs_t₂)
    (adjQc h4 hFA (swapCube C).t₁ hC'.qc_t₁ hC'.qs_t₁) (alphaQc h4 h5 hFA hC' hK') hβ'

end Proposition105

/-! ### Proposition 10.12 -/

section Proposition1012

/-- **Proposition 10.12** (`prop:ascending`).  In Setup 2.20 with `t` quasi-affine (`S'`, `T`
Noetherian, `f_i` proper flat), let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively
perfect over each `Y_i`.  If `Φ_K` is fully faithful (`equiv = false`), resp. an equivalence
(`equiv = true`), on `D^b_coh`, then so is `Φ_{L(t')^*K}`.  GL26's proof: the unit of any right
adjoint of `Φ_{L(t')^*K}` is tested on the essential image of `Lt₁^*`, which detects zero by
Lemma 3.2 (`lem:quasi-affine_is_conservative`), using `α^K`, `β^K` (Lemmas 6.11, 10.1, 10.2). -/
def AscentDbCohQuasiAffineStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S'),
    IsNoetherianSpace hZ S' → IsNoetherianSpace hZ T →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ → IsQuasiAffineHom t →
    ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsPseudoCoherent _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
      ∀ equiv : Bool, FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
        FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K)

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
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h32 : Conservative.QuasiAffinePushConservativeStatement B S hS)
  (h44 : ∀ hZ, RelPerfect.QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

set_option maxHeartbeats 800000 in
-- the adjunctions and mates on the cube of Setup 2.20 are large terms
set_option synthInstance.maxHeartbeats 400000 in
include h06 h0E55 h0CR4 h4 h5 h073B hN hFA hIN hF hA h08IR hTF hTS h073B2 h32 in
/-- **The ascent step of Proposition 10.12 on `D_qc`** (module docstring of
`Spaces/DescentAscent/Ascent.lean`): in Setup 2.20 with `t` quasi-affine, if `Φ_K` is fully
faithful (resp. an equivalence) on `D_qc`, so is `Φ_{L(t')^*K}`.  From Lemmas 6.11, 10.1, 10.2
for `K` (`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat`), Lemma 3.2 for `t₁`, `t₂` (`h32`) and
the categorical
`fullyFaithful_of_mates`, `isEquivalence_of_mates`; no hypothesis on `K` beyond `K ∈ D_qc`. -/
theorem ascent_dqc (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) :
    (FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) →
      FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ t K)) ∧
    (IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) →
      IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ t K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom hN hZ
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  have := Dqc_isTriangulated h06 Y₁
  have := Dqc_isTriangulated h06 Y₂
  have := Dqc_isTriangulated h06 (pullback f₁ t)
  have := Dqc_isTriangulated h06 (pullback f₂ t)
  have := Dqc_isTriangulated h06 (pullback f₁ f₂)
  have := Dqc_isTriangulated h06 (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))
  have hC : PushQcqs (setupCube f₁ f₂ t) :=
    ⟨Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁),
      Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
      h073B hZ Y₁.2 hY₁.2.1 hY₁T.1 _, h073B2 hZ (pullback f₁ t).2 hY₁T.2.1 _,
      h073B hZ Y₂.2 hY₂.2.1 hY₂T.1 _, h073B2 hZ (pullback f₂ t).2 hY₂T.2.1 _⟩
  obtain ⟨hα, hβ, hmate⟩ := isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat h4 h5 hFA hC hKq hF hA
      h08IR hTF hTS hIN
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂)
    (h073B hZ (pullback f₁ f₂).2 hW.2.1 hWT.1 _)
    (h073B2 hZ (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)).2 hWT.2.1 _)
  let pp₁ := adjQc h4 hFA (setupCube f₁ f₂ t).t₁ hC.qc_t₁ hC.qs_t₁
  let pp₂ := adjQc h4 hFA (setupCube f₁ f₂ t).t₂ hC.qc_t₂ hC.qs_t₂
  have hα' : ∀ X, IsIso ((alphaQc h4 h5 hFA hC hKq).app X) := fun X => inferInstance
  have hβ' : ∀ X, IsIso ((mateEquiv pp₁ pp₂ (alphaQc h4 h5 hFA hC hKq)).app X) := by
    rw [hmate]
    exact fun X => inferInstance
  have hqa₁ : IsQuasiAffineHom (pullback.fst f₁ t) := IsQuasiAffineHom.of_isPullback
    (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₁ t).flip) ht
  have hqa₂ : IsQuasiAffineHom (pullback.fst f₂ t) := IsQuasiAffineHom.of_isPullback
    (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht
  have hcons₁ : ∀ Y : (Dqc (pullback f₁ t)).FullSubcategory,
      IsZero ((pushQcP hFA (setupCube f₁ f₂ t).t₁ hC.qc_t₁ hC.qs_t₁).obj Y) → IsZero Y :=
    fun Y hY => IsZero.of_full_of_faithful_of_isZero (Dqc _).ι Y
      (h32 hZ _ hqa₁ hY₁T.1 hY₁T.2.1 hY₁.2.1 Y.obj Y.property ((Dqc _).ι.map_isZero hY))
  have hcons₂ : ∀ Y : (Dqc (pullback f₂ t)).FullSubcategory,
      IsZero ((pushQcP hFA (setupCube f₁ f₂ t).t₂ hC.qc_t₂ hC.qs_t₂).obj Y) → IsZero Y :=
    fun Y hY => IsZero.of_full_of_faithful_of_isZero (Dqc _).ι Y
      (h32 hZ _ hqa₂ hY₂T.1 hY₂T.2.1 hY₂.2.1 Y.obj Y.property ((Dqc _).ι.map_isZero hY))
  have hp₁T := BaseChangeAdjoints.isQcqsHom_fst hZ (pullback.snd f₁ t) (pullback.snd f₂ t) hY₁T hWT
    (isProperHom_snd hf₂)
  have hp₂T := BaseChangeAdjoints.isQcqsHom_snd hZ (pullback.snd f₁ t) (pullback.snd f₂ t) hY₂T hWT
    (isProperHom_snd hf₁)
  let KT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory :=
    ⟨baseChangeKernel f₁ f₂ t K, h4 _ K hKq⟩
  let adj' : PhiTQc h4 h5 hFA hC hKq ⊣ _ := BaseChangeAdjoints.transformAdj h4 h5 hFA h0E55
    (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hp₁T.qc hp₁T.qs hp₂T
    (coheratorAdj h0CR4 hZ _ hWT.1 hWT.2.1) KT
  have : (pullQcP h4 (setupCube f₁ f₂ t).t₁).CommShift ℤ :=
    inferInstanceAs ((pullQc h4 (pullback.fst f₁ t)).CommShift ℤ)
  have : (pullQcP h4 (setupCube f₁ f₂ t).t₂).CommShift ℤ :=
    inferInstanceAs ((pullQc h4 (pullback.fst f₂ t)).CommShift ℤ)
  have : (pullQcP h4 (setupCube f₁ f₂ t).t₁).Additive :=
    inferInstanceAs ((pullQc h4 (pullback.fst f₁ t)).Additive)
  have : (pullQcP h4 (setupCube f₁ f₂ t).t₂).Additive :=
    inferInstanceAs ((pullQc h4 (pullback.fst f₂ t)).Additive)
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y₂
  have : (Dqc (pullback f₂ t)).IsClosedUnderIsomorphisms :=
    Supported.isClosedUnderIsomorphisms_qcohDerived _
  let e : PhiQc h4 h5 hFA hC hKq ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K := Iso.refl _
  let e' : PhiTQc h4 h5 hFA hC hKq ⋙ (Dqc (pullback f₂ t)).ι ≅
      (Dqc (pullback f₁ t)).ι ⋙ fibreTransform f₁ f₂ t K := Iso.refl _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _⟩ := (fullyFaithfulOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).1
      ((fullyFaithfulOn_iff_of_iso e le_rfl).1 h)
    exact (fullyFaithfulOn_iff_of_iso e' le_rfl).2
      ((fullyFaithfulOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).2
        (fullyFaithful_of_mates pp₁ pp₂ (alphaQc h4 h5 hFA hC hKq) hα' hβ' hcons₁ adj'))
  · have : (PhiQc h4 h5 hFA hC hKq).IsEquivalence :=
      (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).1
        ((isEquivalenceOn_iff_of_iso e le_rfl le_rfl).1 h)
    have hΦ' : (PhiTQc h4 h5 hFA hC hKq).IsEquivalence :=
      isEquivalence_of_mates pp₁ pp₂ (alphaQc h4 h5 hFA hC hKq) hα' hβ' hcons₁ hcons₂ adj'
    exact (isEquivalenceOn_iff_of_iso e' le_rfl le_rfl).2
      ((isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).2 hΦ')

set_option synthInstance.maxHeartbeats 400000 in
-- instances on the triangulated subcategories `D_qc` of the fibre products
include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA
  h08IR hTF hTS h073B2 hsrc h32 h44 in
/-- **Proposition 10.12** (`prop:ascending`), both cases: the fully faithful case, and the
equivalence case from Corollary 9.4.  Proof: Lemma 10.9 over `S'` (`D^b_coh` ⇒ `D_qc`, which
needs no Corollary 9.4), the ascent on `D_qc` (`ascent_dqc`), and Lemma 10.9 over `T` for
`L(t')^*K` (`D_qc` ⇒ `D^b_coh`; for equivalences this is where Corollary 9.4 enters), `L(t')^*K`
being pseudo-coherent (Stacks 08H4) and relatively perfect over each `Y_i ×_{S'} T`
(`isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`). -/
theorem ascent_dbCoh_quasiAffine_core (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K)
    (hKpc : IsPseudoCoherent _ K) (h1 : IsRelPerfOverFst f₁ f₂ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
      FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K)) ∧
    (BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS →
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
      IsEquivalenceOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hbase := tfae_fFOrEquivOn_dqc_dbCoh_perf_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4
      h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ f₁ f₂ hS' hY₁ hY₂ hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
  have hfl₁T : IsFlatHom (pullback.snd f₁ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t) hfl₁
  have hfl₂T : IsFlatHom (pullback.snd f₂ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t) hfl₂
  have h1T := isRelPerfOverFst_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h1
  have h2T := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h2
  have hTl := tfae_fFOrEquivOn_dqc_dbCoh_perf_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4
      h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ (pullback.snd f₁ t) (pullback.snd f₂ t) hT hY₁T hY₂T
    (isProperHom_snd hf₁) hfl₁T (isProperHom_snd hf₂) hfl₂T (h4 _ K hKq) (h08H4 _ K hKpc) h1T h2T
  have hasc := ascent_dqc h06 h0E55 h0CR4 h4 h5 h073B hN hFA hIN hF hA h08IR hTF hTS h073B2 h32 hZ
    f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht hKq
  exact ⟨fun h => (hTl.1.out 1 2).1 (hasc.1 ((hbase.1.out 1 2).2 h)),
    fun h94 h => ((hTl.2.2 h94).out 1 2).1 (hasc.2 (hbase.2.1 h))⟩

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA
  h08IR hTF hTS h073B2 hsrc h32 h44 in
/-- **Proposition 10.12** (`prop:ascending`), **fully faithful case**: in Setup 2.20 with `t`
quasi-affine, for `K ∈ D_qc` pseudo-coherent and relatively perfect over each `Y_i`, if `Φ_K` is
fully faithful on `D^b_coh` then so is `Φ_{L(t')^*K}`.  From tagged AxiomMath inputs and the
premises `h312` (Proposition 3.12 (3) ⇒ (1)), `h44` (Lemma 4.4) and `h32` (Lemma 3.2), all three
proved in `SpacesVerified`. -/
theorem ascent_dbCoh_quasiAffine_fullyFaithful (hS' : IsNoetherianSpace hZ S')
    (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (ht : IsQuasiAffineHom t)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (h : FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) :
    FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) :=
  (ascent_dbCoh_quasiAffine_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5 h08H4
    h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE
    hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 hZ f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht hKq
    hKpc h1 h2).1 h

end Proposition1012

section Statement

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
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h32 : Conservative.QuasiAffinePushConservativeStatement B S hS)
  (h44 : ∀ hZ, RelPerfect.QuasiAffinePushReflectsBoundedStatement B S hS hZ)

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA
  h08IR hTF hTS h073B2 hsrc h32 h44 in
/-- **Proposition 10.12** (`prop:ascending`), as stated, from Corollary 9.4 (`h94`, used only for
"an equivalence"; proved in `SpacesVerified`, `rightAdjointPreservesDbCoh_unconditional`, which
gives the statement as printed, `ascent_dbCoh_quasiAffine_unconditional`); the fully faithful
case is `ascent_dbCoh_quasiAffine_fullyFaithful`. -/
theorem ascent_dbCoh_quasiAffine_of_rightAdjoint_dbCoh (h94 :
    BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS) :
    AscentDbCohQuasiAffineStatement B S hS :=
  fun hZ _ _ _ _ f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht _ hKq hKpc h1 h2 equiv h => by
    have hc := ascent_dbCoh_quasiAffine_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4
      h5 h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN
      hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 hZ f₁ f₂ t hS' hT hf₁ hfl₁
      hf₂ hfl₂ ht hKq hKpc h1 h2
    cases equiv
    · exact hc.1 h
    · exact hc.2 h94 h

end Statement

end RelativeFM.Spaces.DescentAscent
