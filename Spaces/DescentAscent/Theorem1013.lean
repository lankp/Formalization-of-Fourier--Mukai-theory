/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Proposition1011Two
import Spaces.Statements.NonVacuity
import Spaces.Conservative.NonVacuity
import Spaces.Openness.CubeComposition
import Spaces.Points.CommonRepresentative

/-!
# GL26 Theorem 10.13 and Theorem 1.6

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10,
**Theorem 10.13** (`thm:descent_ascent`), and its introductory form **Theorem 1.6**
(`introthm:descent_ascent`).

## What is proved

* `fFOrEquivOn_dbCoh_iff_forall_quasiAffine_fullyFaithful`,
  `fFOrEquivOn_dbCoh_iff_forall_quasiAffine_of_rightAdjoint_dbCoh`: items
  (1) ⇔ (2) (`thm:descent_ascent1`, `thm:descent_ascent2`).  (1) ⇒ (2) is Proposition 10.12, as in
  GL26; (2) ⇒ (1) is Proposition 10.11 (1) at `t = 𝟙 S'` (quasi-affine, flat and surjective).
* **`tfae_descentAscent_of_rightAdjoint_dbCoh`: Theorem 10.13**, as stated
  (`Statements.DescentAscentTFAEStatement`), and
  **`tfae_descentAscent_closedFibres_of_rightAdjoint_dbCoh`: Theorem 1.6**
  (`Statements.DescentAscentClosedFibresTFAEStatement`), for "fully faithful" and
  "an equivalence":
  * (1) ⇔ (2) as above;
  * (2) ⇒ (3): a representative `Spec k ⟶ S'` is quasi-affine (Stacks 09TF,
    `Points.Representative.isQuasiAffineHom_hom`) and `Spec k` is Noetherian;
  * (3) ⇒ (1): Proposition 10.11 (2) (`descent_dbCoh_closedFibres`);
  * (3) ⇒ (4): every closed point has a representative of finite type (`hfin`);
  * (4) ⇒ (3): `fFOrEquivOn_dbCoh_fibreTransform_of_point_eq`, Proposition 10.12 from `Spec k` to
    `Spec ℓ` and Proposition 10.11 (1) from `Spec ℓ` to `Spec k'`, as in GL26.

## What is used

Tagged AxiomMath inputs; the premises `h312`, `h44`, `h62`, `h29`, `h32` (proved in
`SpacesVerified`), `h92` (Lemma 9.2), `h94` (Corollary 9.4) and `hfin`
(`Points.ClosedPointFiniteTypeStatement`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Mates RelativeFM.Spaces.QuasiPerfectRest

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h0E55 : Duality.Tag0E55Input B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (hassoc : PullTensorAssocInput B S hS)
  (hbraid : PullTensorBraidingInput B S hS) (hT : TensorHomDiagonalPerfectInput B S hS)
  (h0A8A : Tag0A8AInput B S hS)
  (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS) (hFA : Tag08FAInput B S hS)
  (hIN : Tag08INInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (h08IKp : Properness.Tag08IKInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h44 : ∀ hZ, RelPerfect.QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (h92 : BaseChangeAdjoints.RelativeDualBaseChangeStatement h4 hFA h0E55)
  (h312 : Properness.PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h08IK : LP26.Tag08IKInput B S hS) (h08HP : LP26.Tag08HPInput B S hS)
 (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : Perfectness.AffinePushforwardLEInput B S hS) (hGE : Perfectness.PushforwardGEInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS) (hLEt : Perfectness.PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)
  (h32 : Conservative.QuasiAffinePushConservativeStatement B S hS) (hfl : IsFlatIdInput B S hS)
  (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (h29 : Points.SuppEqDerivedFibreSupportStatement B S hS) (hfin :
      Points.ClosedPointFiniteTypeStatement B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl in
/-- **Theorem 10.13** (`thm:descent_ascent`), **(1) ⇔ (2), fully faithful case**: in Setup 2.20,
for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, `Φ_K` is
fully faithful on `D^b_coh` iff `Φ_{L(t')^*K}` is, for every quasi-affine `t : T ⟶ S'` from a
Noetherian `T`.  (1) ⇒ (2): Proposition 10.12; (2) ⇒ (1): Proposition 10.11 (1) at `t = 𝟙 S'`. -/
theorem fFOrEquivOn_dbCoh_iff_forall_quasiAffine_fullyFaithful (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
        IsQuasiAffineHom t → FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) :=
  ⟨fun h _ t hT ht => ascent_dbCoh_quasiAffine_fullyFaithful h06 h08F3 h09M8 hsuppT h0AEC h0AED
      h0E55
      h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK
      hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 hZ f₁
      f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht hKq hKpc h1 h2 h,
    fun h => descent_dbCoh_quasiAffine_faithfullyFlat_fullyFaithful h06 h08F3 h09M8 hsuppT h0AEC
        h0AED hPq h0E55
      h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex
      hsupp hempty h08IKp h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso hle hpt h08GK hps
      hft hO hLE hGE hGEt hLEt hpp hZ f₁ f₂ (𝟙 S') hS' hS' hf₁ hfl₁ hf₂ hfl₂
      (isQuasiAffineHom_id S') (isFlatHom_id B S hS hfl S') (Conservative.isSurjective_id S') hKq
      hKpc h1 h2 (h S' (𝟙 S') hS' (isQuasiAffineHom_id S'))⟩

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl in
/-- **Theorem 10.13** (`thm:descent_ascent`), **(1) ⇔ (2)**, for "fully faithful" (`equiv = false`)
and "an equivalence" (`equiv = true`), from Corollary 9.4 (`h94`, used only for equivalences; proved
in `SpacesVerified`, `rightAdjointPreservesDbCoh_unconditional`): the first two entries of the list
of `Statements.DescentAscentTFAEStatement` are equivalent. -/
theorem fFOrEquivOn_dbCoh_iff_forall_quasiAffine_of_rightAdjoint_dbCoh
    (h94 : BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS) (hS' : IsNoetherianSpace
        hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
        IsQuasiAffineHom t → FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) :=
  ⟨fun h _ t hT ht => ascent_dbCoh_quasiAffine_of_rightAdjoint_dbCoh h06 h08F3 h09M8 hsuppT h0AEC
      h0AED h0E55
      h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK
      hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 h94 hZ
      f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht K hKq hKpc h1 h2 equiv h,
    fun h => descent_dbCoh_quasiAffine_faithfullyFlat_of_rightAdjoint_dbCoh h06 h08F3 h09M8 hsuppT
        h0AEC h0AED hPq h0E55
      h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex
      hsupp hempty h08IKp h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso hle hpt h08GK hps
      hft hO hLE hGE hGEt hLEt hpp h94 hZ f₁ f₂ (𝟙 S') hS' hS' hf₁ hfl₁ hf₂ hfl₂
      (isQuasiAffineHom_id S') (isFlatHom_id B S hS hfl S') (Conservative.isSurjective_id S') K hKq
      hKpc h1 h2 equiv (h S' (𝟙 S') hS' (isQuasiAffineHom_id S'))⟩

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hqs in
/-- **Theorem 10.13** (`thm:descent_ascent`), **the step (4) ⇒ (3)**: in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i` and two
representatives `t : Spec k ⟶ S'`, `h : Spec k' ⟶ S'` of one point of `|S'|`, if `Φ_{L(t')^*K}` is
fully faithful (resp. an equivalence) on `D^b_coh`, so is `Φ_{L(h')^*K}`.  GL26's proof: choose a
field `ℓ` with `b : Spec ℓ ⟶ Spec k`, `a : Spec ℓ ⟶ Spec k'` and `t ∘ b = h ∘ a`
(`Points.exists_common_representative`); ascend from `Spec k` to `Spec ℓ` along `b` by
Proposition 10.12 (`prop:ascending`); identify the base change along `t` and then `b` with the
base change along `h ∘ a` (`Openness.fFOrEquivOn_dbCoh_fibreTransform_comp_iff`); descend from
`Spec ℓ` to `Spec k'` along the affine faithfully flat `a` by Proposition 10.11 (1)
(`prop:descent`).  Corollary 9.4 (`h94`) is used only for "an equivalence". -/
theorem fFOrEquivOn_dbCoh_fibreTransform_of_point_eq
    (h94 : BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS) (hS' : IsNoetherianSpace
        hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    (x y : Representative S') (hxy : x.point = y.point)
    (h : FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ y.hom K) := by
  obtain ⟨r, b, a, hb, ha⟩ := Points.exists_common_representative x y hxy
  have hx := isNoetherianSpace_space hqs hZ x
  have hy := isNoetherianSpace_space hqs hZ y
  have hr := isNoetherianSpace_space hqs hZ r
  have hxqa := Points.Representative.isQuasiAffineHom_hom hS'.2.1 x
  have hyqa := Points.Representative.isQuasiAffineHom_hom hS'.2.1 y
  have hflx₁ : IsFlatHom (pullback.snd f₁ x.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ x.hom) hfl₁
  have hflx₂ : IsFlatHom (pullback.snd f₂ x.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ x.hom) hfl₂
  have hfly₁ : IsFlatHom (pullback.snd f₁ y.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ y.hom) hfl₁
  have hfly₂ : IsFlatHom (pullback.snd f₂ y.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ y.hom) hfl₂
  -- the kernels `L(t')^*K` over `Spec k` and `L(h')^*K` over `Spec k'`
  have hKx₁ := isRelPerfOverFst_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ x.hom hS' hx hf₁ hf₂ hfl₂ hxqa h1
  have hKx₂ := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ x.hom hS' hx hf₁ hfl₁ hf₂ hxqa h2
  have hKy₁ := isRelPerfOverFst_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ y.hom hS' hy hf₁ hf₂ hfl₂ hyqa h1
  have hKy₂ := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ y.hom hS' hy hf₁ hfl₁ hf₂ hyqa h2
  -- 1. ascent from `Spec k` to `Spec ℓ` along `b` (Proposition 10.12)
  have h₁ := ascent_dbCoh_quasiAffine_of_rightAdjoint_dbCoh h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55
      h0CR4
    h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb
    hIN hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 h94 hZ
    (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) (Points.fieldMap b) hx hr
    (isProperHom_snd hf₁) hflx₁ (isProperHom_snd hf₂) hflx₂
    (Points.isQuasiAffineHom_fieldMap hZ hqs b) (baseChangeKernel f₁ f₂ x.hom K)
    (h4 (cubeMap f₁ f₂ x.hom) K hKq) (h08H4 (cubeMap f₁ f₂ x.hom) K hKpc) hKx₁ hKx₂ equiv h
  -- 2. `t ∘ b = h ∘ a`
  have h₂ : FFOrEquivOn equiv (DbCoh _) (DbCoh _)
      (fibreTransform (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (Points.fieldMap a)
        (baseChangeKernel f₁ f₂ y.hom K)) :=
    (Openness.fFOrEquivOn_dbCoh_fibreTransform_comp_iff f₁ f₂ y.hom (Points.fieldMap a) h4 hex
      h08H4 equiv K).2
      ((Openness.fFOrEquivOn_fibreTransform_congr f₁ f₂ (hb.trans ha.symm) equiv
        (fun X => DbCoh X) K).1
        ((Openness.fFOrEquivOn_dbCoh_fibreTransform_comp_iff f₁ f₂ x.hom (Points.fieldMap b) h4
          hex h08H4 equiv K).1 h₁))
  -- 3. descent from `Spec ℓ` to `Spec k'` along `a` (Proposition 10.11 (1))
  exact descent_dbCoh_quasiAffine_faithfullyFlat_of_rightAdjoint_dbCoh h06 h08F3 h09M8 hsuppT h0AEC
      h0AED hPq h0E55
    h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex
    hsupp hempty h08IKp h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO
    hLE hGE hGEt hLEt hpp h94 hZ (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom)
    (Points.fieldMap a) hy hr (isProperHom_snd hf₁) hfly₁ (isProperHom_snd hf₂) hfly₂
    (Points.isQuasiAffineHom_fieldMap hZ hqs a) (Points.isFlatHom_fieldMap a)
    (Points.isSurjective_fieldMap a) _ (h4 (cubeMap f₁ f₂ y.hom) K hKq)
    (h08H4 (cubeMap f₁ f₂ y.hom) K hKpc) hKy₁ hKy₂ equiv h₂

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl hqs h29
  hfin in
/-- **Theorem 10.13** (`thm:descent_ascent`), as stated (`Statements.DescentAscentTFAEStatement`),
for "fully faithful" and "an equivalence", from Corollary 9.4 (`h94`) and `hfin` (module
docstring), both proved in `SpacesVerified` (`tfae_descentAscent_unconditional`). -/
theorem tfae_descentAscent_of_rightAdjoint_dbCoh (h94 :
    BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS) :
    DescentAscentTFAEStatement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2 equiv => by
    tfae_have 1 ↔ 2 := fFOrEquivOn_dbCoh_iff_forall_quasiAffine_of_rightAdjoint_dbCoh h06 h08F3
        h09M8 hsuppT h0AEC
      h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA
      h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso
      hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl hZ f₁ f₂ h94 hS' hf₁ hfl₁ hf₂ hfl₂ hKq
      hKpc h1 h2 equiv
    tfae_have 2 → 3 := fun h x _ _ => h x.space x.hom (isNoetherianSpace_space hqs hZ x)
      (Points.Representative.isQuasiAffineHom_hom hS'.2.1 x)
    tfae_have 3 → 1 := descent_dbCoh_closedFibres h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4
      hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp
      hempty h08IKp h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso hle hpt h08GK hps hft
      hO hLE hGE hGEt hLEt hpp hqs h29 hfin h94 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1
      h2 equiv
    tfae_have 3 → 4 := fun h p hp => by
      obtain ⟨x, hx, hxft⟩ := hfin hZ hS' p hp
      exact ⟨x, hx, h x (by rw [hx]; exact hp) hxft⟩
    tfae_have 4 → 3 := fun h x hx _ => by
      obtain ⟨y, hy, hyf⟩ := h x.point hx
      exact fFOrEquivOn_dbCoh_fibreTransform_of_point_eq h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq
        h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR
        hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso hle hpt h08GK
        hps hft hO hLE hGE hGEt hLEt hpp h32 hqs hZ f₁ f₂ h94 hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
        equiv y x hy hyf
    tfae_finish

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl hqs h29
  hfin in
/-- **Theorem 1.6** (`introthm:descent_ascent`), as stated
(`Statements.DescentAscentClosedFibresTFAEStatement`):
Theorem 10.13 without its item (2), for `K ∈ D^b_coh` (`tfae_descentAscent_of_rightAdjoint_dbCoh`).
-/
theorem tfae_descentAscent_closedFibres_of_rightAdjoint_dbCoh (h94 :
    BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS) :
    DescentAscentClosedFibresTFAEStatement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK h1 h2 equiv => by
    have h := tfae_descentAscent_of_rightAdjoint_dbCoh h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55
        h0CR4 hassoc hbraid hT
      h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp
      h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt
      hLEt hpp h32 hfl hqs h29 hfin h94 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK.1.2 hK.2 h1
      h2 equiv
    tfae_have 1 ↔ 2 := h.out 1 3
    tfae_have 1 ↔ 3 := h.out 1 4
    tfae_finish

end RelativeFM.Spaces.DescentAscent
