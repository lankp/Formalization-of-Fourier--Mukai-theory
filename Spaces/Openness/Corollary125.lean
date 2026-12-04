/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Openness.Corollary124
import Spaces.DescentAscent.Proposition1012
import Spaces.DescentAscent.Proposition1011Two
import Spaces.Dbcoh.Corollary618
import Spaces.Dbcoh.Theorem616

/-!
# GL26 Corollary 12.5: full faithfulness and Noetherian base change

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1
(`sec:loci_rel_perf`), over algebraic spaces.

**Corollary 12.5** (`cor:FM_partners_detects_surjectivity`): in Setup 2.20
(`setup:fm_cube_pullback`), let `K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect
over each `Y_i`.

1. If `Φ_K` is fully faithful (resp. an equivalence) on `D^b_coh`, then so is `Φ_{L(t')^*K}`.
2. Suppose `t` is surjective.  If `Φ_{L(t')^*K}` is fully faithful (resp. an equivalence) on
   `D^b_coh`, then so is `Φ_K`.

## What is proved

* `fFOrEquivOn_dbCoh_baseChange_and_surjective_descent`: both parts, for "fully faithful"
  (`equiv = false`) and "an equivalence"
  (`equiv = true`), from the premises listed below.
* `ffLocus equiv f₁ f₂ K`: `fm(K)` for `equiv = false`, `FM(K)` for `equiv = true`
  (`ffLocus_false`, `ffLocus_true`).
* `ffLocus_eq_univ_iff`: `Φ_K` is fully faithful (an equivalence) on `D^b_coh` iff
  `fm(K) = |S|` (resp. `FM(K) = |S|`), the first step of GL26's proof.
* `fibreTransform_dqc_of_dbCoh`, `fibreTransform_dbCoh_of_dqc`: Lemma 10.9
  (`lem:equivalences_induced`) for the fibre of `Φ_K` at a representative.

The "in particular" clause of part 1 (Fourier–Mukai partners) rests on Remark 2.7
(`rem:rel_perfect_is_free`); it is `areFourierMukaiPartners_baseChange`
(`Spaces/Openness/Partners.lean`).

## Proof (GL26's)

`Φ_K` fully faithful on `D^b_coh` ⇒ `fm(K) = |S|`: Proposition 10.12 (`prop:ascending`) for a
representative `s : Spec k ⟶ S` (quasi-affine, Stacks 09TF) and Lemma 10.9 over `Spec k`
(`DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_representative`).  Conversely Lemma 10.9 over
`Spec k` and Theorem 10.13
(`thm:descent_ascent`),
(4) ⇒ (1).  The same for `L(t')^*K` over `T`, which is pseudo-coherent and relatively perfect
over each `Y_i ×_S T` (Corollary 6.18); and `t⁻¹(fm(K)) = fm(L(t')^*K)` (Corollary 12.4).

## Premises

`DescentAscent.AscentDbCohQuasiAffineStatement` (Proposition 10.12),
`Statements.DescentAscentTFAEStatement`
(Theorem 10.13), `Statements.FMLociBaseChangeStatement` (Corollary 12.4:
`Openness.preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence`),
`BaseChangeAdjoints.RightAdjointPreservesDbCohStatement` (Corollary 9.4, for "an
equivalence" only, through Lemma 10.9); `h312`, `h44` (GL26 Proposition 3.12, Lemma 4.4, proved
in `SpacesVerified`); the tagged AxiomMath inputs of Lemma 10.9 and of Corollary 6.18.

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

/-! ### The loci, for both readings -/

section Locus

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- `fm(K)` (`equiv = false`), resp. `FM(K)` (`equiv = true`) of Definition 12.1
(`def:fm_locus`): the points at which `Φ_K` is fully faithful, resp. an equivalence. -/
def ffLocus (equiv : Bool) (K : D B S hS (pullback f₁ f₂)) : Set (Pts S') :=
  {p | ∃ x : Representative S', x.Represents p ∧
    FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K)}

theorem ffLocus_false (K : D B S hS (pullback f₁ f₂)) :
    ffLocus f₁ f₂ false K = fmLocus f₁ f₂ K := rfl

theorem ffLocus_true (K : D B S hS (pullback f₁ f₂)) :
    ffLocus f₁ f₂ true K = FMLocus f₁ f₂ K := rfl

end Locus

/-! ### Lemma 10.9 for a fibre -/

section Fibre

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
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp
  h08IR hTF hTS h073B2 hsrc h44 hqs in
/-- The fibre of `Φ_K` at a representative: fully faithful (an equivalence) on `D^b_coh` implies
so on `D_qc` (`DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_representative`). -/
theorem fibreTransform_dqc_of_dbCoh (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (x : Representative S')
    (equiv : Bool)
    (h : FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K) := by
  have hL := tfae_fFOrEquivOn_dqc_dbCoh_perf_representative h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq
      h0E55 h0CR4 h4 h5 hFA
    hIN hN h073B h073B2 hsrc h08FAb h08IR hTF hTS h08IKp h08H4 h44 h312 h08IK h08HP hqcs
    hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp hqs hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc
    h1 h2 x
  cases equiv
  · exact (hL.1.out 1 2).2 h
  · exact hL.2.1 h

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp
  h08IR hTF hTS h073B2 hsrc h44 hqs in
/-- The fibre of `Φ_K` at a representative: fully faithful (an equivalence) on `D_qc` implies so
on `D^b_coh` (`DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_representative`; Corollary 9.4, `h94`,
for "an
equivalence"). -/
theorem fibreTransform_dbCoh_of_dqc (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (x : Representative S')
    (equiv : Bool) (h94 : equiv = true → BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S
        hS)
    (h : FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K) := by
  have hL := tfae_fFOrEquivOn_dqc_dbCoh_perf_representative h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq
      h0E55 h0CR4 h4 h5 hFA
    hIN hN h073B h073B2 hsrc h08FAb h08IR hTF hTS h08IKp h08H4 h44 h312 h08IK h08HP hqcs
    hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp hqs hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc
    h1 h2 x
  cases equiv
  · exact (hL.1.out 1 2).1 h
  · exact ((hL.2.2 (h94 rfl)).out 1 2).1 h

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp
  h08IR hTF hTS h073B2 hsrc h44 hqs in
/-- **`Φ_K` is fully faithful (an equivalence) on `D^b_coh` iff `fm(K) = |S'|`
(resp. `FM(K) = |S'|`)** (the first step of GL26's proof of Corollary 12.5): in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`.  "⇒" is
Proposition 10.12 (`h1012`) and Lemma 10.9 for the fibres; "⇐" is Lemma 10.9 for the fibres and
Theorem 10.13, (4) ⇒ (1) (`h1013`). -/
theorem ffLocus_eq_univ_iff (h1012 : AscentDbCohQuasiAffineStatement B S hS)
    (h1013 : DescentAscentTFAEStatement B S hS) (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    (h94 : equiv = true → BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS) :
    FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      ffLocus f₁ f₂ equiv K = Set.univ := by
  refine ⟨fun h => Set.eq_univ_of_forall fun p => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : Representative S', x.Represents p := Quot.exists_rep p
    exact ⟨x, hx, fibreTransform_dqc_of_dbCoh h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4
      h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA
      h08FAb hIN hO hLE hGE hGEt hLEt hpp h08IR hTF hTS h073B2 hsrc h44 hqs hZ f₁ f₂ hS' hf₁
      hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 x equiv
      (h1012 hZ f₁ f₂ x.hom hS' (isNoetherianSpace_space hqs hZ x) hf₁ hfl₁ hf₂ hfl₂
        (Points.Representative.isQuasiAffineHom_hom hS'.2.1 x) K hKq hKpc h1 h2 equiv h)⟩
  · refine ((h1013 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2 equiv).out 4 1).1
      fun p _ => ?_
    obtain ⟨x, hx, hxK⟩ : p ∈ ffLocus f₁ f₂ equiv K := h ▸ Set.mem_univ p
    exact ⟨x, hx, fibreTransform_dbCoh_of_dqc h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4
      h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA
      h08FAb hIN hO hLE hGE hGEt hLEt hpp h08IR hTF hTS h073B2 hsrc h44 hqs hZ f₁ f₂ hS' hf₁
      hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 x equiv h94 hxK⟩

end Fibre

/-! ### Corollary 12.5 -/

section Corollary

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
/-- **Corollary 12.5** (`cor:FM_partners_detects_surjectivity`): in Setup 2.20 (`t : T ⟶ S'` a
morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` proper flat), let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`.

1. If `Φ_K` is fully faithful (resp. an equivalence) on `D^b_coh`, then so is `Φ_{L(t')^*K}`.
2. If `t` is surjective and `Φ_{L(t')^*K}` is fully faithful (resp. an equivalence) on `D^b_coh`,
   then so is `Φ_K`.

From Proposition 10.12 (`h1012`), Theorem 10.13 (`h1013`), Corollary 12.4 (`h124`) and, for "an
equivalence", Corollary 9.4 (`h94`).  The "in particular" clause of part 1 is
`areFourierMukaiPartners_baseChange` (`Spaces/Openness/Partners.lean`). -/
theorem fFOrEquivOn_dbCoh_baseChange_and_surjective_descent (h1012 : AscentDbCohQuasiAffineStatement
    B S hS)
    (h1013 : DescentAscentTFAEStatement B S hS) (h124 : FMLociBaseChangeStatement B S hS)
    (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    (h94 : equiv = true → BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS) :
    (FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
        FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K)) ∧
      (IsSurjective B S hS t.hom →
        FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) →
        FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) := by
  -- `L(t')^*K` over `T` satisfies the hypotheses (Corollary 6.18)
  have hKtq : Dqc _ (baseChangeKernel f₁ f₂ t K) := h4 (cubeMap f₁ f₂ t) K hKq
  have hKtpc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ t K) := h08H4 (cubeMap f₁ f₂ t) K hKpc
  have hKt₁ := isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace h4 h5 hFA h08FAb h08IR hIN hZ
      h073B h073B2 hsrc (h44 hZ) hTF hTS
    hN hex hsupp hempty hqs f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h1
  have hKt₂ := isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace h4 h5 hFA h08FAb h08IR hIN hZ
      h073B h073B2 hsrc (h44 hZ) hTF hTS
    hN hex hsupp hempty hqs f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ h2
  have hS := ffLocus_eq_univ_iff h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp h08IR hTF hTS h073B2 hsrc h44 hqs hZ f₁ f₂ h1012 h1013 hS' hf₁ hfl₁
    hf₂ hfl₂ hKq hKpc h1 h2 equiv h94
  have hTT := ffLocus_eq_univ_iff h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp h08IR hTF hTS h073B2 hsrc h44 hqs hZ (pullback.snd f₁ t)
    (pullback.snd f₂ t) h1012 h1013 hT (isProperHom_snd hf₁)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t) hfl₁) (isProperHom_snd hf₂)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t) hfl₂) hKtq hKtpc hKt₁ hKt₂
    equiv h94
  -- Corollary 12.4
  have h124' : ptsMap t ⁻¹' ffLocus f₁ f₂ equiv K =
      ffLocus (pullback.snd f₁ t) (pullback.snd f₂ t) equiv (baseChangeKernel f₁ f₂ t K) := by
    have h := h124 hZ f₁ f₂ t hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2
    cases equiv
    · exact h.1
    · exact h.2
  refine ⟨fun h => hTT.2 ?_, fun hsurj h => hS.2 (Set.eq_univ_of_forall fun p => ?_)⟩
  · rw [← h124', hS.1 h, Set.preimage_univ]
  · obtain ⟨q, rfl⟩ := hsurj p
    have hq : q ∈ ptsMap t ⁻¹' ffLocus f₁ f₂ equiv K := by
      rw [h124', hTT.1 h]
      exact Set.mem_univ q
    exact hq

end Corollary

end RelativeFM.Spaces.Openness
