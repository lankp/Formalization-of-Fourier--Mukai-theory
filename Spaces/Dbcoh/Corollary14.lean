/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.Converse
import Spaces.Properness.Proposition62
import Spaces.QuasiPerfectRest.Preservation

/-!
# GL26 Corollary 1.4: kernels whose transform preserves `D^b_coh`, resp. `Perf`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Corollary 1.4** (`cor:preservation`): let `S` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S` proper morphisms of algebraic spaces and `p_i : Y₁ ×_S Y₂ ⟶ Y_i` the
projections.  For `E ∈ D^-_coh(Y₁ ×_S Y₂)` the following are equivalent:

1. `E` is `p₁`-perfect (resp. `p₂`-perfect);
2. `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` (resp. `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`).

## What is proved

* `RelativelyPerfectIffPreservesStatement`: the statement, as in GL26.
* `isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae`: **Corollary 1.4
  from Theorem 1.3**
  (`h13 : Statements.IsRelativelyPerfectTFAEStatement`, GL26 `thm:stacky_all_coincide`, proved in
  `SpacesVerified`, `isRelativelyPerfect_tfae_unconditional`, from
  `Properness.isRelativelyPerfect_tfae_of_closedPointResidue`), by GL26's proof:
  "combine Propositions 5.6, 6.2 and 6.8".
* `transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect`: the implications (1) ⇒ (2), **without
  Theorem 1.3**.
* `isRelativelyPerfect_snd_iff_transformOver_preserves_perf`: the `p₂` half ("`p₂`-perfect iff
  `Φ_E(Perf) ⊆ Perf`"), from Proposition 6.2, which is proved
  (`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`); Theorem 1.3 is not used.

## Proof

* `p₁`: GL26 Proposition 6.8 (`prop:preservation_of_dbcoh`;
  `isRelativelyPerfect_iff_transformOver_preserves_dbCoh`, whose converse uses Theorem 1.3 and Lemma
  5.4).
* `p₂`, (1) ⇒ (2): `E` is `p₂`-quasi-perfect (GL26 Lemma 5.7,
  `Properness.isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded`; the proved half of
  Proposition 6.2), so `Φ_E(Perf) ⊆ Perf` (Proposition 5.6, (1) ⇒ (2)).
* `p₂`, (2) ⇒ (1): `E` is `p₂`-quasi-perfect (Proposition 5.6, (2) ⇒ (1), with Lemma 5.4), hence
  `p₂`-perfect by Proposition 6.2, "⇐"
  (`Properness.isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`).

The step "`Φ_E(D^b_coh) ⊆ D^b_coh` ⇒ `p₁`-perfect" (Proposition 6.8, "⇐") uses Theorem 1.3,
(2) ⇒ (1), and Lemma 5.4, proved in `SpacesVerified`; Corollary 1.4 as printed is
`SpacesVerified.isRelativelyPerfect_iff_transformOver_preserves_unconditional`.

`E ∈ D^-_coh` enters as "`E ∈ D_qc` and pseudo-coherent" (Stacks 08IK on the Noetherian space
`Y₁ ×_S Y₂`).  "`Φ_E(𝒫) ⊆ 𝒬`" is `∀ A, 𝒫 A → 𝒬 (Φ_E A)`, as in
`IsRelativelyPerfectFstIffPreservesDbCohStatement`.

## Hypotheses

`h13` (see above); `h54 : BoxGeneration.BoxObjIsCompactGeneratorQcStatement` and
`h312 : Properness.PerfOfTensorPointBoundedStatement` (proved in `SpacesVerified`); the AxiomMath
inputs of `isRelativelyPerfect_iff_transformOver_preserves_dbCoh`, of Lemma 5.7 and of
`QuasiPerfectRest.isQuasiPerfect_snd_iff_perf_transformOver_obj`.

## Non-vacuity

`Spaces/Dbcoh/NonVacuity.lean` (`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`: the zero
kernel lies in `D^-_coh`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration
open RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **Corollary 1.4** (`cor:preservation`), the statement of the paper: for a Noetherian
algebraic space `S'`, proper morphisms `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `E` is
`p₁`-perfect iff `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, and `E` is `p₂`-perfect iff
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`.  No gap.  Proved from Theorem 1.3 in
`isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae`. -/
def RelativelyPerfectIffPreservesStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains
    S) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' → IsProperHom f₁ → IsProperHom f₂ →
    ∀ E : D B S hS (pullback f₁ f₂), DminusCoh _ E →
      (IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
          ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
        (IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
          ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A))

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section

variable (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h08GK : Tag08GKInput B S hS) (hps : ProperFiniteTypeSupportInput B S hS)
  (hft : CoherentFiniteTypeInput B S hS)
  (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)

include h312 h08F4 h08F5 h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps
  hft h08FA h08FAb h08IN hO hLE hGE hGEt hLEt hpp in
/-- **Corollary 1.4, (1) ⇒ (2)** (`cor:preservation`), without Theorem 1.3: for a Noetherian
algebraic space `S'`, proper `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, if `E` is
`p₁`-perfect then `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, and if `E` is `p₂`-perfect then
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)` (Proposition 6.8 (1) ⇒ (2); Lemma 5.7 and Proposition 5.6
(1) ⇒ (2)). -/
theorem transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DminusCoh _ E) :
    (IsRelativelyPerfect (pullback.fst f₁ f₂) E →
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
      (IsRelativelyPerfect (pullback.snd f₁ f₂) E →
        ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A)) := by
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hEpc : IsPseudoCoherent _ E := isPseudoCoherent_of_dminusCoh h08IKp hZ hP hE
  exact ⟨fun hrel => transformOver_preserves_dbCoh_of_isRelativelyPerfect h08F4 h08F5 h08H4 h08IK
      hPq h08HP h073B hqcs hiso
      hle hpt hN h08GK hps hft hZ f₁ f₂ hS' hf₁ hf₂ (dqc_of_dminusCoh hE) hEpc hrel,
    fun hrel => QuasiPerfectRest.perf_transformOver_obj_of_isQuasiPerfect_snd f₁ f₂ hpp
      (isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded h312 h08IKp h08GK hps hft
          hpt h08FA h08F5 h08FAb hPq h08IN hO
        hLE hGE hGEt hLEt hZ (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) hEpc hrel)⟩

variable (h62 : IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h54 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
    BoxObjIsCompactGeneratorQcStatement (S := S) (hS := hS) hZ)
  (h06 : Tag06UQInput B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h08F3 : Supported.Tag08F3Input B S hS) (h0GFD : Supported.Tag0GFDInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (h09JB : QuasiPerfect.Tag09JBInput B S hS)
  (h073B2 : LP26.Tag073BTwoInput B S hS) (hsrc : LP26.QuasiCompactSourceInput B S hS)

include h62 h54 h06 hsuppT h08F3 h0GFD h0AEC h0AED h09M8 h09JB h073B2 hsrc h08F5 h08FA h08IN hPq
  hpp h073B hN in
/-- **Corollary 1.4, the `p₂` half** (`cor:preservation`): for a Noetherian algebraic space `S'`,
proper `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `E` is `p₂`-perfect iff
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`.  From Proposition 6.2
(`h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement`, proved by
`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`) and Proposition 5.6 (`h54`, Lemma
5.4, is proved in `SpacesVerified`): `p₂`-perfect ⇔ `p₂`-quasi-perfect ⇔ `Φ_E(Perf) ⊆ Perf`. -/
theorem isRelativelyPerfect_snd_iff_transformOver_preserves_perf (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DminusCoh _ E) :
    IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  exact ((h62 hZ (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) E hE).1).trans
    (QuasiPerfectRest.isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂ hZ h06 h08F5 h08FA h08IN
        h09JB h09M8 hPq hpp h073B
      h073B2 hsrc hsuppT h08F3 h0AEC h0AED h0GFD (h54 hZ) hS'.1 hS'.2.1 hY₁.1 hY₁.2.1 hY₂.1
      hY₂.2.1 E (dqc_of_dminusCoh hE))

variable (h13 : IsRelativelyPerfectTFAEStatement B S hS)
  (hsum : Supported.SupportedDirectSumsInput B S hS)
  (I : Supported.StepInputs B S hS) (hPQs : Supported.PerfectQcohInput B S hS)
  (h08I3 : Tag08I3PerfectInput B S hS)

include h312 h08F4 h08F5 h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps
  hft h08FA h08FAb h08IN hO hLE hGE hGEt hLEt hpp h13 h08F3 hsum h0GFD I hPQs h54 h08I3 h06 hsuppT
  h0AEC h0AED h09M8 h09JB h073B2 hsrc in
/-- **Corollary 1.4** (`cor:preservation`), the statement of the paper, **conditional on
Theorem 1.3** (`h13 : Statements.IsRelativelyPerfectTFAEStatement`; `h54`, `h312` are proved in
`SpacesVerified`).  GL26's proof: Proposition 6.8 for `p₁`; for `p₂`, Proposition 5.6 and
Proposition 6.2 (Lemma 5.7 for "⇒", Theorem 1.3 (3) ⇒ (1) for "⇐"). -/
theorem isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae :
    RelativelyPerfectIffPreservesStatement B S hS := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hf₁ hf₂ E hE
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hEq : Dqc _ E := dqc_of_dminusCoh hE
  have hEpc : IsPseudoCoherent _ E := isPseudoCoherent_of_dminusCoh h08IKp hZ hP hE
  have hmp := transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect h312 h08F4 h08F5 h08H4 h08IK
      h08IKp hPq h08HP h073B hqcs
    hiso hle hpt hN h08GK hps hft h08FA h08FAb h08IN hO hLE hGE hGEt hLEt hpp hZ f₁ f₂ hS' hf₁
    hf₂ hE
  refine ⟨isRelativelyPerfect_iff_transformOver_preserves_dbCoh h13 h08F3 hsum h0GFD I hPQs h54
      h08F4 h08F5 h08H4 h08IK hPq h08HP
    h073B hqcs hiso hle hpt hN h08GK hps hft h08I3 hpp hGEt hLEt h06 hsuppT h0AEC h0AED
    h09M8 hZ f₁ f₂ hS' hf₁ hf₂ E hEq hEpc, hmp.2, fun h => ?_⟩
  refine ((h13 hZ (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) E hEq hEpc).out 3 1).1 ?_
  exact (QuasiPerfectRest.isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂ hZ h06 h08F5 h08FA
      h08IN h09JB h09M8 hPq hpp
    h073B h073B2 hsrc hsuppT h08F3 h0AEC h0AED h0GFD (h54 hZ) hS'.1 hS'.2.1 hY₁.1 hY₁.2.1 hY₂.1
    hY₂.2.1 E hEq).2 h

end

end RelativeFM.Spaces.Dbcoh
