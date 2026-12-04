/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.Theorem616
import Spaces.Dbcoh.Corollary618

/-!
# GL26 Theorem 1.5: base change for relative perfectness of a bounded coherent kernel

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §1,
over algebraic spaces.

**Theorem 1.5** (`introthm:base_change`): let `f_i : Y_i ⟶ S` be proper flat morphisms of
Noetherian algebraic spaces.  For any `K ∈ D^b_coh(Y₁ ×_S Y₂)`, the following are equivalent:

1. `K` is relatively perfect over `Y₁`;
2. `L(t')^*K` is relatively perfect over `Y₁ ×_S T` for every morphism `t : T ⟶ S` of Noetherian
   algebraic spaces;
3. for every closed point `p ∈ |S|` there exists a representative `t : Spec k ⟶ S` of `p` such
   that `L(t')^*K` is relatively perfect over `Y₁ ×_S Spec k`;
4. there exists a faithfully flat morphism `T ⟶ S` of Noetherian algebraic spaces such that the
   derived pullback of `K` to `Y₁ ×_S Y₂ ×_S T` is relatively perfect over `Y₁ ×_S T`.

The analogous statement holds for `Y₂` in place of `Y₁`.

## What is proved

`isRelPerfOverFst_baseChangeKernel_tfae`, `isRelPerfOverSnd_baseChangeKernel_tfae` (the two cases,
each with flatness of the other morphism only) and `isRelPerfOver_baseChangeKernel_tfae` (both, as
stated).  As in GL26, the theorem is Theorem 6.16
(`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`,
`isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`,
`isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae`: its items (1), (5), (6)) combined with
Corollary 6.18 (`cor:noetherian_base_change_for_relative_perfectness`,
`isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace`,
`isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace`) for (1) ⇒ (2); (2) ⇒ (3) because the
spectrum of a field is a Noetherian algebraic space and every point has a representative.

`Y₁ ×_S T` is `pullback f₁ t`, `Y₁ ×_S Y₂ ×_S T` is the vertex
`pullback (pullback.snd f₁ t) (pullback.snd f₂ t)` of the cube of Setup 2.20, and "relatively
perfect over `Y₁ ×_S T`" is `IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)`, as in
`Spaces/Statements/Main.lean`.  "Faithfully flat" is "flat and surjective on points".  No other
difference.

## Hypotheses

Those of `isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`,
`isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae` (`Spaces/Dbcoh/Theorem616.lean`): the
statements `h44` (GL26 Lemma 4.4), `h312`, `h312c` (GL26 Proposition 3.12) proved in
`SpacesVerified`, `h62` (GL26 Proposition 6.2, proved:
`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), and tagged AxiomMath inputs.

## Non-vacuity

`Spaces/Dbcoh/NonVacuity.lean` (the hypotheses are those of Theorem 6.16).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect
open RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)
  (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h44 : QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (htor : Mates.TorIndependentOfFlatInput B S hS) (hsymm : Mates.TorIndependentSymmInput B S hS)
  (hN : ProperNoetherianInput B S hS)
  (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h312c : PerfOfFibreBoundedSomeClosedStatement B S hS)
  (h62 : IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h08IK : Tag08IKInput B S hS) (h08GK : Tag08GKInput B S hS)
  (hps : ProperFiniteTypeSupportInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hpct : PerfectTensorPseudoCoherentInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hF : BaseChange.FlatBaseChangeInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN
  hqs h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt hLEt hF hpp h08H4 in
/-- **Theorem 1.5, over `Y₁`** (`introthm:base_change`): let `S'` be a Noetherian algebraic
space, `f₁ : Y₁ ⟶ S'` proper, `f₂ : Y₂ ⟶ S'` proper and flat, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.
The following are equivalent: (1) `K` is relatively perfect over `Y₁`; (2) `L(t')^*K` is
relatively perfect over `Y₁ ×_{S'} T` for every morphism `t : T ⟶ S'` from a Noetherian algebraic
space; (3) every closed point of `|S'|` has a representative `t : Spec k ⟶ S'` with `L(t')^*K`
relatively perfect over `Y₁ ×_{S'} Spec k`; (4) `L(t')^*K` is relatively perfect over
`Y₁ ×_{S'} T` for some faithfully flat `t : T ⟶ S'` from a Noetherian algebraic space. -/
theorem isRelPerfOverFst_baseChangeKernel_tfae (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom
    f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] := by
  have h := isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae hZ h08F4 h08F5 hex hsupp hempty h08FA
      h08FAb h08IR h08IN h073B h073B2 hsrc
    h44 htor hsymm hN hqs f₁ f₂ h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt
    hLEt hF hpp h08H4 hS' hf₁ hf₂ hfl₂ hK
  tfae_have 1 → 2 := fun h₁ _ t hT =>
    isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ
        h073B h073B2 hsrc h44 htor hsymm hN
      hex hsupp hempty hqs f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h₁
  tfae_have 2 → 3 := fun h₂ p _ => (exists_represents p).imp fun x hx =>
    ⟨hx, h₂ _ x.hom (isNoetherianSpace_space hqs hZ x)⟩
  tfae_have 3 → 1 := (h.out 5 1).1
  tfae_have 1 ↔ 4 := h.out 1 6
  tfae_finish

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN
  hqs h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt hLEt hF hpp h08H4 in
/-- **Theorem 1.5, over `Y₂`** (`introthm:base_change`): let `S'` be a Noetherian algebraic
space, `f₁ : Y₁ ⟶ S'` proper and flat, `f₂ : Y₂ ⟶ S'` proper, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.
The four conditions of `isRelPerfOverFst_baseChangeKernel_tfae`, for `Y₂` in place of `Y₁`, are
equivalent. -/
theorem isRelPerfOverSnd_baseChangeKernel_tfae (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom
    f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] := by
  have h := isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae hZ h08F4 h08F5 hex hsupp hempty h08FA
      h08FAb h08IR h08IN h073B h073B2 hsrc
    h44 htor hsymm hN hqs f₁ f₂ h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt
    hLEt hF hpp h08H4 hS' hf₁ hfl₁ hf₂ hK
  tfae_have 1 → 2 := fun h₁ _ t hT =>
    isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ
        h073B h073B2 hsrc h44 htor hsymm hN
      hex hsupp hempty hqs f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ h₁
  tfae_have 2 → 3 := fun h₂ p _ => (exists_represents p).imp fun x hx =>
    ⟨hx, h₂ _ x.hom (isNoetherianSpace_space hqs hZ x)⟩
  tfae_have 3 → 1 := (h.out 5 1).1
  tfae_have 1 ↔ 4 := h.out 1 6
  tfae_finish

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN
  hqs h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt hLEt hF hpp h08H4 in
/-- **Theorem 1.5** (`introthm:base_change`): let `f_i : Y_i ⟶ S'` be proper flat morphisms of
Noetherian algebraic spaces and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The following are equivalent, for
`Y₁` and (the second list) for `Y₂`:

1. `K` is relatively perfect over `Y_i`;
2. `L(t')^*K` is relatively perfect over `Y_i ×_{S'} T` for every morphism `t : T ⟶ S'` of
   Noetherian algebraic spaces;
3. for every closed point `p ∈ |S'|` there is a representative `t : Spec k ⟶ S'` of `p` such that
   `L(t')^*K` is relatively perfect over `Y_i ×_{S'} Spec k`;
4. there is a faithfully flat morphism `t : T ⟶ S'` of Noetherian algebraic spaces such that
   `L(t')^*K` is relatively perfect over `Y_i ×_{S'} T`. -/
theorem isRelPerfOver_baseChangeKernel_tfae (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] ∧
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] :=
  ⟨isRelPerfOverFst_baseChangeKernel_tfae hZ h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN
      h073B h073B2 hsrc h44
      htor hsymm hN hqs f₁ f₂ h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt
      hLEt hF hpp h08H4 hS' hf₁ hf₂ hfl₂ hK,
    isRelPerfOverSnd_baseChangeKernel_tfae hZ h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN
        h073B h073B2 hsrc h44
      htor hsymm hN hqs f₁ f₂ h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt
      hLEt hF hpp h08H4 hS' hf₁ hfl₁ hf₂ hK⟩

end RelativeFM.Spaces.Dbcoh
