/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.Reflecting
import Spaces.Dbcoh.Lemma614
import Spaces.Points.QuasiAffine
import Spaces.Points.ClosedPoints
import Spaces.Conservative.NonVacuity

/-!
# GL26 Theorem 6.16: relative perfectness of a bounded pseudo-coherent kernel and base change

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`): let `S` be a
Noetherian algebraic space and `f₁ : Y₁ ⟶ S`, `f₂ : Y₂ ⟶ S` proper morphisms with `f₂` (resp.
`f₁`) flat; for a morphism `t : T ⟶ S`, consider the cube (`diag:fm_cube_pullback`) obtained by
base change along `t`.  Let `K ∈ D^b_coh(Y₁ ×_S Y₂)`.  The following are equivalent:

1. `K` is relatively perfect over `Y₁` (resp. `Y₂`);
2. `L(t')^*K` is relatively perfect over `Y₁ ×_S T` (resp. `Y₂ ×_S T`) for every quasi-affine
   morphism `t : T ⟶ S` from a Noetherian algebraic space;
3. `L(t')^*K` is relatively perfect over `Y₁ ×_S Spec k` (resp. `Y₂ ×_S Spec k`) for all
   morphisms `t : Spec k ⟶ S` from a field;
4. for each closed point `p ∈ |S|`, the same for all `t : Spec k ⟶ S` representing `p`;
5. for each closed point `p ∈ |S|`, the same for some `t : Spec k ⟶ S` representing `p`;
6. `L(t')^*K` is relatively perfect over `Y₁ ×_S T` (resp. `Y₂ ×_S T`) for some faithfully flat
   morphism `t : T ⟶ S` of Noetherian algebraic spaces.

(GL26's labels: `…_affine1`, `…_affine2`, `…_affine3`, `…_affine3_closed`,
`…_affine3_closed_some`, `…_affine4`.)

## What is proved

* `isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`,
  `isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae` (GL26's theorem, `f₂`, resp. `f₁`, flat): the
  equivalence of the six conditions, from GL26 Proposition 6.2
  (`h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement`, proved by
  `Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), which enters only through (5) ⇒
  (1) (Proposition 6.15 (3), `isRelPerfOverFst_of_closedFibres`,
  `isRelPerfOverSnd_of_closedFibres`).
* **Without Proposition 6.2**: (1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (5) and (1) ⇔ (6)
  (`isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres`,
  `isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres`,
  `isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel`,
  `isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel`), from tagged AxiomMath inputs and
  the statements `h44` (GL26 Lemma 4.4), proved in `SpacesVerified`.
* A morphism `Spec k ⟶ X` from a field to a quasi-separated algebraic space is quasi-affine
  (Stacks 09TF, as GL26 cites here: `Points.Representative.isQuasiAffineHom_hom`).

## Proof

* (1) ⇒ (2): `isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`
  (Proposition 4.5 for the tor-independent face of the cube, `Spaces/Dbcoh/Lemma614.lean`).
* (2) ⇒ (3): `Spec k` is a Noetherian algebraic space and `t` is quasi-affine, `S` being
  quasi-separated (Stacks 09TF).
* (3) ⇒ (4) ⇒ (5): clear (every point has a representative).
* (5) ⇒ (1): Proposition 6.15 (3).
* (1) ⇒ (6): `t = 𝟙_S`, which is quasi-affine, flat and surjective, and (1) ⇒ (2).
* (6) ⇒ (1): Proposition 6.15 (1).

"Faithfully flat" is "flat and surjective on points" (AxiomMath's `IsFlat`, `IsSurjective`); a
morphism from a field is a `Statements.Representative`.

This is GL26's proof.

## Rendering

GL26's theorem is `isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae` (over `Y₁`, `f₂` flat) and
`isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae` (over `Y₂`, `f₁` flat).

## Hypotheses

Inputs: those of `Spaces/Dbcoh/Reflecting.lean` and `Spaces/Dbcoh/Lemma614.lean`.

## Non-vacuity

`Spaces/Dbcoh/NonVacuity.lean`.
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

section Theorem

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  -- Proposition 6.15 (1)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)
  -- (1) ⇒ (2)
  (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h44 : QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (htor : Mates.TorIndependentOfFlatInput B S hS) (hsymm : Mates.TorIndependentSymmInput B S hS)
  (hN : ProperNoetherianInput B S hS)
  -- (2) ⇒ (3)
  (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h08F4 h08F5 h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN hqs in
/-- **Theorem 6.16, (1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (5), over `Y₁`**
(`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), without Proposition 6.2: for
`S'` Noetherian, `f₁` proper, `f₂` proper and flat, if `K` is relatively perfect over `Y₁`, then
`L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T` for every quasi-affine `t : T ⟶ S'` from a
Noetherian algebraic space, and for every `t : Spec k ⟶ S'` from a field. -/
theorem isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverFst f₁ f₂ K) :
    (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)) ∧
      ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) := by
  have h₂ : ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
      IsQuasiAffineHom t →
      IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
    fun _ t hT ht => isRelPerfOverFst_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B
      h073B2 hsrc h44 htor hsymm hN f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht hK
  exact ⟨h₂, fun x => h₂ _ x.hom (isNoetherianSpace_space hqs hZ x)
    (Points.Representative.isQuasiAffineHom_hom hS'.2.1 x)⟩

include h08F4 h08F5 h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN hqs in
/-- **Theorem 6.16, (1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (5), over `Y₂`**, without Proposition 6.2: as
`isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres`, for `f₁` proper and flat and `f₂`
proper. -/
theorem isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverSnd f₁ f₂ K) :
    (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)) ∧
      ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) := by
  have h₂ : ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
      IsQuasiAffineHom t →
      IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
    fun _ t hT ht => isRelPerfOverSnd_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B
      h073B2 hsrc h44 htor hsymm hN f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht hK
  exact ⟨h₂, fun x => h₂ _ x.hom (isNoetherianSpace_space hqs hZ x)
    (Points.Representative.isQuasiAffineHom_hom hS'.2.1 x)⟩

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm
  hN in
/-- **Theorem 6.16, (1) ⇔ (6), over `Y₁`**
(`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), without Proposition 6.2: for
`S'` Noetherian, `f₁` proper, `f₂` proper and flat and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, `K` is relatively
perfect over `Y₁` iff `L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T` for some faithfully flat
`t : T ⟶ S'` of Noetherian algebraic spaces.  "⇒": `t = 𝟙`; "⇐": Proposition 6.15 (1). -/
theorem isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc _ K) :
    IsRelPerfOverFst f₁ f₂ K ↔
      ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
        IsSurjective B S hS t.hom ∧
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
  ⟨fun h => ⟨S', 𝟙 S', hS', isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _),
      Conservative.isSurjective_id S',
      isRelPerfOverFst_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B h073B2 hsrc
        h44 htor hsymm hN f₁ f₂ (𝟙 S') hS' hS' hf₁ hf₂ hfl₂ (isQuasiAffineHom_id S') h⟩,
    fun ⟨_, t, _, ht, hts, h⟩ =>
      isRelPerfOverFst_of_faithfullyFlat_baseChangeKernel h08F4 h08F5 hex hsupp hempty f₁ f₂ t ht
          hts hK h⟩

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm
  hN in
/-- **Theorem 6.16, (1) ⇔ (6), over `Y₂`**, without Proposition 6.2: as
`isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel`, for `f₁` proper and flat and `f₂`
proper. -/
theorem isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc _ K) :
    IsRelPerfOverSnd f₁ f₂ K ↔
      ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
        IsSurjective B S hS t.hom ∧
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
  ⟨fun h => ⟨S', 𝟙 S', hS', isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _),
      Conservative.isSurjective_id S',
      isRelPerfOverSnd_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B h073B2 hsrc
        h44 htor hsymm hN f₁ f₂ (𝟙 S') hS' hS' hf₁ hfl₁ hf₂ (isQuasiAffineHom_id S') h⟩,
    fun ⟨_, t, _, ht, hts, h⟩ =>
      isRelPerfOverSnd_of_faithfullyFlat_baseChangeKernel h08F4 h08F5 hex hsupp hempty f₁ f₂ t ht
          hts hK h⟩

/-! ### The equivalence of the six conditions -/

variable (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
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
/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), over
`Y₁`, from Proposition 6.2 (`h62`, proved; used only for (5) ⇒ (1); `h44`, `h312`, `h312c` are
proved in `SpacesVerified`).  Let `S'` be a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper,
`f₂ : Y₂ ⟶ S'` proper and flat and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The six conditions of the
theorem for `Y₁` are equivalent (module docstring, in GL26's order).  As stated in GL26. -/
theorem isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae (hS' : IsNoetherianSpace hZ S') (hf₁ :
    IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] := by
  tfae_have 1 → 2 := fun h =>
    (isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres hZ h08F4 h08F5 h08FA h08FAb h08IR
        h08IN h073B h073B2 hsrc h44 htor hsymm hN
      hqs f₁ f₂ hS' hf₁ hf₂ hfl₂ h).1
  tfae_have 2 → 3 := fun h x =>
    h _ x.hom (isNoetherianSpace_space hqs hZ x)
      (Points.Representative.isQuasiAffineHom_hom hS'.2.1 x)
  tfae_have 3 → 4 := fun h _ _ x _ => h x
  tfae_have 4 → 5 := fun h p hp => (exists_represents p).imp fun x hx => ⟨hx, h p hp x hx⟩
  tfae_have 5 → 1 := isRelPerfOverFst_of_closedFibres h312 h312c h62 h08IK h08GK hps hft hpct h08FA
      h08F5 h08FAb hPq
    h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs f₁ f₂ hS' hf₁ hf₂ hfl₂ hK
  tfae_have 1 ↔ 6 :=
    isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel hZ h08F4 h08F5 hex hsupp hempty
        h08FA h08FAb h08IR h08IN h073B
      h073B2 hsrc h44 htor hsymm hN f₁ f₂ hS' hf₁ hf₂ hfl₂ hK.1.2
  tfae_finish

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN
  hqs h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt hLEt hF hpp h08H4 in
/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), over
`Y₂`, from Proposition 6.2 (`h62`, proved; used only for (5) ⇒ (1)).  Let `S'` be a Noetherian
algebraic space, `f₁ : Y₁ ⟶ S'` proper and flat, `f₂ : Y₂ ⟶ S'` proper and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The six conditions of the theorem for `Y₂` are equivalent.  As
stated in GL26. -/
theorem isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae (hS' : IsNoetherianSpace hZ S') (hf₁ :
    IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] := by
  tfae_have 1 → 2 := fun h =>
    (isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres hZ h08F4 h08F5 h08FA h08FAb h08IR
        h08IN h073B h073B2 hsrc h44 htor hsymm hN
      hqs f₁ f₂ hS' hf₁ hfl₁ hf₂ h).1
  tfae_have 2 → 3 := fun h x =>
    h _ x.hom (isNoetherianSpace_space hqs hZ x)
      (Points.Representative.isQuasiAffineHom_hom hS'.2.1 x)
  tfae_have 3 → 4 := fun h _ _ x _ => h x
  tfae_have 4 → 5 := fun h p hp => (exists_represents p).imp fun x hx => ⟨hx, h p hp x hx⟩
  tfae_have 5 → 1 := isRelPerfOverSnd_of_closedFibres h312 h312c h62 h08IK h08GK hps hft hpct h08FA
      h08F5 h08FAb hPq
    h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs f₁ f₂ hS' hf₁ hfl₁ hf₂ hK
  tfae_have 1 ↔ 6 :=
    isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel hZ h08F4 h08F5 hex hsupp hempty
        h08FA h08FAb h08IR h08IN h073B
      h073B2 hsrc h44 htor hsymm hN f₁ f₂ hS' hf₁ hfl₁ hf₂ hK.1.2
  tfae_finish

end Theorem

end RelativeFM.Spaces.Dbcoh
