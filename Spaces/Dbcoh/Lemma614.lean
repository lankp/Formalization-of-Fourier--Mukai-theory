/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.Proposition68
import Spaces.Dbcoh.TorIndependent
import Spaces.RelPerfect.Locality
import Spaces.Properness.Proposition62
import Spaces.QuasiPerfectRest.Preservation
import Spaces.Mates.Inputs

/-!
# GL26 Lemma 6.14: base change of a relatively perfect kernel along a quasi-affine morphism

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Lemma 6.14** (`lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine`): in Setup 2.20
(`setup:fm_cube_pullback`: `t : T ⟶ S` a morphism of Noetherian algebraic spaces,
`f_i : Y_i ⟶ S` proper and flat) with `t` quasi-affine, let `K ∈ D^-_coh(Y₁ ×_S Y₂)`.  If `K` is
relatively perfect over `Y₁` (resp. over `Y₂`), then `Φ_{L(t')^*K}` restricts to an exact functor
on `D^b_coh` (resp. on `Perf`).

## What is proved

* `isRelativelyPerfect_pull_of_torIndependent`,
  `isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom`: **GL26 Proposition 4.5**
  (`prop:relative_perfect_smooth_locality_ascent`) **for a tor-independent square, without flatness
  of `s`**: for a cartesian square `s' : W ⟶ Y`, `f' : W ⟶ U` over `f : Y ⟶ X`, `s : U ⟶ X` of
  quasi-compact quasi-separated spaces with `s` quasi-affine and `s`, `f` Tor independent, if `E` is
  `f`-perfect then `L(s')^*E` is `f'`-perfect.  GL26's proof of Proposition 4.5 uses flatness of `s`
  only for the base change `Lf^*Rs_* ≅ R(s')_*L(f')^*`, which holds for a tor-independent square
  (Stacks 08IR).
* `isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`: in Setup 2.20 with
  `t` quasi-affine, if `K` is relatively perfect over `Y_i` then `L(t')^*K` is relatively perfect
  over `Y_i ×_S T`.  This is the implication (1) ⇒ (2) of GL26 Theorem 6.16
  (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), for every
  `K ∈ D_qc(Y₁ ×_S Y₂)`.
* `fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom`: **Lemma 6.14**, as stated.

## Proof (GL26's)

1. the face of the cube over `Y_i` is cartesian (`isPullback_cubeMap_fst`,
   `isPullback_cubeMap_snd`) and tor-independent, the projection `Y₁ ×_S Y₂ ⟶ Y_i` being flat
   (base change of the flat `f_j`); `t_i` is quasi-affine (base change of `t`, Stacks 03WO); so
   `L(t')^*K` is relatively perfect over `Y_i ×_S T` by Proposition 4.5 for a tor-independent
   square;
2. over `Y₁`: `Φ_{L(t')^*K}(D^b_coh) ⊆ D^b_coh` by GL26 Proposition 6.8, (1) ⇒ (2)
   (`transformOver_preserves_dbCoh_of_isRelativelyPerfect`, proved), `L(t')^*K` being
   pseudo-coherent (Stacks 08H4);
3. over `Y₂`: `L(t')^*K` is `q₂`-quasi-perfect by GL26 Lemma 5.7
   (`Properness.isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded`), so
   `Φ_{L(t')^*K}(Perf) ⊆ Perf` by GL26 Proposition 5.6, (1) ⇒ (2)
   (`QuasiPerfectRest.perf_transformOver_obj_of_isQuasiPerfect_snd`).

"Restricts to an exact functor on `D^b_coh`" is `Φ(D^b_coh) ⊆ D^b_coh`, as in
`IsRelativelyPerfectFstIffPreservesDbCohStatement` (the transform is a triangulated functor).

## Hypotheses

* `h44 : RelPerfect.QuasiAffinePushReflectsBoundedStatement` (GL26 Lemma 4.4 for quasi-affine
  morphisms) and `h312 : Properness.PerfOfTensorPointBoundedStatement` (GL26 Proposition 3.12, (3) ⇒
  (1)) are proved in `SpacesVerified`; in `Spaces` they are hypotheses.
* Over `Y₁` only `f₂` flat is used, over `Y₂` only `f₁` flat;
  `fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom` is stated in Setup 2.20.
* AxiomMath inputs: those of `RelPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom`, with Stacks
  08IR in general (`Mates.Tag08IRInput`) in place of flat base change,
  `Mates.TorIndependentOfFlatInput`, `Mates.TorIndependentSymmInput`; those of
  `transformOver_preserves_dbCoh_of_isRelativelyPerfect` and of Lemma 5.7.

## Non-vacuity

`Spaces/Dbcoh/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Proposition 4.5 for a tor-independent square -/

section Ascent

variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hIN : BaseChange.Tag08INInput B S hS)

include h08F4 h08F5 h08FA h08FAb h08IR hIN in
/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`) **for a tor-independent
square, with the conclusion of Lemma 4.4 for `s'` as hypothesis**: let `s' : W ⟶ Y`, `f' : W ⟶ U`
be the fibered square of `f : Y ⟶ X` and `s : U ⟶ X`, with `s` quasi-compact and quasi-separated,
`X` quasi-compact, and `s`, `f` Tor independent (Stacks 08IP).  If `R(s')_*` reflects boundedness
on `D_qc(W)` and `E` is `f`-perfect, then `L(s')^*E` is `f'`-perfect.

`RelPerfect.isRelativelyPerfect_pull_of_baseChangeIso` (GL26's proof of Proposition 4.5) with Stacks
08IR for the tor-independent square; `RelPerfect.isRelativelyPerfect_pull_of_pushReflectsBounded` is
the case "`s` flat". -/
theorem isRelativelyPerfect_pull_of_torIndependent {Y X U W : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hsqc : IsQuasiCompact B S hS s.hom) (hsqs : IsQuasiSeparated B S hS s.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hTor : TorIndependent U.2 Y.2 X.2 s.hom f.hom)
    (hrefl : PushReflectsBounded s') {E : D B S hS Y} (hE : IsRelativelyPerfect f E) :
    IsRelativelyPerfect f' ((pull s').obj E) :=
  isRelativelyPerfect_pull_of_baseChangeIso h08F4 h08F5 h08FA h08FAb hIN f s sq hsqc hsqs hXqc
    (fun A hA => ⟨@asIso _ _ _ _ _ (h08IR sq.flip hsqc hsqs hTor A hA)⟩) hrefl hE

variable (hZ : B.Contains (⊤_ Scheme.{u})) (h073B : LP26.Tag073BInput B S hS)
  (h073B2 : LP26.Tag073BTwoInput B S hS) (hsrc : LP26.QuasiCompactSourceInput B S hS)

include h08F4 h08F5 h08FA h08FAb h08IR hIN h073B h073B2 hsrc in
/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`) **for a tor-independent
square, from Lemma 4.4** (`RelPerfect.QuasiAffinePushReflectsBoundedStatement`): let `f : Y ⟶ X` be
a morphism of quasi-compact quasi-separated algebraic spaces, `s : U ⟶ X` a quasi-affine morphism
from a quasi-compact quasi-separated algebraic space, Tor independent of `f`, and `s' : W ⟶ Y`,
`f' : W ⟶ U` the fibered square.  If `E` is `f`-perfect, then `L(s')^*E` is `f'`-perfect.

GL26 states Proposition 4.5 for `s` flat (then `s`, `f` are Tor independent); flatness is not
needed (module docstring). -/
theorem isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom
    (h44 : QuasiAffinePushReflectsBoundedStatement B S
    hS hZ)
    {Y X U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ U.1)
    (hTor : TorIndependent U.2 Y.2 X.2 s.hom f.hom) (hsqa : Statements.IsQuasiAffineHom s)
    {E : D B S hS Y} (hE : IsRelativelyPerfect f E) :
    IsRelativelyPerfect f' ((pull s').obj E) := by
  have hsqc := h073B hZ X.2 hXqs hUqc s.hom
  have hsqs := h073B2 hZ U.2 hUqs s.hom
  have sq' := AlgebraicSpaces.isPullback_hom B S hS sq.flip
  have hs'qc : IsQuasiCompact B S hS s'.hom := isQuasiCompact_of_isPullback B S hS sq' hsqc
  have hs'qs : IsQuasiSeparated B S hS s'.hom := isQuasiSeparated_of_isPullback B S hS sq' hsqs
  have hs'qa : Statements.IsQuasiAffineHom s' := IsQuasiAffineHom.of_isPullback sq' hsqa
  exact isRelativelyPerfect_pull_of_torIndependent h08F4 h08F5 h08FA h08FAb h08IR hIN f s sq
    hsqc hsqs hXqc hTor
    (h44 s' ⟨hsrc Y.2 hYqc _ hs'qc,
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ W.2 hYqs hs'qs, hYqs, hs'qc,
      hs'qs⟩ hYqc hs'qa) hE

end Ascent

/-! ### The cube: base change of a relatively perfect kernel along a quasi-affine `t` -/

section Cube

open RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness

variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hIN : BaseChange.Tag08INInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) (h073B : LP26.Tag073BInput B S hS)
  (h073B2 : LP26.Tag073BTwoInput B S hS) (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h44 : QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (htor : Mates.TorIndependentOfFlatInput B S hS) (hsymm : Mates.TorIndependentSymmInput B S hS)
  (hN : ProperNoetherianInput B S hS)
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

include h08F4 h08F5 h08FA h08FAb h08IR hIN h073B h073B2 hsrc h44 htor hsymm hN in
/-- **Quasi-affine base change of relative perfectness, over `Y₁`** (GL26 Theorem 6.16,
`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`, (1) ⇒ (2); the first step of
Lemma 6.14).  Let `t : T ⟶ S'` be a quasi-affine morphism of Noetherian algebraic spaces,
`f₁ : Y₁ ⟶ S'` proper and `f₂ : Y₂ ⟶ S'` proper and flat.  If `K` is relatively perfect over `Y₁`,
then `L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T`.

Proposition 4.5 for the face of the cube over `Y₁`
(`isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom`): `t₁` is quasi-affine and Tor
independent of the flat `p₁ = pullback.fst f₁ f₂`, as in GL26's proofs of Lemma 6.14 and of Theorem
6.16, (1) ⇒ (2); no hypothesis on `K` is needed. -/
theorem isRelPerfOverFst_baseChangeKernel (hS' : IsNoetherianSpace hZ S')
    (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (hfl₂ : IsFlatHom f₂) (ht : IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverFst f₁ f₂ K) :
    IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  have hU := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hfl : IsFlatHom (pullback.fst f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂
  exact isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom h08F4 h08F5 h08FA h08FAb
      h08IR hIN hZ h073B h073B2 hsrc h44
    (pullback.fst f₁ f₂) (pullback.fst f₁ t) (isPullback_cubeMap_fst f₁ f₂ t) hW.1 hW.2.1 hY₁.1
    hY₁.2.1 hU.1 hU.2.1 (hsymm (htor (pullback.fst f₁ f₂) (pullback.fst f₁ t) hfl))
    (IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₁ t).flip) ht) hK

include h08F4 h08F5 h08FA h08FAb h08IR hIN h073B h073B2 hsrc h44 htor hsymm hN in
/-- **Quasi-affine base change of relative perfectness, over `Y₂`**: let `t : T ⟶ S'` be a
quasi-affine morphism of Noetherian algebraic spaces, `f₁ : Y₁ ⟶ S'` proper and flat and
`f₂ : Y₂ ⟶ S'` proper.  If `K` is relatively perfect over `Y₂`, then `L(t')^*K` is relatively
perfect over `Y₂ ×_{S'} T`.  As `isRelPerfOverFst_baseChangeKernel`, for the face of the cube
over `Y₂`. -/
theorem isRelPerfOverSnd_baseChangeKernel (hS' : IsNoetherianSpace hZ S')
    (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (ht : IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverSnd f₁ f₂ K) :
    IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) := by
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hU := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hfl : IsFlatHom (pullback.snd f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁
  exact isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom h08F4 h08F5 h08FA h08FAb
      h08IR hIN hZ h073B h073B2 hsrc h44
    (pullback.snd f₁ f₂) (pullback.fst f₂ t) (isPullback_cubeMap_snd f₁ f₂ t) hW.1 hW.2.1 hY₂.1
    hY₂.2.1 hU.1 hU.2.1 (hsymm (htor (pullback.snd f₁ f₂) (pullback.fst f₂ t) hfl))
    (IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht) hK

/-! ### Lemma 6.14 -/

variable (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : PerfectTensorPseudoCoherentInput B S hS)
  (h08GK : Tag08GKInput B S hS) (hps : ProperFiniteTypeSupportInput B S hS)
  (hft : CoherentFiniteTypeInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)

include h08F4 h08F5 h08FA h08FAb h08IR hIN h073B h073B2 hsrc h44 htor hsymm hN h312 h08H4 h08IK
  h08IKp hPq h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp in
/-- **Lemma 6.14** (`lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine`).  In
Setup 2.20 (`setup:fm_cube_pullback`: `t : T ⟶ S'` a morphism of Noetherian algebraic spaces,
`f_i : Y_i ⟶ S'` proper and flat) with `t` quasi-affine, let `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If `K`
is relatively perfect over `Y₁` (resp. over `Y₂`), then `Φ_{L(t')^*K}` restricts to a functor on
`D^b_coh` (resp. on `Perf`): `Φ_{L(t')^*K}(D^b_coh(Y₁ ×_{S'} T)) ⊆ D^b_coh(Y₂ ×_{S'} T)` (resp.
`Φ_{L(t')^*K}(Perf(Y₁ ×_{S'} T)) ⊆ Perf(Y₂ ×_{S'} T)`).

As stated in GL26, with GL26's proof (module docstring): `L(t')^*K` is relatively perfect over
`Y_i ×_{S'} T` (`isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`), then
Proposition 6.8 (1) ⇒ (2), resp. Lemma 5.7 and Proposition 5.6 (1) ⇒ (2).  `h44` (Lemma 4.4) and
`h312` (Proposition 3.12 (3) ⇒ (1)) are proved in `SpacesVerified`. -/
theorem fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom (hS' : IsNoetherianSpace hZ S')
    (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K) :
    (IsRelPerfOverFst f₁ f₂ K → ∀ A : D B S hS (pullback f₁ t), DbCoh _ A →
        DbCoh (pullback f₂ t) ((fibreTransform f₁ f₂ t K).obj A)) ∧
      (IsRelPerfOverSnd f₁ f₂ K → ∀ A : D B S hS (pullback f₁ t), Perf _ A →
        Perf (pullback f₂ t) ((fibreTransform f₁ f₂ t K).obj A)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  have hKq : Dqc _ K := dqc_of_dminusCoh hK
  have hKpc : IsPseudoCoherent _ K := isPseudoCoherent_of_dminusCoh h08IKp hZ hW hK
  have hK'q : Dqc _ (baseChangeKernel f₁ f₂ t K) := h08F4 _ K hKq
  have hK'pc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ t K) := h08H4 _ K hKpc
  refine ⟨fun h A hA => ?_, fun h A hA => ?_⟩
  · exact transformOver_preserves_dbCoh_of_isRelativelyPerfect h08F4 h08F5 h08H4 h08IK hPq h08HP
      h073B hqcs hiso hle hpt hN
      h08GK hps hft hZ (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
      (isProperHom_snd hf₂) hK'q hK'pc
      (isRelPerfOverFst_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR hIN hZ h073B h073B2 hsrc
        h44 htor hsymm hN f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h)
      A hA
  · have hX := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
    have hp : IsProperHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
      isProperHom_snd (isProperHom_snd hf₁)
    have hY := isNoetherianSpace_of_isProperHom hN hZ _ hX hp
    have hq := isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded h312 h08IKp h08GK
        hps hft hpt h08FA h08F5 h08FAb hPq
      hIN hO hLE hGE hGEt hLEt hZ _ hX hY hp hK'pc
      (isRelPerfOverSnd_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR hIN hZ h073B h073B2 hsrc
        h44 htor hsymm hN f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h)
    exact QuasiPerfectRest.perf_transformOver_obj_of_isQuasiPerfect_snd (pullback.snd f₁ t)
        (pullback.snd f₂ t) hpp hq A hA

end Cube

end RelativeFM.Spaces.Dbcoh
