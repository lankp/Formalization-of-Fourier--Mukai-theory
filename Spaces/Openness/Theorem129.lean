/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Openness.Corollary124
import Spaces.Locus.Proposition128
import Spaces.Openness.Remark27

/-!
# GL26 Theorem 12.9 and Theorem 1.2: the Fourier–Mukai locus

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.2
(`sec:fm_loci_dbcoh`), over algebraic spaces.

**Theorem 12.9** (`thm:fm_locus_weak_approx`).  Consider proper flat morphisms `f₁ : Y₁ ⟶ S`
and `f₂ : Y₂ ⟶ S` of Noetherian algebraic spaces.  Let `E ∈ D^b_coh(Y₁ ×_S Y₂)`.  Then
(1) `FM(E)` is an open subset of `|S|`; (2) `FM(E)` commutes with arbitrary base change: for every
morphism `t : T ⟶ S` of algebraic spaces, `|t|⁻¹(FM(E)) = FM(L(t')^*E)`.

**Theorem 1.2** (`thm:fm_locus`): (1) and (2), and the same for `fm(E)` when `E` is relatively
perfect over each `Y_i`.

## What is proved

* `isRelPerf_fibre_of_isEquivalenceOn`: at a point of `FM(E)` the fibre kernel is relatively
  perfect over both factors (Remark 2.7 for `D_qc`, `isRelPerfOver_of_isEquivalenceOn_dqc`, on the
  fibre).
* `exists_isOpen_isRelPerf_baseChangeKernel`: there is an open `U ⊆ |S|` containing `FM(E)` such
  that, for the open subspace `j : U ⟶ S`, `E_j = L(j')^*E` is relatively perfect over each
  `Y_i ×_S U` (Proposition 12.8 and Theorem 6.16).
* `isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq` (Theorem 12.9 as stated),
  and `isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase :
  Statements.FMLocusIsOpenAndBaseChangeStatement`, from the statements of Lemma 12.2 and Theorem
  12.3 (and the premises of Proposition 12.8, of Theorem 6.16 and of
  `isRelPerfOver_of_isEquivalenceOn_dqc`: Corollary 1.4, Lemma 6.1).
* `isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq :
  Statements.FMLociIsOpenAndBaseChangeStatement`, from the statements of Theorem 12.9,
  Theorem 12.3 and Corollary 12.4.

## Proof (GL26's)

`U = U₁ ∩ U₂`, the relatively perfect loci of Proposition 12.8
(`Locus.isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd`), is
open; `FM(E) ⊆ U` by Remark 2.7 (the case of `D_qc`, `Spaces/Openness/Remark27.lean`); `E_j` is
relatively perfect over each `Y_i ×_S U` by Theorem 6.16, (3) ⇒ (1), on the Noetherian algebraic
space `U`, the fibre of `E_j` at `a : Spec k ⟶ U` being the fibre of `E` at `j ∘ a`
(`isRelPerfOverFst_baseChangeKernel_comp`).  A representative of a point of `U` factors through
`j` (`exists_representative_openSubspace`), and the fibre transforms of `E_j` at `a` and of `E`
at `j ∘ a` agree (`mem_locus_baseChangeKernel_iff`).  Hence `FM(E) = |j|(FM(E_j))`, which is open
by Theorem 12.3 on `U`, `|j|` being open.

For (2): `FM(L(t')^*E) ⊆ |t|⁻¹(FM(E))` holds for every kernel (`FMLocus_baseChangeKernel_subset`);
conversely, for `q ∈ |T|` with `t(q) ∈ FM(E) ⊆ U` and a representative `z` of `q`, `t ∘ z`
factors as `j ∘ a`, and Lemma 12.2 applied to `E_j` on `U` (`|j|` is injective) shows that the
fibre transform of `E_j` at `a`, which is that of `L(t')^*E` at `z`, is an equivalence.  The same
argument shows that whether the fibre transform of `E` at a representative of a point is an
equivalence does not depend on the representative.

The hypotheses "`Y₁`, `Y₂` Noetherian" of the statement follow from `S` Noetherian and `f_i`
proper.

## Non-vacuity

`Spaces/Openness/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect
open RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness RelativeFM.Spaces.Dbcoh
open RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported RelativeFM.Spaces.Locus

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A representative `x : Spec k ⟶ X` of a point of an open subset `W ⊆ |X|` factors through
the open subspace with point set `W` (Stacks 03BZ). -/
theorem exists_representative_openSubspace {X : AlgebraicSpaces B S hS} (W : Set (Pts X))
    (hW : IsOpen W) (x : Representative X) (hx : x.point ∈ W) :
    ∃ z : Representative (openSubspace W hW),
      Points.ofHom (z.hom ≫ openSubspaceι W hW) = x := by
  have hr : Set.range (ptsMap x.hom) ⊆ W := by
    rintro _ ⟨a, rfl⟩
    have h := (Points.range_ptsMap x.hom).subset ⟨a, rfl⟩
    rw [Points.ofHom_hom x] at h
    exact Set.mem_singleton_iff.1 h ▸ hx
  have h : (Points.ofHom (openSubspaceLift W hW x.hom hr)).hom ≫ openSubspaceι W hW = x.hom :=
    (congrArg (fun m => m ≫ openSubspaceι W hW) (Points.hom_ofHom _)).trans
      (openSubspaceLift_ι W hW x.hom hr)
  exact ⟨Points.ofHom (openSubspaceLift W hW x.hom hr),
    (congrArg (fun m => Points.ofHom m) h).trans (Points.ofHom_hom x)⟩

section Theorem

variable (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h312c : PerfOfFibreBoundedSomeClosedStatement B S hS)
  (h62 : IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h67 : PerfectLocusIsOpenStatement B S hS)
  (h32 : Conservative.QuasiAffinePushConservativeStatement B S hS)
  (h08IK : Tag08IKInput B S hS) (h08GK : Tag08GKInput B S hS)
  (hps : ProperFiniteTypeSupportInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hpct : PerfectTensorPseudoCoherentInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hF : BaseChange.FlatBaseChangeInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u}))
  (h54 : BoxGeneration.BoxObjIsCompactGeneratorQcStatement (B := B) (S := S) (hS := hS) hZ)
  (hN : ProperNoetherianInput B S hS) (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hqcO : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (h06 : Tag06UQInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsuppT : SupportTriangulatedInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  (h09JB : QuasiPerfect.Tag09JBInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h44 : QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (htor : Mates.TorIndependentOfFlatInput B S hS)
  (hsymm : Mates.TorIndependentSymmInput B S hS)
  (h14 : RelativelyPerfectIffPreservesStatement B S hS)
  (h61 : ExistsIsGEIffHomShiftEqZeroStatement B S hS)
  (hpush : ProperPushforwardMinusCohInput B S hS)
  (h08IKl : LP26.Tag08IKInput B S hS) (h08HP : LP26.Tag08HPInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS)
  (hle : TensorIsLEInput B S hS)
  (h122 : FibreRepresentativeIndependenceStatement B S hS) (h123 : FMLociIsOpenStatement B S hS)
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h08IK hpct h08F4 h08FA h08F5 hPq hO hGEt hLEt h08H4 hZ hN hqs hqcO h06 h09M8 h073B hsuppT
  h0AEC h0AED h14 h61 hpush h08IKl h08HP hiso hle in
/-- **At a point of `FM(E)` the fibre kernel is relatively perfect over both factors** (GL26's
proof of Theorem 12.9, `thm:fm_locus_weak_approx`: "by Remark 2.7 we have `E_p` is relatively
perfect over each `Y_i^p`"): for `f_i` proper, `E ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and
`x : Spec k ⟶ S'`, if the fibre transform of `E` at `x` is an equivalence on `D_qc`, then
`L(x')^*E` is relatively perfect over each `Y_i ×_{S'} Spec k`. -/
theorem isRelPerf_fibre_of_isEquivalenceOn (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hEq : Dqc _ E) (hEpc : IsPseudoCoherent _ E)
    (x : Representative S')
    (h : IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom E)) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom E) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom E) := by
  have hk := isNoetherianSpace_space hqs hZ x
  have hA₁ := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ x.hom) hk
    (isProperHom_snd hf₁)
  have hW := isNoetherianSpace_of_isProperHom hN hZ
    (pullback.fst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)) hA₁
    (isProperHom_fst (isProperHom_snd hf₂))
  exact isRelPerfOver_of_isEquivalenceOn_dqc h14 h61 hpush h06 h09M8 hsuppT h0AEC h0AED h08F4 h08F5
      h08FA h08H4 h08IKl
    h08IK hPq h08HP h073B hqcO hiso hle hpct hN hGEt hLEt hO hZ (pullback.snd f₁ x.hom)
    (pullback.snd f₂ x.hom) hk (isProperHom_snd hf₁) (isProperHom_snd hf₂)
    (dminusCoh_of_isPseudoCoherent h08IK hZ hW (h08F4 _ E hEq) (h08H4 _ E hEpc)) h

/-- The cube map `Y₁ ×_{S'} Y₂ ×_{S'} T ⟶ Y₁ ×_{S'} Y₂` of a flat `t : T ⟶ S'` is flat. -/
theorem isFlatHom_cubeMap {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (ht : IsFlatHom t) :
    IsFlatHom (cubeMap f₁ f₂ t) :=
  Kernels.isFlat_of_isPullback' (isPullback_cubeMap_fst f₁ f₂ t).flip
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t).flip ht)

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD h54 h09JB hsupp hempty h08IR hsrc h44 htor hsymm h14 h61
  hpush h08IKl h08HP hiso hle in
/-- **The open neighbourhood of `FM(E)` on which `E` is relatively perfect** (GL26's proof of
Theorem 12.9, `thm:fm_locus_weak_approx`): let `f_i : Y_i ⟶ S'` be proper flat with `S'` Noetherian
and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  There is an open `U ⊆ |S'|` with `FM(E) ⊆ U` such that, for the
open subspace `j : U ⟶ S'`, `L(j')^*E` is relatively perfect over each `Y_i ×_{S'} U`.
`U = U₁ ∩ U₂` (Proposition 12.8); Remark 2.7 (`isRelPerfOver_of_isEquivalenceOn_dqc`); Theorem 6.16,
(3) ⇒ (1). -/
theorem exists_isOpen_isRelPerf_baseChangeKernel (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) :
    ∃ (W : Set (Pts S')) (hW : IsOpen W), FMLocus f₁ f₂ E ⊆ W ∧
      IsRelPerfOverFst (pullback.snd f₁ (openSubspaceι W hW))
          (pullback.snd f₂ (openSubspaceι W hW))
          (baseChangeKernel f₁ f₂ (openSubspaceι W hW) E) ∧
        IsRelPerfOverSnd (pullback.snd f₁ (openSubspaceι W hW))
          (pullback.snd f₂ (openSubspaceι W hW))
          (baseChangeKernel f₁ f₂ (openSubspaceι W hW) E) := by
  obtain ⟨hU₁, hU₂⟩ := isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd (h312c := h312c) (h62 :=
      h62) (h67 := h67) (h32 := h32)
      (h08IK := h08IK) (h08GK := h08GK) (hps := hps) (hft := hft) (hpct := hpct) (h08F4 := h08F4)
      (h08FA := h08FA) (h08F5 := h08F5) (hPq := hPq) (hO := hO) (hGEt := hGEt) (hLEt := hLEt)
      (hF := hF) (hpp := hpp) (h08H4 := h08H4) (hZ := hZ) (h54 := h54) (hN := hN) (hqs := hqs)
      (hex := hex) (hqcO := hqcO) (h06 := h06) (h09M8 := h09M8) (h073B := h073B)
      (h073B2 := h073B2) (hsuppT := hsuppT) (h08F3 := h08F3) (h0AEC := h0AEC) (h0AED := h0AED)
      (h0GFD := h0GFD) (h09JB := h09JB) f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE
  have hW : IsOpen (relPerfLocusFst f₁ f₂ E ∩ relPerfLocusSnd f₁ f₂ E) := hU₁.inter hU₂
  have hj := isNoetherianSpace_openSubspace _ hW hqcO hZ hS'
  have hEj : DbCoh _ (baseChangeKernel f₁ f₂ (openSubspaceι _ hW) E) :=
    ⟨dbqc_pull_of_isFlat h08F4 hex _
        (isFlatHom_cubeMap f₁ f₂ _ (isFlatHom_openSubspaceι _ hW)) hE.1,
      h08H4 _ _ hE.2⟩
  have hmem : ∀ x' : Representative (openSubspace _ hW),
      ptsMap (openSubspaceι _ hW) x'.point ∈
        relPerfLocusFst f₁ f₂ E ∩ relPerfLocusSnd f₁ f₂ E :=
    fun x' => (range_ptsMap_openSubspaceι _ hW).subset ⟨x'.point, rfl⟩
  refine ⟨_, hW, ?_, ?_, ?_⟩
  · rintro p ⟨x, hx, hxE⟩
    obtain ⟨h1, h2⟩ := isRelPerf_fibre_of_isEquivalenceOn h08IK hpct h08F4 h08FA h08F5 hPq hO hGEt
      hLEt h08H4 hZ hN hqs hqcO h06 h09M8 h073B hsuppT h0AEC h0AED h14 h61 hpush h08IKl h08HP
      hiso hle f₁ f₂
      hf₁ hf₂ hE.1.2 hE.2 x hxE
    exact ⟨⟨x, hx, h1⟩, ⟨x, hx, h2⟩⟩
  · refine ((isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae hZ h08F4 h08F5 hex hsupp hempty
      h08FA h08FAb h08IR h08IN h073B h073B2
      hsrc h44 htor hsymm hN hqs _ _ h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE
      hGEt hLEt hF hpp h08H4 hj (isProperHom_snd hf₁) (isProperHom_snd hf₂)
      (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ _) hfl₂) hEj).out 3 1).1
      fun x' => ?_
    refine isRelPerfOverFst_baseChangeKernel_comp f₁ f₂ _ x'.hom h08F4 h08F5 hex hsupp hempty ?_
    have h := (relPerfLocusFst_eq_forall (h312c := h312c) (h62 := h62) (h67 := h67) (h32 := h32)
      (h08IK := h08IK) (h08GK := h08GK) (hps := hps) (hft := hft) (hpct := hpct) (h08F4 := h08F4)
      (h08FA := h08FA) (h08F5 := h08F5) (hPq := hPq) (hO := hO) (hGEt := hGEt) (hLEt := hLEt)
      (hF := hF) (hpp := hpp) (h08H4 := h08H4) (hZ := hZ) (h54 := h54) (hN := hN) (hqs := hqs)
      (hex := hex) (hqcO := hqcO) (h06 := h06) (h09M8 := h09M8) (h073B := h073B)
      (h073B2 := h073B2) (hsuppT := hsuppT) (h08F3 := h08F3) (h0AEC := h0AEC) (h0AED := h0AED)
      (h0GFD := h0GFD) (h09JB := h09JB) f₁ f₂ hS' hf₁ hf₂ hfl₂ hE).subset
      (hmem x').1
    exact (isRelPerfOver_baseChangeKernel_congr f₁ f₂ (Points.hom_ofHom _) E).1.1
      (h (Points.ofHom (x'.hom ≫ openSubspaceι _ hW)) (point_ofHom_comp x' _))
  · refine ((isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae hZ h08F4 h08F5 hex hsupp hempty
      h08FA h08FAb h08IR h08IN h073B h073B2
      hsrc h44 htor hsymm hN hqs _ _ h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE
      hGEt hLEt hF hpp h08H4 hj (isProperHom_snd hf₁)
      (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ _) hfl₁)
      (isProperHom_snd hf₂) hEj).out 3 1).1 fun x' => ?_
    refine isRelPerfOverSnd_baseChangeKernel_comp f₁ f₂ _ x'.hom h08F4 h08F5 hex hsupp hempty ?_
    have h := (relPerfLocusSnd_eq_forall (h312c := h312c) (h62 := h62) (h67 := h67) (h32 := h32)
      (h08IK := h08IK) (h08GK := h08GK) (hps := hps) (hft := hft) (hpct := hpct) (h08F4 := h08F4)
      (h08FA := h08FA) (h08F5 := h08F5) (hPq := hPq) (hO := hO) (hGEt := hGEt) (hLEt := hLEt)
      (hF := hF) (hpp := hpp) (h08H4 := h08H4) (hZ := hZ) (h54 := h54) (hN := hN) (hqs := hqs)
      (hex := hex) (hqcO := hqcO) (h06 := h06) (h09M8 := h09M8) (h073B := h073B)
      (h073B2 := h073B2) (hsuppT := hsuppT) (h08F3 := h08F3) (h0AEC := h0AEC) (h0AED := h0AED)
      (h0GFD := h0GFD) (h09JB := h09JB) f₁ f₂ hS' hf₁ hfl₁ hf₂ hE).subset
      (hmem x').2
    exact (isRelPerfOver_baseChangeKernel_congr f₁ f₂ (Points.hom_ofHom _) E).2.1
      (h (Points.ofHom (x'.hom ≫ openSubspaceι _ hW)) (point_ofHom_comp x' _))

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD h54 h09JB hsupp hempty h08IR hsrc h44 htor hsymm h14 h61
  hpush h08IKl h08HP hiso hle h122 h123 in
/-- **Theorem 12.9** (`thm:fm_locus_weak_approx`), from the statements of Lemma 12.2 (`h122`) and
Theorem 12.3 (`h123`), with Remark 2.7 in the case of `D_qc`
(`isRelPerfOver_of_isEquivalenceOn_dqc`, from Corollary 1.4, `h14`, and Lemma 6.1, `h61`): let
`f_i : Y_i ⟶ S'` be proper flat morphisms with `S'` Noetherian and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.
Then (1) `FM(E)` is open in `|S'|`; (2) `|t|⁻¹(FM(E)) = FM(L(t')^*E)` for every morphism
`t : T ⟶ S'`; and whether the fibre transform of `E` at a representative of a point is an
equivalence does not depend on the representative.  `T` is any algebraic space (module docstring).
-/
theorem isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq (hS' :
    IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) :
    IsOpen (FMLocus f₁ f₂ E) ∧
      (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
        ptsMap t ⁻¹' FMLocus f₁ f₂ E =
          FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t E)) ∧
      ∀ x y : Representative S', x.point = y.point →
        IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom E) →
        IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ y.hom E) := by
  obtain ⟨W, hW, hsub, hr1, hr2⟩ := exists_isOpen_isRelPerf_baseChangeKernel h312 h312c h62 h67
    h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp
    h08H4 hZ h54 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED h0GFD h09JB hsupp
    hempty h08IR hsrc h44 htor hsymm h14 h61 hpush h08IKl h08HP hiso hle f₁ f₂ hS' hf₁ hfl₁
    hf₂ hfl₂ hE
  have hj := isNoetherianSpace_openSubspace W hW hqcO hZ hS'
  have hg₁ : IsProperHom (pullback.snd f₁ (openSubspaceι W hW)) := isProperHom_snd hf₁
  have hg₂ : IsProperHom (pullback.snd f₂ (openSubspaceι W hW)) := isProperHom_snd hf₂
  have hgfl₁ : IsFlatHom (pullback.snd f₁ (openSubspaceι W hW)) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ _) hfl₁
  have hgfl₂ : IsFlatHom (pullback.snd f₂ (openSubspaceι W hW)) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ _) hfl₂
  have hEj : DbCoh _ (baseChangeKernel f₁ f₂ (openSubspaceι W hW) E) :=
    ⟨dbqc_pull_of_isFlat h08F4 hex _
        (isFlatHom_cubeMap f₁ f₂ _ (isFlatHom_openSubspaceι W hW)) hE.1,
      h08H4 _ _ hE.2⟩
  -- the fibre of `E_j` at `z` is the fibre of `E` at `j ∘ z`
  have key : ∀ z : Representative (openSubspace W hW),
      IsEquivalenceOn (Dqc _) (Dqc _)
          (fibreTransform (pullback.snd f₁ (openSubspaceι W hW))
            (pullback.snd f₂ (openSubspaceι W hW)) z.hom
            (baseChangeKernel f₁ f₂ (openSubspaceι W hW) E)) ↔
        IsEquivalenceOn (Dqc _) (Dqc _)
          (fibreTransform f₁ f₂ (Points.ofHom (z.hom ≫ openSubspaceι W hW)).hom E) :=
    fun z => mem_locus_baseChangeKernel_iff h08F4 f₁ f₂ (openSubspaceι W hW) true E z
  -- independence of the representative
  have indep : ∀ x y : Representative S', x.point = y.point →
      IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom E) →
      IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ y.hom E) := by
    intro x y hxy hx
    have hxW : x.point ∈ W := hsub ⟨x, rfl, hx⟩
    obtain ⟨zx, rfl⟩ := exists_representative_openSubspace W hW x hxW
    obtain ⟨zy, rfl⟩ := exists_representative_openSubspace W hW y (hxy ▸ hxW)
    have hz : zx.point = zy.point :=
      (isOpenEmbedding_ptsMap_openSubspaceι W hW).injective
        ((point_ofHom_comp zx _).symm.trans (hxy.trans (point_ofHom_comp zy _)))
    exact (key zy).1 ((h122 hZ _ _ hj hg₁ hgfl₁ hg₂ hgfl₂ _ hEj.1.2 hEj.2 hr1 hr2 true zx zy
      hz).1 ((key zx).2 hx))
  refine ⟨?_, fun T t => Set.Subset.antisymm ?_
    (FMLocus_baseChangeKernel_subset h08F4 f₁ f₂ t E), indep⟩
  · have himg : FMLocus f₁ f₂ E = ptsMap (openSubspaceι W hW) ''
        FMLocus (pullback.snd f₁ (openSubspaceι W hW)) (pullback.snd f₂ (openSubspaceι W hW))
          (baseChangeKernel f₁ f₂ (openSubspaceι W hW) E) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro p ⟨x, hx, hxE⟩
        obtain ⟨z, rfl⟩ := exists_representative_openSubspace W hW x (hsub ⟨x, rfl, hxE⟩)
        exact ⟨z.point, ⟨z, rfl, (key z).2 hxE⟩, (point_ofHom_comp z _).symm.trans hx⟩
      · rintro _ ⟨q, hq, rfl⟩
        exact FMLocus_baseChangeKernel_subset h08F4 f₁ f₂ (openSubspaceι W hW) E hq
    rw [himg]
    exact (isOpenEmbedding_ptsMap_openSubspaceι W hW).isOpenMap _
      (h123 hZ _ _ hj hg₁ hgfl₁ hg₂ hgfl₂ _ hEj.1.2 hEj.2 hr1 hr2).1
  · rintro q ⟨x, hx, hxE⟩
    obtain ⟨z, hz⟩ := Perfectness.exists_represents q
    refine ⟨z, hz, (mem_locus_baseChangeKernel_iff h08F4 f₁ f₂ t true E z).2
      (indep x _ ?_ hxE)⟩
    exact hx.trans ((congrArg (ptsMap t) hz).symm.trans (point_ofHom_comp z t).symm)

end Theorem

/-! ### The statements of `Spaces/Statements/Main.lean` -/

section Statement

variable (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h312c : PerfOfFibreBoundedSomeClosedStatement B S hS)
  (h62 : IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h67 : PerfectLocusIsOpenStatement B S hS)
  (h32 : Conservative.QuasiAffinePushConservativeStatement B S hS)
  (h08IK : Tag08IKInput B S hS) (h08GK : Tag08GKInput B S hS)
  (hps : ProperFiniteTypeSupportInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hpct : PerfectTensorPseudoCoherentInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hF : BaseChange.FlatBaseChangeInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hN : ProperNoetherianInput B S hS) (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hqcO : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (h06 : Tag06UQInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsuppT : SupportTriangulatedInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  (h09JB : QuasiPerfect.Tag09JBInput B S hS)
  (h54 : ∀ hZ, BoxGeneration.BoxObjIsCompactGeneratorQcStatement (B := B) (S := S) (hS := hS) hZ)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h44 : ∀ hZ, QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (htor : Mates.TorIndependentOfFlatInput B S hS)
  (hsymm : Mates.TorIndependentSymmInput B S hS)
  (h14 : RelativelyPerfectIffPreservesStatement B S hS)
  (h61 : ExistsIsGEIffHomShiftEqZeroStatement B S hS)
  (hpush : ProperPushforwardMinusCohInput B S hS)
  (h08IKl : LP26.Tag08IKInput B S hS) (h08HP : LP26.Tag08HPInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS)
  (hle : TensorIsLEInput B S hS)

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD h54 h09JB hsupp hempty h08IR hsrc h44 htor hsymm h14 h61 hpush h08IKl h08HP hiso hle in
/-- **Theorem 12.9** (`thm:fm_locus_weak_approx`), as stated in `Spaces/Statements/Main.lean`, from
the statements of Lemma 12.2 (`h122`) and Theorem 12.3 (`h123`): for proper flat morphisms
`f_i : Y_i ⟶ S'` of Noetherian algebraic spaces and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, `FM(E)` is open in
`|S'|` and commutes with arbitrary Noetherian base change.  The other premises are those of
Proposition 12.8 (`Locus.isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd`), of Theorem 6.16
(`Dbcoh.isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`,
`Dbcoh.isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae`) and of Remark 2.7 for `D_qc`
(`isRelPerfOver_of_isEquivalenceOn_dqc`: Corollary 1.4, `h14`, and Lemma 6.1, `h61`). -/
theorem isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase (h122 :
    FibreRepresentativeIndependenceStatement B S hS)
    (h123 : FMLociIsOpenStatement B S hS) : FMLocusIsOpenAndBaseChangeStatement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' _ _ hf₁ hfl₁ hf₂ hfl₂ _ hE =>
    have h := isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq h312 h312c h62
        h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5
      h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ (h54 hZ) hN hqs hex hqcO h06 h09M8
      h073B h073B2 hsuppT h08F3 h0AEC h0AED h0GFD h09JB hsupp hempty h08IR hsrc (h44 hZ) htor
      hsymm h14
      h61 hpush h08IKl h08HP hiso hle h122 h123 f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE
    ⟨h.1, fun T t => h.2.1 T t⟩

end Statement

/-- **Theorem 1.2** (`thm:fm_locus`), as stated in `Spaces/Statements/Main.lean`, from the
statements of Theorem 12.9 (`h129`), Theorem 12.3 (`h123`) and Corollary 12.4 (`h124`): for proper
flat morphisms `f_i : Y_i ⟶ S'` of Noetherian algebraic spaces and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`,
`FM(K)` is open in `|S'|` and commutes with arbitrary base change; if `K` is relatively perfect
over each `Y_i`, the same holds for `fm(K)`.  GL26's proof. -/
theorem isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq (h129 :
    FMLocusIsOpenAndBaseChangeStatement B S hS)
    (h123 : FMLociIsOpenStatement B S hS) (h124 : FMLociBaseChangeStatement B S hS) :
    FMLociIsOpenAndBaseChangeStatement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hY₁ hY₂ hf₁ hfl₁ hf₂ hfl₂ K hK =>
    ⟨h129 hZ f₁ f₂ hS' hY₁ hY₂ hf₁ hfl₁ hf₂ hfl₂ K hK, fun h1 h2 =>
      ⟨(h123 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK.1.2 hK.2 h1 h2).2, fun _ t =>
        (h124 hZ f₁ f₂ t hS' hf₁ hfl₁ hf₂ hfl₂ K hK.1.2 hK.2 h1 h2).1⟩⟩

end RelativeFM.Spaces.Openness
