/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Openness.ConeSupport
import Spaces.DescentAscent.Proposition1011
import Spaces.Locus.CompactGenerator
import Spaces.Elliptic.Coherence
import Spaces.Points.ClosedPoints

/-!
# GL26 Theorem 12.3: openness of the loci `FM(K)` and `fm(K)`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12,
**Theorem 12.3** (`thm:openness_for_equivalence_fullfaithful_dbcoh`): in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, the loci `FM(K)`
and `fm(K)` (Definition 12.1) are open in `|S'|`.

## What is proved

* `fibre_iff_isIso_pull_unit`: for `t : T ⟶ S'` quasi-affine with `T` Noetherian, the adjunction
  `Φ_K ⊣ Φ_{K'}` over `S'` (`DescentAscent.descentAdj`, unit `η`, counit `ε`) and compact
  generators `G_i` of `D_qc(Y_i)`: `Φ_{L(t')^*K}` is fully faithful on `D_qc` iff `Lt₁^*(η_{G₁})`
  is invertible, and an equivalence iff moreover `Lt₂^*(ε_{G₂})` is invertible.
* `isOpen_FMLocus_and_isOpen_fmLocus : Statements.FMLociIsOpenStatement`.

## Proof (GL26's), and the boundedness hypotheses it uses

Let `Φ_K ⊣ Φ_{K'}` be the adjunction of Proposition 9.3 on `D_qc`, `G_i` compact generators of
`D_qc(Y_i)`, `C₁ = cone(η_{G₁})`, `C₂ = cone(ε_{G₂})`.

1. *The cones lie in `D^b_coh`*, which is shown **before** Lemma 2.9 is used: `G_i` is perfect,
   hence in `D^b_coh(Y_i)`; `Φ_K(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` because `K` is relatively perfect over
   `Y₁` (Proposition 6.8, `Dbcoh.transformOver_preserves_dbCoh_of_isRelativelyPerfect`);
   `Φ_{K'}(D^b_coh(Y₂)) ⊆ D^b_coh(Y₁)` is Corollary 9.4 (`h94`); and `D^b_coh` is closed under cones
   (`Dbcoh.dbCoh_obj₃`).
2. *At a representative `t : Spec k ⟶ S'`* (quasi-affine, Stacks 09TF; not flat in general), with
   the adjunction `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` (`DescentAscent.descentAdj'`, unit `η'`, counit
   `ε'`): `Lt_i^*G_i` is a compact generator of `D_qc(Y_i ×_{S'} Spec k)`
   (`Locus.isCompactGeneratorQc_pull`), so by GL26 Lemma 2.5 `Φ_{L(t')^*K}` is fully faithful iff
   `η'_{Lt₁^*G₁}` is invertible, and an equivalence iff moreover `ε'_{Lt₂^*G₂}` is; by
   `eq:ff_descent1`, `eq:ff_descent2` (`DescentAscent.eq_ff_descent`) these are `Lt₁^*(η_{G₁})` and
   `Lt₂^*(ε_{G₂})`, which are invertible iff `Lt₁^*C₁ ≅ 0`, `Lt₂^*C₂ ≅ 0`.
3. Lemma 2.9 for `C_i ∈ D^b_coh(Y_i)` and the closedness of `f_i` give the loci as complements of
   closed sets (`Openness.loci_eq_compl_of_cones`).

No object is pulled back along a non-flat `t` before its boundedness is known: step 2 only pulls
back the triangles defining `C_i`, and Lemma 2.9 is applied to `C_i ∈ D^b_coh(Y_i)` (step 1).
`L(t')^*K` is quasi-perfect over `Y₂ ×_{S'} Spec k` by Proposition 6.2 applied to a
pseudo-coherent object which is relatively perfect over `Y₂ ×_{S'} Spec k`
(`Dbcoh.isRelPerfOverSnd_baseChangeKernel`, `t` quasi-affine).

As in GL26, the arrows are compared (`eq_ff_descent`), step 2 holds for every representative,
and the independence of the representative is that of `Lt_i^*C_i ≅ 0` (`isZero_pull_fst_iff`).

## Assumptions

Premises (GL26 results): `h29` (Lemma 2.9), `h32` (Lemma 3.2), `h44` (Lemma 4.4), `h62`
(Proposition 6.2), `h312` (Proposition 3.12 (3) ⇒ (1)), `h92` (Lemma 9.2), `h94` (Corollary 9.4).
The remaining hypotheses are tagged AxiomMath inputs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Mates RelativeFM.Spaces.QuasiPerfectRest
  RelativeFM.Spaces.DescentAscent RelativeFM.Spaces.BoxGeneration RelativeWeakApprox

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Theorem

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
  (h08IKp : Properness.Tag08IKInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h44 : ∀ hZ, RelPerfect.QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (h92 : BaseChangeAdjoints.RelativeDualBaseChangeStatement h4 hFA h0E55)
  (h312 : Properness.PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h32 : Conservative.QuasiAffinePushConservativeStatement B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : Perfectness.AffinePushforwardLEInput B S hS) (hGE : Perfectness.PushforwardGEInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS) (hLEt : Perfectness.PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

set_option maxHeartbeats 1600000 in
-- the adjunctions of Proposition 9.3 on the cube of Setup 2.20 are large terms
set_option maxRecDepth 8000 in
set_option synthInstance.maxHeartbeats 400000 in
include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS h08IKp h08H4 h62 h44 h92 h312 h32 hpt h08GK hps hft
  hO hLE hGE hGEt hLEt hpp in
/-- **The fibre transform at a quasi-affine `t`, through the unit and counit over `S'`** (GL26,
proof of Theorem 12.3): in Setup 2.20 with `t : T ⟶ S'` quasi-affine (not necessarily flat) and
`T` Noetherian, let `K` be pseudo-coherent and relatively perfect over `Y₂`, `η`, `ε` the unit and
counit of `Φ_K ⊣ Φ_{K'}` on `D_qc` (`DescentAscent.descentAdj`) and `G_i` compact generators of
`D_qc(Y_i)`.  Then `Φ_{L(t')^*K}` is fully faithful on `D_qc` iff `Lt₁^*(η_{G₁})` is invertible,
and an equivalence on `D_qc` iff `Lt₁^*(η_{G₁})` and `Lt₂^*(ε_{G₂})` are invertible.  GL26
Lemma 2.5 for the adjunction over `T` and the compact generators `Lt_i^*G_i`, and
`eq:ff_descent1`, `eq:ff_descent2`.  The hypotheses `hqp` (`K` quasi-perfect over `Y₂`) and `hKdb`
(`K ∈ D^b_coh`) follow from the others by Proposition 6.2; they are arguments so that the
adjunction can be named in the statement. -/
theorem fibre_iff_isIso_pull_unit (hS' : IsNoetherianSpace hZ S') (hT' : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) (hY₁ : IsNoetherianSpace hZ Y₁) (hY₂ : IsNoetherianSpace hZ Y₂)
    (hW : IsNoetherianSpace hZ (pullback f₁ f₂)) (Kq : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : IsPseudoCoherent _ Kq.obj) (h2 : IsRelPerfOverSnd f₁ f₂ Kq.obj)
    (hqp : IsQuasiPerfect (pullback.snd f₁ f₂) Kq.obj) (hKdb : DbCoh _ Kq.obj)
    {G₁ : (Dqc Y₁).FullSubcategory} (hG₁ : IsCompactGeneratorQc G₁)
    {G₂ : (Dqc Y₂).FullSubcategory} (hG₂ : IsCompactGeneratorQc G₂) :
    let adj := descentAdj h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
      h0A8A h4 h5 hFA hIN hZ f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp
    (FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ t Kq.obj) ↔
        IsIso ((pull (pullback.fst f₁ t)).map (adj.unit.app G₁).hom)) ∧
      (IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ t Kq.obj) ↔
        IsIso ((pull (pullback.fst f₁ t)).map (adj.unit.app G₁).hom) ∧
          IsIso ((pull (pullback.fst f₂ t)).map (adj.counit.app G₂).hom)) := by
  have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT'
    (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT'
    (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom hN hZ
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  have := Dqc_isTriangulated h06 Y₁
  have := Dqc_isTriangulated h06 Y₂
  have := Dqc_isTriangulated h06 (pullback f₁ t)
  have := Dqc_isTriangulated h06 (pullback f₂ t)
  have := Dqc_isTriangulated h06 (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))
  have : HasCoproducts.{u} (Dqc (pullback f₁ t)).FullSubcategory := h08F3 _ _
  have : HasCoproducts.{u} (Dqc (pullback f₂ t)).FullSubcategory := h08F3 _ _
  have : (Dqc (pullback f₂ t)).IsClosedUnderIsomorphisms :=
    Supported.isClosedUnderIsomorphisms_qcohDerived _
  -- `L(t')^*K` is quasi-perfect over `Y₂ ×_{S'} T` (Proposition 6.2)
  have h2T := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht h2
  have hKTm : DminusCoh _ (baseChangeKernel f₁ f₂ t Kq.obj) :=
    Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hWT (h4 _ Kq.obj Kq.property)
      (h08H4 _ Kq.obj hKpc)
  have hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (baseChangeKernel f₁ f₂ t Kq.obj) :=
    (h62 hZ _ hY₂T hWT (isProperHom_snd (isProperHom_snd hf₁)) _ hKTm).1.1 h2T
  have hdesc := eq_ff_descent h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
    h0A8A h4 h5 hFA hIN h073B h073B2 hF hA h08IR hTF hTS h92 hZ f₁ f₂ t hY₁ hY₂ hW hY₁T hY₂T hWT hf₁
    hfl₁ hf₂ hfl₂ ht Kq hqp hKdb h2 hqpT
  intro adj
  let KT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory :=
    (pullQc h4 (cubeMap f₁ f₂ t)).obj Kq
  let F' := pullQc h4 (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) ⋙
    tensorQcRight h5 KT ⋙
      pushQc hFA (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
        (Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
        (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
  let adj' : F' ⊣ _ := descentAdj' h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc
    hbraid hT h0A8A h4 h5 hFA hIN hA h08IR hTF h92 hZ f₁ f₂ t hY₂ hW hY₁T hY₂T hWT hf₁ hf₂ hfl₁ ht
    Kq hKdb h2 hqpT
  let e' := fibreTransformDqcIso h4 h5 hFA f₁ f₂ t
    (Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
    (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁))) Kq
  -- `Φ_{L(t')^*K}` preserves compact objects, and `Lt_i^*G_i` are compact generators
  have hFc' : ∀ A : (Dqc (pullback f₁ t)).FullSubcategory, SumUniverse.IsCompactAb.{u} A →
      SumUniverse.IsCompactAb.{u} (F'.obj A) :=
    transform_isCompactAb h09M8 h312 h4 h5 h08IKp hPq hpt h08GK hps hft hFA h08FAb hIN hO hLE hGE
      hGEt hLEt hpp hZ (pullback.snd f₁ t) (pullback.snd f₂ t) hY₁T hY₂T hWT (isProperHom_snd hf₁)
      (Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
      (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁))) KT
      (h08H4 _ Kq.obj hKpc) h2T
  obtain ⟨hq₁, hG₁T⟩ := Locus.isCompactGeneratorQc_pull h32 hZ h4 hFA h09M8 hpp h073B h073B2
    (pullback.fst f₁ t) (IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₁ t).flip) ht)
    hY₁T.1 hY₁T.2.1 hY₁.1 hY₁.2.1 G₁ hG₁
  obtain ⟨hq₂, hG₂T⟩ := Locus.isCompactGeneratorQc_pull h32 hZ h4 hFA h09M8 hpp h073B h073B2
    (pullback.fst f₂ t) (IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht)
    hY₂T.1 hY₂T.2.1 hY₂.1 hY₂.2.1 G₂ hG₂
  have hg₁ : SumUniverse.IsCompactAb.{u} ((pullQcP h4 (pullback.fst f₁ t)).obj G₁) ∧
      IsPaperGenerator ((pullQcP h4 (pullback.fst f₁ t)).obj G₁) :=
    isCompactAb_and_isPaperGenerator hG₁T
  have hg₂ : SumUniverse.IsCompactAb.{u} ((pullQcP h4 (pullback.fst f₂ t)).obj G₂) ∧
      IsPaperGenerator ((pullQcP h4 (pullback.fst f₂ t)).obj G₂) :=
    isCompactAb_and_isPaperGenerator hG₂T
  -- GL26 Lemma 2.5 over `T`
  have hff : F'.Full ∧ F'.Faithful ↔
      IsIso (adj'.unit.app ((pullQcP h4 (pullback.fst f₁ t)).obj G₁)) :=
    (fullyFaithful_tfae adj' hFc' ⊤ ⊤ le_top (fun _ _ => trivial) hg₁.1 hg₁.2).out 1 4
  have heq : F'.IsEquivalence ↔
      IsIso (adj'.unit.app ((pullQcP h4 (pullback.fst f₁ t)).obj G₁)) ∧
        IsIso (adj'.counit.app ((pullQcP h4 (pullback.fst f₂ t)).obj G₂)) :=
    (isEquivalence_tfae adj' hFc' ⊤ ⊤ le_top le_top (fun _ _ => trivial) (fun _ _ => trivial)
      hg₁.1 hg₁.2 hg₂.1 hg₂.2).out 1 4
  -- isomorphisms of `D_qc` are isomorphisms of `D(𝒪)`
  have hι₁ : ∀ {E E' : (Dqc Y₁).FullSubcategory} (φ : E ⟶ E'),
      IsIso ((pullQcP h4 (pullback.fst f₁ t)).map φ) ↔
        IsIso ((pull (pullback.fst f₁ t)).map φ.hom) := fun {E E'} φ =>
    ⟨fun h => @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₁ t)).ι _ h, fun h =>
      have : IsIso ((Dqc (pullback f₁ t)).ι.map ((pullQcP h4 (pullback.fst f₁ t)).map φ)) := h
      isIso_of_reflects_iso _ (Dqc (pullback f₁ t)).ι⟩
  have hι₂ : ∀ {E E' : (Dqc Y₂).FullSubcategory} (φ : E ⟶ E'),
      IsIso ((pullQcP h4 (pullback.fst f₂ t)).map φ) ↔
        IsIso ((pull (pullback.fst f₂ t)).map φ.hom) := fun {E E'} φ =>
    ⟨fun h => @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₂ t)).ι _ h, fun h =>
      have : IsIso ((Dqc (pullback f₂ t)).ι.map ((pullQcP h4 (pullback.fst f₂ t)).map φ)) := h
      isIso_of_reflects_iso _ (Dqc (pullback f₂ t)).ι⟩
  have hu : IsIso (adj'.unit.app ((pullQcP h4 (pullback.fst f₁ t)).obj G₁)) ↔
      IsIso ((pull (pullback.fst f₁ t)).map (adj.unit.app G₁).hom) :=
    (hdesc.1 G₁).symm.trans (hι₁ _)
  have hc : IsIso (adj'.counit.app ((pullQcP h4 (pullback.fst f₂ t)).obj G₂)) ↔
      IsIso ((pull (pullback.fst f₂ t)).map (adj.counit.app G₂).hom) :=
    (hdesc.2 G₂).symm.trans (hι₂ _)
  exact ⟨((fullyFaithfulOn_iff_of_iso e' le_rfl).trans
      (fullyFaithfulOn_iff_of_forall (fun X => X.property) (fun Y => Y.property))).trans
        (hff.trans hu),
    ((isEquivalenceOn_iff_of_iso e' le_rfl le_rfl).trans
      (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property))).trans
        (heq.trans (and_congr hu hc))⟩

variable (h29 : Points.SuppEqDerivedFibreSupportStatement B S hS)
  (h94 : BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS)
  (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS) (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS) (hiso : LP26.CoherentOfIsoInput B S hS)
  (hle : TensorIsLEInput B S hS)

set_option maxHeartbeats 800000 in
-- the adjunction of Proposition 9.3 and its unit and counit are large terms
set_option maxRecDepth 8000 in
set_option synthInstance.maxHeartbeats 400000 in
include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS h08IKp h08H4 h62 h44 h92 h312 h32 hpt h08GK hps hft
  hO hLE hGE hGEt hLEt hpp h29 h94 hqs hempty hex hsupp h08IK h08HP hqcs hiso hle in
/-- **Theorem 12.3** (`thm:openness_for_equivalence_fullfaithful_dbcoh`): in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, `FM(K)` and
`fm(K)` are open in `|S'|`.  GL26's proof (module docstring): with `η`, `ε` the unit and counit of
`Φ_K ⊣ Φ_{K'}` on `D_qc` and `G_i` compact generators, the cones `C₁ = cone(η_{G₁})`,
`C₂ = cone(ε_{G₂})` lie in `D^b_coh(Y_i)` (Proposition 6.8, Corollary 9.4), and
`fm(K) = |S'| ∖ f₁(Supp C₁)`, `FM(K) = |S'| ∖ (f₁(Supp C₁) ∪ f₂(Supp C₂))`
(`fibre_iff_isIso_pull_unit`, `loci_eq_compl_of_cones`). -/
theorem isOpen_FMLocus_and_isOpen_fmLocus : FMLociIsOpenStatement (B := B) (S := S) (hS := hS) := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have := Dqc_isTriangulated h06 Y₁
  have := Dqc_isTriangulated h06 Y₂
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  have hKm : DminusCoh _ K := Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hW hKq hKpc
  have hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K :=
    (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) K hKm).1.1 h2
  have hKdb : DbCoh _ K := (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) K hKm).2 h2
  obtain ⟨G₁, hG₁⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y₁ hY₁.1 hZ hY₁.2.1
  obtain ⟨G₂, hG₂⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y₂ hY₂.1 hZ hY₂.2.1
  let G₁' : (Dqc Y₁).FullSubcategory := G₁
  let G₂' : (Dqc Y₂).FullSubcategory := G₂
  let adj := descentAdj h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A
    h4 h5 hFA hIN hZ f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp
  let e := transformDqcIso h4 h5 hFA f₁ f₂
    (Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
    (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) Kq
  -- `Φ_K` and `Φ_{K'}` preserve `D^b_coh` (Proposition 6.8, Corollary 9.4)
  have hDb : ∀ A, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ K).obj A) :=
    transformOver_preserves_dbCoh_of_isRelativelyPerfect h4 h5 h08H4 h08IK hPq h08HP h073B hqcs hiso
        hle hpt hN h08GK hps hft
      hZ f₁ f₂ hS' hf₁ hf₂ hKq hKpc h1
  have hR := fun A hA => h94 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2 _ e _ adj A hA
  -- the cones of `η_{G₁}`, `ε_{G₂}` lie in `D^b_coh`
  have hG₁db : DbCoh Y₁ G₁'.obj := perf_le_dbCoh hPq h5 hGEt hLEt hO hY₁.1 _
    ((h09M8 hZ Y₁ hY₁.1 hY₁.2.1 G₁).1 hG₁.1)
  have hG₂db : DbCoh Y₂ G₂'.obj := perf_le_dbCoh hPq h5 hGEt hLEt hO hY₂.1 _
    ((h09M8 hZ Y₂ hY₂.1 hY₂.2.1 G₂).1 hG₂.1)
  obtain ⟨C₁, g₁, k₁, hT₁⟩ := distinguished_cocone_triangle (adj.unit.app G₁').hom
  obtain ⟨C₂, g₂, k₂, hT₂⟩ := distinguished_cocone_triangle (adj.counit.app G₂').hom
  have hC₁ : DbCoh Y₁ C₁ := Dbcoh.dbCoh_obj₃ h06 hT₁ hG₁db (hR _ (hDb _ hG₁db))
  have hC₂ : DbCoh Y₂ C₂ := Dbcoh.dbCoh_obj₃ h06 hT₂ (hDb _ (hR _ hG₂db)) hG₂db
  -- the fibres, through `Lt_i^*` of the two triangles
  have key := fun x : Representative S' =>
    fibre_iff_isIso_pull_unit h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
      h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS h08IKp h08H4 h62 h44 h92
      h312 h32 hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp hZ f₁ f₂ x.hom hS'
      (isNoetherianSpace_space hqs hZ x) hf₁ hfl₁ hf₂ hfl₂
      (Points.Representative.isQuasiAffineHom_hom hS'.2.1 x) hY₁ hY₂ hW Kq hKpc h2 hqp hKdb hG₁ hG₂
  have hz₁ : ∀ x : Representative S',
      IsIso ((pull (pullback.fst f₁ x.hom)).map (adj.unit.app G₁').hom) ↔
        IsZero ((pull (pullback.fst f₁ x.hom)).obj C₁) := fun x =>
    (Triangle.isZero₃_iff_isIso₁ _ ((pull (pullback.fst f₁ x.hom)).map_distinguished _ hT₁)).symm
  have hz₂ : ∀ x : Representative S',
      IsIso ((pull (pullback.fst f₂ x.hom)).map (adj.counit.app G₂').hom) ↔
        IsZero ((pull (pullback.fst f₂ x.hom)).obj C₂) := fun x =>
    (Triangle.isZero₃_iff_isIso₁ _ ((pull (pullback.fst f₂ x.hom)).map_distinguished _ hT₂)).symm
  have r := loci_eq_compl_of_cones h29 h08IKp hft hempty hex hsupp h4 h08H4 hN hqs hZ f₁ f₂ hS'
    hf₁ hf₂ K hC₁ hC₂ (fun x => (key x).1.trans (hz₁ x))
    (fun x => (key x).2.trans (and_congr (hz₁ x) (hz₂ x)))
  exact ⟨r.2.2.1, r.2.2.2⟩

end Theorem

end RelativeFM.Spaces.Openness
