/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Proposition1011
import Spaces.Dbcoh.Triangulated
import Spaces.Openness.ConeSupport
import Spaces.Points.ClosedPoints

/-!
# GL26 Proposition 10.11 (2): descent from the closed fibres

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10,
**Proposition 10.11** (`prop:descent`), case `prop:descent2_closed`.

## What is proved

* `fullyFaithfulOn_of_isIso_unit_app` (categorical): a left adjoint mapping `P` into `Q` whose
  unit is invertible at the objects of `P` restricts to a fully faithful functor `P → Q`.
* `isIso_of_isIso_pull_closedPt`: for `f : Y ⟶ S'` proper, `S'` Noetherian, a morphism
  `φ : E ⟶ F` of `D^b_coh(Y)` is invertible as soon as `Lt^*φ` is, for every finite-type
  representative `x : Spec k ⟶ S'` of a closed point and `t : Y ×_{S'} Spec k ⟶ Y`.  This is
  GL26's argument for `cone(η_P)`: the cone `C` lies in `D^b_coh(Y)` (`Dbcoh.dbCoh_obj₃`), so
  `f(Supp C)` is closed (Stacks 07TZ, `|f|` closed); if it were nonempty it would contain a closed
  point `s` (`rmk:topological_fact_for_stacks`, `Points.exists_isClosedPt_of_isClosed`) with a
  finite-type representative `x` (`ClosedPointFiniteTypeStatement`, Stacks 0H1U, 06QX), and
  `Lt^*C ≅ 0`.  For
  `q ∈ Supp C` over `s`, a representative `y` of `q` factors as `y = t ∘ h` after a field extension
  (Stacks 03BT, 03BU, `Dbcoh.exists_representative_over`), so `Ly^*C ≅ Lh^*Lt^*C ≅ 0` and
  `q ∉ Supp C` by Lemma 2.9 (`Openness.isZero_pull_fst_iff`, "⇒"), which is absurd.  So
  `Supp C = ∅` and `C ≅ 0`.
* **`DescentDbCohClosedFibresStatement`, `descent_dbCoh_closedFibres`: Proposition 10.11 (2)**, both
  cases.  As in GL26: the unit `η_P` of `Φ_K ⊣ Φ_{K'}` (`descentAdj`) at `P ∈ D^b_coh(Y₁)`, and
  for equivalences the counit `ε_Q` at `Q ∈ D^b_coh(Y₂)`, are invertible after pulling back to
  every closed fibre (`eq_ff_descent`, the fibre transform being fully faithful, resp. an
  equivalence, on `D_qc` by Lemma 10.9 over `Spec k`), hence invertible.

## What is used

Tagged AxiomMath inputs; the premises `h312` (Proposition 3.12 (3) ⇒ (1)), `h44` (Lemma 4.4),
`h62` (Proposition 6.2), `h29` (Lemma 2.9), all proved in `SpacesVerified`; `h92` (Lemma 9.2),
`h94` (Corollary 9.4: `Φ_{K'}` maps `D^b_coh(Y₂)` into `D^b_coh(Y₁)`, used for `cone(η_P)`, as in
GL26) and `hfin` (`Points.ClosedPointFiniteTypeStatement`).

## Boundedness

`D^b_coh` statements are applied only on `Y₁`, `Y₂` (to `cone(η_P)`, `cone(ε_Q)`).  On the fibres
over `Spec k ⟶ S'` (not flat) only `D_qc` is used: the fibre kernel `L(x')^*K` is pseudo-coherent
(Stacks 08H4) and relatively perfect over both factors (`isRelPerfOver*_baseChangeKernel`, `x`
quasi-affine by Stacks 09TF), which is what Lemma 10.9 over `Spec k` needs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.FMCube

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Mates RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-! ### Full faithfulness from the unit -/

section Unit

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}
  {R : D ⥤ C}

/-- If `F ⊣ R`, `F` maps `P` into `Q` and the unit is invertible at every object of `P`, then `F`
restricts to a fully faithful functor `P → Q`: `F.map f` corresponds to `f ≫ η_Y` under the
adjunction. -/
theorem fullyFaithfulOn_of_isIso_unit_app (adj : F ⊣ R) {P : ObjectProperty C}
    {Q : ObjectProperty D} (hPQ : ∀ X, P X → Q (F.obj X))
    (hη : ∀ X, P X → IsIso (adj.unit.app X)) : FullyFaithfulOn P Q F := by
  refine fullyFaithfulOn_of_bijective hPQ fun X Y _ hY => ?_
  have := hη Y hY
  have key : (F.map : (X ⟶ Y) → _) =
      (adj.homEquiv X (F.obj Y)).symm ∘ fun f => f ≫ adj.unit.app Y := by
    funext f
    exact (adj.homEquiv X (F.obj Y)).eq_symm_apply.2 (by simp [Adjunction.homEquiv_unit])
  rw [key]
  refine (adj.homEquiv X (F.obj Y)).symm.bijective.comp ⟨fun a b h => ?_, fun g => ?_⟩
  · exact (cancel_mono (adj.unit.app Y)).1 h
  · exact ⟨g ≫ inv (adj.unit.app Y), by simp⟩

end Unit

/-! ### Closed fibres detect isomorphisms of `D^b_coh` -/

section ClosedFibres

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (h06 : Tag06UQInput B S hS) (h29 : Points.SuppEqDerivedFibreSupportStatement B S hS)
  (hfin : Points.ClosedPointFiniteTypeStatement B S hS)
  (h08IKp : Properness.Tag08IKInput B S hS) (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS) (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (h4 : Tag08F4Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hN : ProperNoetherianInput B S hS) (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

include h06 h29 hfin h08IKp hft hempty hex hsupp h4 h08H4 hN hqs in
/-- **Closed fibres detect isomorphisms of `D^b_coh`**: for `f : Y ⟶ S'` proper with `S'`
Noetherian, a morphism `φ` of `D^b_coh(Y)` is invertible if `Lt^*φ` is, for
`t : Y ×_{S'} Spec k ⟶ Y` and every finite-type representative `x : Spec k ⟶ S'` of a closed point
of `|S'|` (GL26, proof of Proposition 10.11 (2); module docstring). -/
theorem isIso_of_isIso_pull_closedPt (hS' : IsNoetherianSpace hZ S') (hf : IsProperHom f)
    {E F : D B S hS Y} (φ : E ⟶ F) (hE : DbCoh Y E) (hF : DbCoh Y F)
    (h : ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
      IsIso ((pull (pullback.fst f x.hom)).map φ)) : IsIso φ := by
  have hY := isNoetherianSpace_of_isProperHom hN hZ f hS' hf
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle φ
  have hC : DbCoh Y C := Dbcoh.dbCoh_obj₃ h06 hT hE hF
  have hZc := Openness.isClosed_image_derivedFibreSupport h29 h08IKp hft hempty hN hZ f hS' hf hC
  have him : ptsMap f '' Points.derivedFibreSupport Y C = ∅ := by
    by_contra hne
    obtain ⟨s, hs, hsc⟩ :=
      Points.exists_isClosedPt_of_isClosed hS' hZc (Set.nonempty_iff_ne_empty.2 hne)
    obtain ⟨x, hx, hxft⟩ := hfin hZ hS' s hsc
    have hT' := (pull (pullback.fst f x.hom)).map_distinguished _ hT
    have hz : IsZero ((pull (pullback.fst f x.hom)).obj C) :=
      (Triangle.isZero₃_iff_isIso₁ _ hT').2 (h x (by rw [hx]; exact hsc) hxft)
    exact (Openness.isZero_pull_fst_iff h29 h08IKp hempty hex hsupp h4 h08H4 hN hqs hZ f hf
      hC.1.2 hC.2 x).1 hz (by rw [hx]; exact hs)
  have hsuppC : supp Y C = ∅ := by
    rw [h29 hZ Y hY C hC.1.2
      (Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hY hC.1.2 hC.2).2]
    exact Set.image_eq_empty.1 him
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (Openness.isZero_of_supp_eq_empty hempty hsuppC)

end ClosedFibres

/-! ### Proposition 10.11 (2) -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 10.11 (2)** (`prop:descent`, case `prop:descent2_closed`).  In Setup 2.20 with
`S'` Noetherian and `f_i` proper flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and
relatively perfect over each `Y_i`.  If `Φ_{L(t')^*K}` is fully faithful (`equiv = false`), resp. an
equivalence (`equiv = true`), on `D^b_coh` for every finite-type representative
`t : Spec k ⟶ S'` of a closed point of `|S'|`, then so is `Φ_K`.  (The base `T = Spec k` is
Noetherian, as Setup 2.20 requires.) -/
def DescentDbCohClosedFibresStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsPseudoCoherent _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
      ∀ equiv : Bool,
        (∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K)) →
        FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)

section Proof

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
  (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (h29 : Points.SuppEqDerivedFibreSupportStatement B S hS) (hfin :
      Points.ClosedPointFiniteTypeStatement B S hS)
  (h94 : BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp
  h08IR hTF hTS h073B2 hsrc h44 hqs in
/-- **Lemma 10.9 for the fibre at a representative** (`lem:equivalences_induced`): in Setup 2.20
with `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, and
`x : Spec k ⟶ S'` a representative, the fibre kernel `L(x')^*K` satisfies the hypotheses of
Lemma 10.9 over `Spec k`: it is pseudo-coherent (Stacks 08H4) and relatively perfect over both
factors (`isRelPerfOver*_baseChangeKernel`, `x` being quasi-affine by Stacks 09TF,
`Points.Representative.isQuasiAffineHom_hom`).  Only `D_qc` and pseudo-coherence are used on the
fibre (no boundedness of `L(x')^*K`). -/
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf_representative (hS' : IsNoetherianSpace hZ S') (hf₁ :
    IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (x : Representative S') :
    List.TFAE
      [FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K),
        FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K),
        FullyFaithfulOn (Perf _) (Perf _) (fibreTransform f₁ f₂ x.hom K)] ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K) →
      IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K)) ∧
    (BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS →
      List.TFAE
        [IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K),
          IsEquivalenceOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K),
          IsEquivalenceOn (Perf _) (Perf _) (fibreTransform f₁ f₂ x.hom K)]) := by
  have hT' := isNoetherianSpace_space hqs hZ x
  have hxqa := Points.Representative.isQuasiAffineHom_hom hS'.2.1 x
  exact tfae_fFOrEquivOn_dqc_dbCoh_perf_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h4
      h5 h08H4
    h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE
    hGEt hLEt hpp hZ (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) hT'
    (isNoetherianSpace_of_isProperHom hN hZ _ hT' (isProperHom_snd hf₁))
    (isNoetherianSpace_of_isProperHom hN hZ _ hT' (isProperHom_snd hf₂)) (isProperHom_snd hf₁)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ x.hom) hfl₁)
    (isProperHom_snd hf₂)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ x.hom) hfl₂)
    (h4 (cubeMap f₁ f₂ x.hom) K hKq) (h08H4 (cubeMap f₁ f₂ x.hom) K hKpc)
    (isRelPerfOverFst_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc (h44 hZ)
      hTF hTS hN f₁ f₂ x.hom hS' hT' hf₁ hf₂ hfl₂ hxqa h1)
    (isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc (h44 hZ)
      hTF hTS hN f₁ f₂ x.hom hS' hT' hf₁ hfl₁ hf₂ hxqa h2)

set_option maxHeartbeats 1600000 in
-- the adjunctions of Proposition 9.3 and their (co)units are large terms
set_option maxRecDepth 8000 in
set_option synthInstance.maxHeartbeats 400000 in
include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp hqs h29 hfin
  h94 in
/-- **Proposition 10.11 (2)** (`prop:descent`, case `prop:descent2_closed`), for fixed data: if
the fibre transforms at the finite-type representatives of closed points are fully faithful
(resp. equivalences) on `D^b_coh`, so is `Φ_K` (module docstring). -/
theorem descent_dbCoh_closedFibres_core (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    ((∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K)) →
      FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) ∧
    ((∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K)) →
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have := Dqc_isTriangulated h06 Y₁
  have := Dqc_isTriangulated h06 Y₂
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y₂
  -- `K` is quasi-perfect over `Y₂` and in `D^b_coh` (Proposition 6.2)
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  have hKm : DminusCoh _ K := Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hW hKq hKpc
  have hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K :=
    (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) K hKm).1.1 h2
  have hKdb : DbCoh _ K := (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) K hKm).2 h2
  -- `Φ_K ⊣ Φ_{K'}` over `S'`; `Φ_K` and `Φ_{K'}` preserve `D^b_coh` (Proposition 6.8, Cor. 9.4)
  let adj := descentAdj h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A
    h4 h5 hFA hIN hZ f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp
  let e := transformDqcIso h4 h5 hFA f₁ f₂
    (Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
    (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) Kq
  have hDb : ∀ A, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ K).obj A) :=
    transformOver_preserves_dbCoh_of_isRelativelyPerfect h4 h5 h08H4 h08IK hPq h08HP h073B hqcs hiso
        hle hpt hN h08GK hps
      hft hZ f₁ f₂ hS' hf₁ hf₂ hKq hKpc h1
  have hR : ∀ B : (Dqc Y₂).FullSubcategory, DbCoh Y₂ B.obj →
      DbCoh Y₁ ((pullQc h4 (pullback.snd f₁ f₂) ⋙
        tensorQc h5 (descentKernel h0E55 h0CR4 hFA hZ f₁ f₂ hY₂ hW Kq) ⋙
          pushQc hFA (pullback.fst f₁ f₂)
            (Kernels.isQuasiCompact_of_isProper (isProperHom_fst hf₂))
            (Kernels.isQuasiSeparated_of_isProper (isProperHom_fst hf₂))).obj B).obj :=
    fun B hB => h94 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2 _ e _ adj B hB
  -- at a representative `x` of a point of `S'`: `eq:ff_descent1`, `eq:ff_descent2`
  have hfib : ∀ x : Representative S',
      (FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K) →
        ∀ A : (Dqc Y₁).FullSubcategory,
          IsIso ((pull (pullback.fst f₁ x.hom)).map (adj.unit.app A).hom)) ∧
      (IsEquivalenceOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K) →
        ∀ A : (Dqc Y₂).FullSubcategory,
          IsIso ((pull (pullback.fst f₂ x.hom)).map (adj.counit.app A).hom)) := by
    intro x
    have hT' := isNoetherianSpace_space hqs hZ x
    have hxqa := Points.Representative.isQuasiAffineHom_hom hS'.2.1 x
    have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ x.hom) hT'
      (isProperHom_snd hf₁)
    have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ x.hom) hT'
      (isProperHom_snd hf₂)
    have hWT := isNoetherianSpace_of_isProperHom hN hZ
      (pullback.snd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)) hY₂T
      (isProperHom_snd (isProperHom_snd hf₁))
    have : (Dqc (pullback f₂ x.hom)).IsClosedUnderIsomorphisms :=
      Supported.isClosedUnderIsomorphisms_qcohDerived _
    have h2T := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
      (h44 hZ) hTF hTS hN f₁ f₂ x.hom hS' hT' hf₁ hfl₁ hf₂ hxqa h2
    have hKTm : DminusCoh _ (baseChangeKernel f₁ f₂ x.hom K) :=
      Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hWT (h4 _ K hKq) (h08H4 _ K hKpc)
    have hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom))
        (baseChangeKernel f₁ f₂ x.hom K) :=
      (h62 hZ _ hY₂T hWT (isProperHom_snd (isProperHom_snd hf₁)) _ hKTm).1.1 h2T
    -- Lemma 10.9 over `Spec k` (on `D_qc` only: no boundedness of `L(x')^*K` is used)
    have hTl := tfae_fFOrEquivOn_dqc_dbCoh_perf_representative h06 h08F3 h09M8 hsuppT h0AEC h0AED
        hPq h0E55 h0CR4 h4 h5
      hFA hIN hN h073B h073B2 hsrc h08FAb h08IR hTF hTS h08IKp h08H4 h44 h312 h08IK h08HP
      hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp hqs hZ f₁ f₂ hS' hf₁ hfl₁ hf₂
      hfl₂ hKq hKpc h1 h2 x
    have hdesc := eq_ff_descent h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid
      hT h0A8A h4 h5 hFA hIN h073B h073B2 hF hA h08IR hTF hTS h92 hZ f₁ f₂ x.hom hY₁ hY₂ hW hY₁T
      hY₂T hWT hf₁ hfl₁ hf₂ hfl₂ hxqa Kq hqp hKdb h2 hqpT
    let adj' := descentAdj' h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
      h0A8A h4 h5 hFA hIN hA h08IR hTF h92 hZ f₁ f₂ x.hom hY₂ hW hY₁T hY₂T hWT hf₁ hf₂ hfl₁ hxqa
      Kq hKdb h2 hqpT
    let e' := fibreTransformDqcIso h4 h5 hFA f₁ f₂ x.hom
      (Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
      (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁))) Kq
    refine ⟨fun hff A => ?_, fun heq A => ?_⟩
    · obtain ⟨_, _⟩ := (fullyFaithfulOn_iff_of_forall (fun X => X.property)
        (fun Y => Y.property)).1 ((fullyFaithfulOn_iff_of_iso e' le_rfl).1 ((hTl.1.out 1 2).2 hff))
      have hη' : IsIso adj'.unit := adj'.unit_isIso_of_L_fully_faithful
      have h₂ := (hdesc.1 A).2 (NatIso.isIso_app_of_isIso adj'.unit _)
      exact @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₁ x.hom)).ι _ h₂
    · have := (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).1
        ((isEquivalenceOn_iff_of_iso e' le_rfl le_rfl).1 (hTl.2.1 heq))
      have h₂ := (hdesc.2 A).2
        (adj'.isIso_counit_app_of_iso (Functor.objObjPreimageIso _ _).symm)
      exact @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₂ x.hom)).ι _ h₂
  -- `η_P` invertible for `P ∈ D^b_coh(Y₁)`, `ε_Q` for `Q ∈ D^b_coh(Y₂)`
  let Q₁ : ObjectProperty (Dqc Y₁).FullSubcategory := fun A => DbCoh Y₁ A.obj
  let Q₂ : ObjectProperty (Dqc Y₂).FullSubcategory := fun A => DbCoh Y₂ A.obj
  have hFQ : ∀ A, Q₁ A → Q₂ ((BaseChangeAdjoints.transform h4 h5 hFA (pullback.fst f₁ f₂)
      (pullback.snd f₁ f₂) (Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
      (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) Kq).obj A) :=
    fun A h => hDb A.obj h
  have hunit : (∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
      FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K)) →
      ∀ A, Q₁ A → IsIso (adj.unit.app A) := fun H A hA => by
    have : IsIso (adj.unit.app A).hom :=
      isIso_of_isIso_pull_closedPt h06 h29 hfin h08IKp hft hempty hex hsupp h4 h08H4
        hN hqs hZ f₁ hS' hf₁ (adj.unit.app A).hom hA (hR _ (hDb A.obj hA))
        fun x hx hxft => (hfib x).1 (H x hx hxft) A
    have : IsIso ((Dqc Y₁).ι.map (adj.unit.app A)) := this
    exact isIso_of_reflects_iso _ (Dqc Y₁).ι
  have hff : (∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
      FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K)) →
      FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) := fun H =>
    (fullyFaithfulOn_iff_of_iso e BaseChangeAdjoints.dbCoh_le_dqc).2
      (fullyFaithfulOn_of_isIso_unit_app adj hFQ (hunit H))
  refine ⟨hff, fun H => ?_⟩
  have hffQ := (fullyFaithfulOn_iff_of_iso e BaseChangeAdjoints.dbCoh_le_dqc).1
    (hff fun x hx hxft => (H x hx hxft).fullyFaithfulOn)
  refine (isEquivalenceOn_iff_of_iso e BaseChangeAdjoints.dbCoh_le_dqc
    BaseChangeAdjoints.dbCoh_le_dqc).2
    (isEquivalenceOn_of_fullyFaithfulOn hffQ fun B hB => ⟨_, hR B hB, ⟨?_⟩⟩)
  have : IsIso (adj.counit.app B).hom :=
    isIso_of_isIso_pull_closedPt h06 h29 hfin h08IKp hft hempty hex hsupp h4 h08H4
      hN hqs hZ f₂ hS' hf₂ (adj.counit.app B).hom (hDb _ (hR B hB)) hB
      fun x hx hxft => (hfib x).2 (H x hx hxft) B
  have : IsIso ((Dqc Y₂).ι.map (adj.counit.app B)) := this
  have : IsIso (adj.counit.app B) := isIso_of_reflects_iso _ (Dqc Y₂).ι
  exact (asIso (adj.counit.app B)).symm

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp hqs h29 hfin
  h94 in
/-- **Proposition 10.11 (2)** (`prop:descent`, case `prop:descent2_closed`), as stated, both cases.
From tagged AxiomMath inputs and the premises `h312`, `h44`, `h62`, `h29` (proved in
`SpacesVerified`), `h92` (Lemma 9.2), `h94` (Corollary 9.4) and `hfin` (closed points have
finite-type representatives). -/
theorem descent_dbCoh_closedFibres : DescentDbCohClosedFibresStatement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ _ hKq hKpc h1 h2 equiv h => by
    have hc := descent_dbCoh_closedFibres_core h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4
        hassoc
      hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp
      hempty h08IKp h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso hle hpt h08GK hps hft
      hO hLE hGE hGEt hLEt hpp hqs h29 hfin h94 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
    cases equiv
    · exact hc.1 h
    · exact hc.2 h

end Proof

end RelativeFM.Spaces.DescentAscent
