/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Openness.Corollary124
import Spaces.Locus.Proposition128
import Spaces.Points.Support
import StacksFrontier.AlgebraicGeometry.Spaces.SupportClosedFiniteType

/-!
# GL26 Theorem 12.3: the loci as complements of images of supports

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1,
the second half of the proof of **Theorem 12.3**
(`thm:openness_for_equivalence_fullfaithful_dbcoh`), over algebraic spaces: "We claim that
`f₁(Supp(C₁)) = |S| ∖ fm(K)` and `|S| ∖ FM(K) = f₁(Supp(C₁)) ∪ f₂(Supp(C₂))`.  [...]  as each
`f_i` is a closed morphism, the desired claim would follow."

## What is proved

For `f : Y ⟶ S'` proper with `S'` Noetherian:

* `isClosed_supp_of_dbCoh`: the support of an object of `D^b_coh` of a Noetherian algebraic
  space is closed (Stacks 07TZ);
* `isZero_of_supp_eq_empty`: an object with empty support is zero (Stacks 04K5);
* `isZero_pull_fst_iff`: for `C ∈ D_qc(Y)` pseudo-coherent and `x : Spec k ⟶ S'`, with
  `t₁ : Y ×_{S'} Spec k ⟶ Y`, `Lt₁^*C ≅ 0` iff `[x] ∉ f(Supp(C))` (Lemma 2.9,
  `lem:support_is_cohomological_for_finite_type_cohomology`, on `Y` and on `Y ×_{S'} Spec k`);
* `isClosed_image_derivedFibreSupport`: `f(Supp(C))` is closed for `C ∈ D^b_coh(Y)`;
* `loci_eq_compl_of_cones`: if `C_i ∈ D^b_coh(Y_i)` are such that, for every `x : Spec k ⟶ S'`,
  the fibre transform of `K` at `x` is fully faithful on `D_qc` iff `Lt₁^*C₁ ≅ 0`, and an
  equivalence iff `Lt₁^*C₁ ≅ 0` and `Lt₂^*C₂ ≅ 0`, then `fm(K) = |S'| ∖ f₁(Supp(C₁))` and
  `FM(K) = |S'| ∖ (f₁(Supp(C₁)) ∪ f₂(Supp(C₂)))`, and both are open.

`Supp(C)` is written as the derived-fibre support `Points.derivedFibreSupport` (the points `q`
with `Li^*C ≇ 0` for a representative `i` of `q`), which is `Supp(C)` by Lemma 2.9.

## Premise

`h29 : Points.SuppEqDerivedFibreSupportStatement` (GL26 Lemma 2.9, proved in `SpacesVerified`).

## Relation to GL26

The hypotheses of `loci_eq_compl_of_cones` are for every representative, and the independence of
the representative is that of `Lt₁^*C ≅ 0` (`isZero_pull_fst_iff`); the comparison with the paper
is recorded at Theorem 12.3 (`Spaces/Openness/Theorem123.lean`).

## Non-vacuity

`Spaces/Openness/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Properness
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Locus

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Supports -/

section Supports

variable (h08IK : Tag08IKInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))

include hempty in
/-- An object of `D(𝒪_X)` with empty support is zero (Stacks 04K5). -/
theorem isZero_of_supp_eq_empty {X : AlgebraicSpaces B S hS} {E : D B S hS X}
    (h : supp X E = ∅) : IsZero E :=
  Conservative.isZero_of_isZero_homology E fun j => (hempty X _).1 (Set.iUnion_eq_empty.1 h j)

include h08IK hft hempty in
/-- **The support of an object of `D^b_coh(X)` is closed**, for `X` a Noetherian algebraic space:
its cohomology sheaves are coherent (Stacks 08IK), hence of finite type, with closed supports
(Stacks 07TZ), and all but finitely many are zero. -/
theorem isClosed_supp_of_dbCoh {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X)
    {E : D B S hS X} (hE : DbCoh X E) : IsClosed (supp X E) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hE.1.1
  have hcoh := (dminusCoh_of_isPseudoCoherent h08IK hZ hX hE.1.2 hE.2).2
  have hc : ∀ j : ℤ, IsClosed (supportOfSheaf B S hS X.1
      ((SheafOfModules.toSheaf
          (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E))) := by
    intro j
    have hfin := @hft X
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E)
      (hcoh j).2
    exact isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.2 _
  have heq : supp X E = ⋃ j ∈ Set.Icc a b, supportOfSheaf B S hS X.1
      ((SheafOfModules.toSheaf
          (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E)) := by
    ext p
    simp only [supp, Set.mem_iUnion]
    refine ⟨fun ⟨j, hj⟩ => ⟨j, ⟨?_, ?_⟩, hj⟩, fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
    · by_contra hlt
      exact Set.eq_empty_iff_forall_notMem.1 ((hempty X _).2 (ha j (not_le.1 hlt))) p hj
    · by_contra hlt
      exact Set.eq_empty_iff_forall_notMem.1 ((hempty X _).2 (hb j (not_le.1 hlt))) p hj
  rw [heq]
  exact (Set.finite_Icc a b).isClosed_biUnion fun j _ => hc j

end Supports

/-! ### Vanishing of `Lt₁^*C` and the image of the support -/

section Vanishing

variable (h29 : Points.SuppEqDerivedFibreSupportStatement B S hS)
  (h08IK : Tag08IKInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (h08F4 : Tag08F4Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hN : ProperNoetherianInput B S hS) (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

include h29 h08IK hempty hex hsupp h08F4 h08H4 hN hqs hZ in
/-- **`Lt₁^*C ≅ 0` iff `[x] ∉ f(Supp(C))`** (GL26's proof of Theorem 12.3,
`thm:openness_for_equivalence_fullfaithful_dbcoh`: "the claim follows from [...] Lemma 2.9"): let
`f : Y ⟶ S'` be proper, `C ∈ D_qc(Y)` pseudo-coherent and `x : Spec k ⟶ S'`, with
`t₁ : Y ×_{S'} Spec k ⟶ Y`.  Then `Lt₁^*C ≅ 0` iff no point of `|Y|` over `[x]` has a nonzero
derived fibre of `C`.

"⇒": a representative of a point of `|Y|` over `[x]` factors through `t₁` after a field
extension.  "⇐": every derived fibre of `Lt₁^*C` is a derived fibre of `C` at a point over `[x]`,
so `Supp(Lt₁^*C) = ∅` by Lemma 2.9 (`h29`) on the Noetherian algebraic space
`Y ×_{S'} Spec k`. -/
theorem isZero_pull_fst_iff (hf : IsProperHom f) {C : D B S hS Y} (hCq : Dqc Y C)
    (hCpc : IsPseudoCoherent Y C) (x : Representative S') :
    IsZero ((pull (pullback.fst f x.hom)).obj C) ↔
      x.point ∉ ptsMap f '' Points.derivedFibreSupport Y C := by
  constructor
  · rintro hz ⟨q, ⟨y₀, hy₀, hne⟩, hq⟩
    obtain ⟨y, g, hy, hyg⟩ := exists_representative_over f y₀ x
      (hq.symm.trans (congrArg (ptsMap f) hy₀.symm))
    have h₂ : IsZero ((pull (pullback.lift y.hom g hyg ≫ pullback.fst f x.hom)).obj C) :=
      (isZero_pull_obj _ hz).of_iso ((BaseChange.pullComp B S hS _ _).app C)
    rw [pullback.lift_fst] at h₂
    exact hne ((Points.isZero_pull_iff_of_point_eq hex hsupp hempty h08F4 C hCq hy).1 h₂)
  · intro hx
    have hA := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f x.hom)
      (isNoetherianSpace_space hqs hZ x) (isProperHom_snd hf)
    have hEq := h08F4 (pullback.fst f x.hom) C hCq
    have hEpc := h08H4 (pullback.fst f x.hom) C hCpc
    refine isZero_of_supp_eq_empty hempty ?_
    rw [h29 hZ _ hA _ hEq (dminusCoh_of_isPseudoCoherent h08IK hZ hA hEq hEpc).2]
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨a, -, hne⟩
    refine hne ?_
    have hzr : IsZero ((pull (Points.ofHom (a.hom ≫ pullback.fst f x.hom)).hom).obj C) := by
      by_contra h
      exact hx ⟨_, ⟨Points.ofHom (a.hom ≫ pullback.fst f x.hom), rfl, h⟩,
        (congrArg (ptsMap f) (point_ofHom_comp a _)).trans (ptsMap_ptsMap_fst f x a.point)⟩
    have hz : IsZero ((pull (a.hom ≫ pullback.fst f x.hom)).obj C) :=
      (congrArg (fun m => IsZero ((pull m).obj C)) (Points.hom_ofHom _)).mp hzr
    exact hz.of_iso ((BaseChange.pullComp B S hS a.hom (pullback.fst f x.hom)).app C).symm

include h29 h08IK hft hempty hN in
/-- **`f(Supp(C))` is closed** for `f : Y ⟶ S'` proper, `S'` Noetherian and `C ∈ D^b_coh(Y)`:
`Supp(C)` is closed and is the derived-fibre support (Lemma 2.9, `h29`), and `|f|` is closed. -/
theorem isClosed_image_derivedFibreSupport (hS' : IsNoetherianSpace hZ S')
    (hf : IsProperHom f) {C : D B S hS Y} (hC : DbCoh Y C) :
    IsClosed (ptsMap f '' Points.derivedFibreSupport Y C) := by
  have hY := isNoetherianSpace_of_isProperHom hN hZ f hS' hf
  rw [← h29 hZ Y hY C hC.1.2 (dminusCoh_of_isPseudoCoherent h08IK hZ hY hC.1.2 hC.2).2]
  exact isClosedMap_ptsMap_of_isProperHom f hf _ (isClosed_supp_of_dbCoh h08IK hft hempty hZ hY hC)

end Vanishing

/-! ### The loci -/

section Loci

variable (h29 : Points.SuppEqDerivedFibreSupportStatement B S hS)
  (h08IK : Tag08IKInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (h08F4 : Tag08F4Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hN : ProperNoetherianInput B S hS) (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h29 h08IK hft hempty hex hsupp h08F4 h08H4 hN hqs in
/-- **The loci are the complements of the images of the supports of two cones** (GL26's proof
of Theorem 12.3, `thm:openness_for_equivalence_fullfaithful_dbcoh`): let `f_i : Y_i ⟶ S'` be
proper with `S'` Noetherian, and let `C_i ∈ D^b_coh(Y_i)` be such that for every
`x : Spec k ⟶ S'` the fibre transform of `K` at `x` is fully faithful on `D_qc` iff
`Lt₁^*C₁ ≅ 0`, and an equivalence iff `Lt₁^*C₁ ≅ 0` and `Lt₂^*C₂ ≅ 0`.  Then
`fm(K) = |S'| ∖ f₁(Supp(C₁))`, `FM(K) = |S'| ∖ (f₁(Supp(C₁)) ∪ f₂(Supp(C₂)))`, and `FM(K)` and
`fm(K)` are open in `|S'|`. -/
theorem loci_eq_compl_of_cones (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (K : D B S hS (pullback f₁ f₂)) {C₁ : D B S hS Y₁}
    {C₂ : D B S hS Y₂} (hC₁ : DbCoh Y₁ C₁) (hC₂ : DbCoh Y₂ C₂)
    (h₁ : ∀ x : Representative S',
      FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K) ↔
        IsZero ((pull (pullback.fst f₁ x.hom)).obj C₁))
    (h₂ : ∀ x : Representative S',
      IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K) ↔
        IsZero ((pull (pullback.fst f₁ x.hom)).obj C₁) ∧
          IsZero ((pull (pullback.fst f₂ x.hom)).obj C₂)) :
    fmLocus f₁ f₂ K = (ptsMap f₁ '' Points.derivedFibreSupport Y₁ C₁)ᶜ ∧
      FMLocus f₁ f₂ K = (ptsMap f₁ '' Points.derivedFibreSupport Y₁ C₁ ∪
        ptsMap f₂ '' Points.derivedFibreSupport Y₂ C₂)ᶜ ∧
      IsOpen (FMLocus f₁ f₂ K) ∧ IsOpen (fmLocus f₁ f₂ K) := by
  have hz₁ := isZero_pull_fst_iff h29 h08IK hempty hex hsupp h08F4 h08H4 hN hqs hZ f₁ hf₁
    hC₁.1.2 hC₁.2
  have hz₂ := isZero_pull_fst_iff h29 h08IK hempty hex hsupp h08F4 h08H4 hN hqs hZ f₂ hf₂
    hC₂.1.2 hC₂.2
  have hc₁ := isClosed_image_derivedFibreSupport h29 h08IK hft hempty hN hZ f₁ hS' hf₁ hC₁
  have hc₂ := isClosed_image_derivedFibreSupport h29 h08IK hft hempty hN hZ f₂ hS' hf₂ hC₂
  have hfm : fmLocus f₁ f₂ K = (ptsMap f₁ '' Points.derivedFibreSupport Y₁ C₁)ᶜ :=
    (locus_eq_compl fun x => (h₁ x).trans (hz₁ x)).1
  have hFM : FMLocus f₁ f₂ K = (ptsMap f₁ '' Points.derivedFibreSupport Y₁ C₁ ∪
      ptsMap f₂ '' Points.derivedFibreSupport Y₂ C₂)ᶜ :=
    (locus_eq_compl fun x => (h₂ x).trans (((hz₁ x).and (hz₂ x)).trans
      (by rw [Set.mem_union, not_or]))).1
  exact ⟨hfm, hFM, hFM ▸ (hc₁.union hc₂).isOpen_compl, hfm ▸ hc₁.isOpen_compl⟩

end Loci

end RelativeFM.Spaces.Openness
