/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.LP26.Recollement
import Spaces.LP26.Lemma59
import FourierMukai.Tags.Attribute

/-!
# LP26 Lemma 5.6: `Hom(G', G'[n]) = 0` for `n ≫ 0` on `D_{qc,S}(X)`, over algebraic spaces

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), §5
(`sec:proof_of_results`), **Lemma 5.6** (`lem:perf_vanishing`): for `X` a quasi-compact
quasi-separated algebraic space, `S ⊆ |X|` closed with quasi-compact complement and `G'` a
compact object of `D_{qc,S}(X)`, `Hom(G', G'[n]) = 0` for `n ≫ 0`.

## Main results

* `Recollement.isCompactObject_jShriek_obj` (no geometry): in a recollement (LP26 Setup 4.1),
  `j_!` preserves compact objects, because its right adjoint `j^*` is itself a left adjoint and
  so preserves coproducts.
* `isCompactObject_obj_of_isCompactObject_dqcZ`: **GL26 Remark A.5**
  (`rmk:stacky_recollement_compacts_preserved_by_ishriek`) in the case used here: a compact object
  of `D_{qc,S}(X)` is compact in `D_qc(X)`.  The recollement is that of GL26 Lemma A.4
  (`exists_recollement_dqcZ_of_isOpenImmersion`) for the open subspace with points `|X| ∖ S` and
  `W = |X|`; the inclusion of
  `D_{qc,S}(X)` is its `j_!` (GL26's `i_*`), whose right adjoint (GL26's `i^!`) preserves small
  coproducts.
* `exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ`,
  `exists_hom_shift_eq_zero_of_isCompactObject_dqcZ`: **Lemma 5.6**, with the morphisms in `D(𝒪_X)`,
  resp. in `D_{qc,S}(X)`.
* `exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity`: the hypotheses of
  `exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ` are satisfiable.

## Proof

LP26's: `G'` is compact in `D_qc(X)` (GL26 Remark A.5,
`isCompactObject_obj_of_isCompactObject_dqcZ`), so Lemma 5.5 (`lem:compact_ext_vanishing`,
`exists_hom_obj_shift_eq_zero_of_isCompactObject`) applies; Stacks 09M8 enters through the proof of
Lemma 5.5.

## Rendering

The closed subset is written `T` in Lean, `S` being the base scheme.  As in
`Spaces/LP26/HomVanishing.lean`, "compact" is `IsCompactObject.{u}` (direct sums indexed by
`Type u`) and `D_{qc,T}(X)` is `Supported.DqcZ X T`.  The instance arguments making `D_qc` and the
supported categories triangulated are taken for every space, since Lemma A.4 is applied to an
open subspace of `X`.

## Assumptions

The tagged AxiomMath inputs of `exists_recollement_dqcZ_of_isOpenImmersion` and of
`exists_hom_obj_shift_eq_zero_of_isCompactObject`,
and `OpenSubspaceQuasiCompactInput`, `Tag073BInput` (the open immersion with image `|X| ∖ T` is
quasi-compact, `isQuasiCompact_ι_compl`); nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

/-! ### Compact objects and `j_!` -/

namespace RelativeWeakApprox.Recollement

universe w vZ vD vU uZ uD uU

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [IsTriangulated DZ] [IsTriangulated D] [IsTriangulated DU]

/-- **`j_!` preserves compact objects** in a recollement (LP26 Setup 4.1): its right adjoint
`j^*` has the right adjoint `j_*`, so it preserves coproducts, and a left adjoint whose right
adjoint preserves `Type w`-indexed coproducts preserves `IsCompactObject.{w}`
(`SumUniverse.isCompactAb_leftAdjoint_obj`).  This is the argument of GL26 Remark A.5
(`rmk:stacky_recollement_compacts_preserved_by_ishriek`), where `j_!` is GL26's `i_*`. -/
theorem isCompactObject_jShriek_obj (R : Recollement DZ D DU) {M : DU}
    (hM : IsCompactObject.{w} M) : IsCompactObject.{w} (R.jShriek.obj M) := by
  have : R.jStar.Additive := Functor.IsTriangulated.instAdditive R.jStar
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) R.jStar := fun J => by
    have := R.jStarAdj.leftAdjoint_preservesColimits.{w, w}
    infer_instance
  exact (RelativeFM.Spaces.Stacks.isCompactObject_iff_sumUniverse_isCompactAb _).2
    (SumUniverse.isCompactAb_leftAdjoint_obj R.jShriekAdj
      ((RelativeFM.Spaces.Stacks.isCompactObject_iff_sumUniverse_isCompactAb M).1 hM))

end RelativeWeakApprox.Recollement

namespace RelativeFM.Spaces.LP26

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

open Supported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Compactness in `D_{qc,T}(X)` depends only on the set `T`: along an equality `T₁ = T₂`, an
object of `D_{qc,T₁}(X)` is an object of `D_{qc,T₂}(X)` with the same compactness. -/
theorem isCompactObject_dqcZ_congr {X : AlgebraicSpaces B S hS} {T₁ T₂ : Set (points B S hS X.1)}
    (h : T₁ = T₂) (P : DqcZ X T₁) (hP : IsCompactObject.{u} P) :
    IsCompactObject.{u} (⟨P.obj, h ▸ P.property⟩ : DqcZ X T₂) := by
  subst h
  exact hP

/-- The inclusion `D_{qc,|X|}(X) ⥤ D_qc(X)` is an equivalence: every object is supported on
`|X|` (as `Supported.isEquivalence_ι_univ`, `Spaces/Supported/Preferred.lean`, which is not
imported here: it brings a second `Modules` into scope). -/
instance isEquivalence_ι_univ' (X : AlgebraicSpaces B S hS) :
    (qcSupportedOn X (Set.univ : Set (points B S hS X.1))).ι.IsEquivalence where
  essSurj := ⟨fun E => ⟨⟨E, fun _ => Set.subset_univ _⟩, ⟨Iso.refl _⟩⟩⟩

variable [∀ Y : AlgebraicSpaces B S hS, (qcohDerived Y).IsTriangulated]
  [∀ (Y : AlgebraicSpaces B S hS) T,
    ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]

/-- **GL26 Remark A.5** (`rmk:stacky_recollement_compacts_preserved_by_ishriek`), for a given
open immersion: if `j : U ⟶ X` is a quasi-compact open immersion with image `|X| ∖ T`, a compact
object of `D_{qc,T}(X)` is compact in `D_qc(X)`.  The recollement of GL26 Lemma A.4
(`exists_recollement_dqcZ_of_isOpenImmersion`)
for `j` and `W = |X|` has `D_{qc,T}(X)` as its closed part and the inclusion as its `j_!`
(GL26's `i_*`), which preserves compact objects (`Recollement.isCompactObject_jShriek_obj`);
`D_{qc,|X|}(X) ≃ D_qc(X)`. -/
theorem isCompactObject_obj_of_isCompactObject_dqcZ_of_openImmersion (h08FA : Tag08FAInput B S hS)
    (h08F4 : Tag08F4Input B S hS) (h0AFJ : Tag0AFJInput B S hS) (hpb : PullbackSupportInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    (hcounit : OpenImmersionCounitInput B S hS) (hperf : PerfectPullbackInput B S hS)
    (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h079Q : Tag079QInput.{u})
    (h0A8G : Tag0A8GInput.{u}) (hRAC : RightAdjointCoproductsInput.{u})
    (hqcs : QuasiCompactSourceInput B S hS) (hcpt : CompactComplPreimageInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) {U X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (T : Set (points B S hS X.1)) (hrange : Set.range (pointsMap B S hS U.1 j.hom) = Tᶜ)
    (G' : DqcZ X T) (hG' : IsCompactObject.{u} G') : IsCompactObject.{u} G'.obj := by
  have hset : T = Set.univ ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ := by
    rw [hrange, compl_compl, Set.univ_inter]
  obtain ⟨R, -, -, ⟨e⟩⟩ := exists_recollement_dqcZ_of_isOpenImmersion h08FA h08F4 h0AFJ hpb hdisj
      hres hcounit hperf h08F3 hsum
    h0AEC h0AED h079Q h0A8G hRAC hqcs hcpt hZ hXqc hXqs j hj hjqc Set.univ isClosed_univ
    (by rw [Set.compl_univ]; exact isCompact_empty)
  let G'' : DqcZ X (Set.univ ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ) :=
    ⟨G'.obj, hset ▸ G'.property⟩
  have hG'' : IsCompactObject.{u} (R.jShriek.obj G'') :=
    R.isCompactObject_jShriek_obj (isCompactObject_dqcZ_congr hset G' hG')
  have hobj : IsCompactObject.{u} (R.jShriek.obj G'').obj :=
    (isCompactObject_iff_isCompactObject_obj (qcSupportedOn X Set.univ).ι _).1 hG''
  exact isCompactObject_of_iso ((ObjectProperty.fullyFaithfulι _).preimageIso (e.app G'')).symm
    hobj

/-- **GL26 Remark A.5** (`rmk:stacky_recollement_compacts_preserved_by_ishriek`), in the case used
in the proof of LP26 Lemma 5.6: for `X` a quasi-compact quasi-separated algebraic space and
`T ⊆ |X|` closed with quasi-compact complement, a compact object of `D_{qc,T}(X)` is compact in
`D_qc(X)`.  The open subspace with points `|X| ∖ T` is quasi-compact
(`isQuasiCompact_ι_compl`), and `isCompactObject_obj_of_isCompactObject_dqcZ_of_openImmersion`
applies to its inclusion. -/
@[paper GL26 "rmk:stacky_recollement_compacts_preserved_by_ishriek" "case of LP26 Lemma 5.6"]
theorem isCompactObject_obj_of_isCompactObject_dqcZ (h08FA : Tag08FAInput B S hS)
    (h08F4 : Tag08F4Input B S hS) (h0AFJ : Tag0AFJInput B S hS) (hpb : PullbackSupportInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    (hcounit : OpenImmersionCounitInput B S hS) (hperf : PerfectPullbackInput B S hS)
    (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h079Q : Tag079QInput.{u})
    (h0A8G : Tag0A8GInput.{u}) (hRAC : RightAdjointCoproductsInput.{u})
    (hqcs : QuasiCompactSourceInput B S hS) (hcpt : CompactComplPreimageInput B S hS)
    (hqcO : OpenSubspaceQuasiCompactInput B S hS) (h073B : Tag073BInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G' : DqcZ X T) (hG' : IsCompactObject.{u} G') : IsCompactObject.{u} G'.obj := by
  set Uo := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩ with hUo
  have hrange : Set.range (pointsMap B S hS Uo.1.toFunctor Uo.1.ι) = Tᶜ := by
    rw [hUo, ← openSubspacesOrderIso_apply B S hS X.1 X.2, OrderIso.apply_symm_apply]
  exact isCompactObject_obj_of_isCompactObject_dqcZ_of_openImmersion h08FA h08F4 h0AFJ hpb hdisj
    hres hcounit hperf h08F3 hsum h0AEC h0AED h079Q h0A8G hRAC hqcs hcpt hZ hXqc hXqs
    (U := ⟨Uo.1.toFunctor, Uo.2.1⟩) (ObjectProperty.homMk Uo.1.ι) Uo.2.2
    (isQuasiCompact_ι_compl hqcO h073B hZ X hXqs T hT hTc) T hrange G' hG'

/-- **Remark A.5** (`rmk:stacky_recollement_compacts_preserved_by_ishriek`).  In Lemma A.4
(`lem:spacey_recollement`): for a quasi-compact open immersion `j : U ⟶ X` and `W ⊆ |X|` closed
(`W = |X|` for the first recollement of the lemma), let `R` be a recollement
`D_{qc,|j|⁻¹ W}(U) → D_{qc,W}(X) → D_{qc,W ∩ Z}(X)`, `Z = |X| ∖ |U|`, such as the one that
`exists_recollement_dqcZ_of_isOpenImmersion` constructs for `X` quasi-compact quasi-separated and
`W` with quasi-compact complement.  Then `i^!` preserves small coproducts, and so `i_*` preserves
compact objects.  In `Recollement`'s notation GL26's `i_*` is `R.jShriek` and `i^!` is
`R.jStar`: `R.jStar` has the right adjoint `R.jUpper`, and
`Recollement.isCompactObject_jShriek_obj` (Neeman 1996, the proof of `⟹` of Theorem 5.1, which
does not use compact generation). -/
@[paper GL26 "rmk:stacky_recollement_compacts_preserved_by_ishriek"]
theorem preservesColimitsOfShape_jStar_and_isCompactObject_jShriek_obj
    {U X : AlgebraicSpaces B S hS} (j : U ⟶ X) (W : Set (points B S hS X.1))
    (R : Recollement (DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)) (DqcZ X W)
      (DqcZ X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ))) :
    (∀ J : Type u, PreservesColimitsOfShape (Discrete J) R.jStar) ∧
      ∀ M, IsCompactObject.{u} M → IsCompactObject.{u} (R.jShriek.obj M) := by
  have := R.jStarAdj.leftAdjoint_preservesColimits.{u, u}
  exact ⟨fun J => inferInstance, fun M hM => R.isCompactObject_jShriek_obj hM⟩

/-- **Lemma 5.6** (`lem:perf_vanishing`), with the morphisms in `D(𝒪_X)`: for `X` a
quasi-compact quasi-separated algebraic space, `T ⊆ |X|` closed with quasi-compact complement
(LP26's `S`) and `G'` a compact object of `D_{qc,T}(X)`, there is an integer `N` such that every
morphism `G' ⟶ G'[n]` with `n > N` is zero.  LP26's proof: `G'` is compact in `D_qc(X)` (GL26
Remark A.5, `isCompactObject_obj_of_isCompactObject_dqcZ`), and Lemma 5.5
(`exists_hom_obj_shift_eq_zero_of_isCompactObject`, which uses Stacks 09M8) applies. -/
@[paper LP26 "lem:perf_vanishing"]
theorem exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ (h08FA : Tag08FAInput B S hS)
    (h08F4 : Tag08F4Input B S hS) (h0AFJ : Tag0AFJInput B S hS) (hpb : PullbackSupportInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    (hcounit : OpenImmersionCounitInput B S hS) (hperf : PerfectPullbackInput B S hS)
    (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h079Q : Tag079QInput.{u})
    (h0A8G : Tag0A8GInput.{u}) (hRAC : RightAdjointCoproductsInput.{u})
    (hqcs : QuasiCompactSourceInput B S hS) (hcpt : CompactComplPreimageInput B S hS)
    (hqcO : OpenSubspaceQuasiCompactInput B S hS) (h073B : Tag073BInput B S hS)
    (h09M8 : Tag09M8Input B S hS) (hbd : PerfectBoundedAboveInput B S hS)
    (h09MB : Tag09MBInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G' : DqcZ X T) (hG' : IsCompactObject.{u} G') :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G'.obj.obj ⟶ G'.obj.obj⟦n⟧, f = 0 :=
  exists_hom_obj_shift_eq_zero_of_isCompactObject h09M8 hbd h09MB hZ X hXqc hXqs G'.obj
    (isCompactObject_obj_of_isCompactObject_dqcZ h08FA h08F4 h0AFJ hpb hdisj hres hcounit hperf
      h08F3 hsum h0AEC h0AED h079Q h0A8G hRAC hqcs hcpt hqcO h073B hZ X hXqc hXqs T hT hTc G' hG')

/-- **Lemma 5.6** (`lem:perf_vanishing`), with the morphisms and the shift of `D_{qc,T}(X)`:
for `G'` a compact object of `D_{qc,T}(X)`, `Hom_{D_{qc,T}(X)}(G', G'[n]) = 0` for `n ≫ 0`
(from `exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ`, the inclusion into `D(𝒪_X)` being
fully faithful and exact). -/
@[paper LP26 "lem:perf_vanishing" "morphisms in D_qc,S(X)"]
theorem exists_hom_shift_eq_zero_of_isCompactObject_dqcZ (h08FA : Tag08FAInput B S hS)
    (h08F4 : Tag08F4Input B S hS) (h0AFJ : Tag0AFJInput B S hS) (hpb : PullbackSupportInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    (hcounit : OpenImmersionCounitInput B S hS) (hperf : PerfectPullbackInput B S hS)
    (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h079Q : Tag079QInput.{u})
    (h0A8G : Tag0A8GInput.{u}) (hRAC : RightAdjointCoproductsInput.{u})
    (hqcs : QuasiCompactSourceInput B S hS) (hcpt : CompactComplPreimageInput B S hS)
    (hqcO : OpenSubspaceQuasiCompactInput B S hS) (h073B : Tag073BInput B S hS)
    (h09M8 : Tag09M8Input B S hS) (hbd : PerfectBoundedAboveInput B S hS)
    (h09MB : Tag09MBInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G' : DqcZ X T) (hG' : IsCompactObject.{u} G') :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 := by
  obtain ⟨N, hN⟩ := exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ h08FA h08F4 h0AFJ hpb hdisj
    hres hcounit hperf h08F3 hsum h0AEC
    h0AED h079Q h0A8G hRAC hqcs hcpt hqcO h073B h09M8 hbd h09MB hZ X hXqc hXqs T hT hTc G' hG'
  exact ⟨N, fun n hn f => eq_zero_of_ambient (ιZ X T) G' n (hN n hn) f⟩

/-- **Non-vacuity of Lemma 5.6**: for every quasi-compact quasi-separated algebraic space `X`
(for instance `X = h_{T₀}` with `T₀` affine, `Supported.nonVacuity_affine_univ`) and `T = |X|`
(closed, with empty hence quasi-compact complement), `D_{qc,T}(X)` has a compact object `G'`
(a compact generator, GL26 Lemma A.9, `Supported.dqcZ_compactlyGenerated`), and
`exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ` gives `Hom(G', G'[n]) = 0` for `n ≫ 0`.  The
instance arguments hold for every space (`isTriangulated_qcohDerived_and_cohomologySupportedOn`). -/
theorem exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity
    (h08FA : Tag08FAInput B S hS)
    (h08F4 : Tag08F4Input B S hS) (h0AFJ : Tag0AFJInput B S hS) (hpb : PullbackSupportInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    (hcounit : OpenImmersionCounitInput B S hS) (hperf : PerfectPullbackInput B S hS)
    (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h079Q : Tag079QInput.{u})
    (h0A8G : Tag0A8GInput.{u}) (hRAC : RightAdjointCoproductsInput.{u})
    (hqcs : QuasiCompactSourceInput B S hS) (hcpt : CompactComplPreimageInput B S hS)
    (hqcO : OpenSubspaceQuasiCompactInput B S hS) (h073B : Tag073BInput B S hS)
    (h0GFD : Tag0GFDInput B S hS) (h09M8 : Tag09M8Input B S hS)
    (hbd : PerfectBoundedAboveInput B S hS) (h09MB : Tag09MBInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    _root_.IsClosed (Set.univ : Set (points B S hS X.1)) ∧
      _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ ∧
      ∃ G' : DqcZ X Set.univ, IsCompactObject.{u} G' ∧ RelativeWeakApprox.IsPaperGenerator G' ∧
        ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G'.obj.obj ⟶ G'.obj.obj⟦n⟧, f = 0 := by
  have hcl : _root_.IsClosed (Set.univ : Set (points B S hS X.1)) := isClosed_univ
  have hco : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  obtain ⟨-, ⟨P, -, hPc, hPg, -⟩, -⟩ :=
    dqcZ_compactlyGenerated h08F3 hsum h0AEC h0AED h0GFD X hXqc hZ hXqs Set.univ hcl hco
  exact ⟨hcl, hco, P, hPc, hPg,
    exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ h08FA h08F4 h0AFJ hpb hdisj hres hcounit
    hperf h08F3 hsum h0AEC h0AED h079Q h0A8G
      hRAC hqcs hcpt hqcO h073B h09M8 hbd h09MB hZ X hXqc hXqs Set.univ hcl hco P hPc⟩

end RelativeFM.Spaces.LP26
