/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.FlatBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectProperPushforward
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.PerfectFlatBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedModulePushforwardTotalRightDerived

/-!
# The base change map of `g^×` along an étale chart, on all of `D_qc`, for `g` proper and perfect

GL26 **Lemma 2.23** (`lem:neeman188`), second part, **case (1)** (all of `D_qc`), along an étale
quasi-affine morphism `v` (for instance an étale chart by an affine scheme), for `g` proper and
**perfect** (pseudo-coherent of finite Tor dimension; for instance proper, flat and of finite
presentation, `isPerfect_of_isFlat_of_isLocallyOfFinitePresentation`):
`isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect`.

The same case along a **quasi-compact open immersion** `v`, with GL26's hypothesis on `f` (the base
change): `isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect`, for `f` perfect (for `f`
of finite type with Noetherian target, equivalently of finite Tor dimension: Stacks 068B / 069C,
`isPerfect_iff_hasFiniteTorDimension` in `FiniteTorDimension.lean`).  Proof: Neeman's Lemma 5.20 (i)
for
open immersions (`isIso_upperTimesBaseChange_app_of_isPerfect_pull`), whose perfectness hypothesis
`Lv^*Rg_*c ≅ Rf_*Lu^*c` perfect holds by Stacks 0E4U for `f` (`isPerfect_pull_push_of_isPerfect`,
Neeman's Corollary 5.18 (i)).

This is the étale case of `isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`
(`FlatPerfectBaseChange.lean`), with `g` perfect (then so is `f`, Stacks 0E4R for flat `v`), the
form used for GL26 Lemma 9.1, where `g` is flat.

Proof: the argument of `isIso_upperTimesBaseChange_app_of_isEtale` (Stacks 0E5I; Neeman,
arXiv:1406.7599, Lemma 5.20 (ii)), with the trace maps at a perfect generator `M` of `D_qc(X)`
invertible for every `E` by Stacks 0GG4 (1) (AxiomMath's
`isIso_smallEtalePushforwardTrace_of_isPerfect`) instead of Stacks 0GG5 (which needs `E` bounded
below): `Rg_*M` and `Rf_*Lu^*M` are perfect by Stacks 0E4U
(`isPerfect_derivedModulePushforward_of_isProper`).

Nothing is assumed.

## Main results

* `isPerfect_of_isFlat_of_isLocallyOfFinitePresentation`: A flat morphism locally of finite
  presentation is perfect (Stacks 06C2).
* `isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect`: GL26 Lemma 2.23, second part, case (1),
  along an étale quasi-affine morphism, for `g` perfect …
* `isPerfect_pull_push_of_isPerfect`: The perfectness hypothesis of
  `isIso_upperTimesBaseChange_app_of_isPerfect_pull` when `f` is proper and …
* `isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect`: GL26 Lemma 2.23, second part,
  case (1), for a quasi-compact open immersion (`lem:neeman188`; Neeman …
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hZ : B.Contains (⊤_ Scheme.{u}))

open RelativeFM.Spaces RelativeFM.Spaces.Duality

/-- **A flat morphism locally of finite presentation is perfect** (Stacks 06C2): AxiomMath's
`isFlat_and_isPerfect_iff_isFlat_and_isLocallyOfFinitePresentation`. -/
theorem isPerfect_of_isFlat_of_isLocallyOfFinitePresentation {X Y : AlgebraicSpaces B S hS}
    (g : X ⟶ Y) (hfl : IsFlat B S hS g.hom)
    (hfp : IsLocallyOfFinitePresentation B S hS g.hom) : Space.IsPerfect B S hS g.hom :=
  ((isFlat_and_isPerfect_iff_isFlat_and_isLocallyOfFinitePresentation B S hS g.hom).2
    ⟨hfl, hfp⟩).2

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **GL26 Lemma 2.23, second part, case (1), along an étale quasi-affine morphism, for `g`
perfect** (`lem:neeman188`; Stacks 0E5I's argument with Stacks 0GG4 (1)): in a cartesian square
`W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper and perfect and
`v : Y ⟶ Z` étale and quasi-affine, the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is
an isomorphism for **every** `E ∈ D_qc(Z)`.  GL26 assumes instead that `f` has finite Tor
dimension (module docstring). -/
theorem isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom) (hgperf : Space.IsPerfect B S hS g.hom)
    (hXN : IsNoetherian B S hS hZ X.1) (hZN : IsNoetherian B S hS hZ Z.1)
    (hYN : IsNoetherian B S hS hZ Y.1) (hv : IsEtale B S hS v.hom)
    (hvqa : Statements.IsQuasiAffineHom v) (hvf : IsFlat B S hS v.hom)
    (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := isNoetherian_of_isProper' hZ f hYN hfp
  have hsq := AlgebraicSpaces.isPullback_hom B S hS sq
  have hfperf : Space.IsPerfect B S hS f.hom :=
    isPerfect_of_isPullback_of_isFlat B S hS inferInstance sq hvf hgperf
  have hu : IsEtale B S hS u.hom :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS hsq W.2 X.2 Y.2 Z.2 hv
  have huqa : Statements.IsQuasiAffineHom u := IsQuasiAffineHom.of_isPullback hsq.flip hvqa
  have huqc : IsQuasiCompact B S hS u.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXN.2.1 hWN.1 u.hom
  have huqs : IsQuasiSeparated B S hS u.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ W.2 hWN.2.1 u.hom
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS hZ X hg.srcQc hg.srcQs
  have hM := (isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs M).1 hMc
  have huM := isPerfect_smallEtaleDerivedModulePullback u M.obj hM
  -- `Rg_*M` and `Rf_*Lu^*M` are perfect (Stacks 0E4U)
  have hgM := isPerfect_derivedModulePushforward_of_isProper B S hS hZ g hZN hgperf hgp M.obj hM
  rw [totalRightDerived_modulePushforward_eq] at hgM
  have hfM := isPerfect_derivedModulePushforward_of_isProper B S hS hZ f hYN hfperf hfp _ huM
  rw [totalRightDerived_modulePushforward_eq] at hfM
  have hTr := isIso_smallEtalePushforwardTrace_of_isPerfect hZ g hg.srcQc hg.srcQs hg.tgtQs M E
    hZN.1 hM hgM
  have hTr' := isIso_smallEtalePushforwardTrace_of_isPerfect hZ f
    (isQuasiCompactSpace_of_isPullback hZ sq hg.srcQc hg.tgtQs hYN.1)
    (isAbsolutelyQuasiSeparated_of_isPullback hZ sq hg.srcQs hYN.2.1) hYN.2.1
    ((quasicoherentDerivedModulePullback u).obj M) ((quasicoherentDerivedModulePullback v).obj E)
    hYN.1 huM hfM
  exact isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects hZ sq hg.srcQc hg.srcQs hg.tgtQs
    hYN.1 hYN.2.1 (torIndependent_of_isFlat g hvf) huqc huqs M hM hMgen E hTr hTr'
    (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale v hv _ _)
    (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale u hu _ _)
    (fun E' hE' => (isZero_iff_isZero_obj _).2
        (isZero_of_isZero_push_of_isQuasiAffineHom_unconditional hZ u huqa hWN.1 hWN.2.1
      hXN.2.1 E'.obj E'.property ((isZero_iff_isZero_obj _).1 hE')))

/-- **The perfectness hypothesis of `isIso_upperTimesBaseChange_app_of_isPerfect_pull` when `f` is
proper and perfect** (Neeman, arXiv:1406.7599, Corollary 5.18 (i), in the proper case): in a
cartesian square `W = X ×_Z Y` with `v` flat, `Y` Noetherian and `f : W ⟶ Y` proper and perfect,
`Lv^*Rg_*c ≅ Rf_*Lu^*c` (Stacks 08IR) is perfect for every compact `c ∈ D_qc(X)`: `Lu^*c` is
perfect (Stacks 08H5) and `Rf_*` preserves perfect objects (Stacks 0E4U). -/
theorem isPerfect_pull_push_of_isPerfect (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
    (hvf : IsFlat B S hS v.hom) (hYN : IsNoetherian B S hS hZ Y.1)
    (hfp : IsProper B S hS f.hom) (hfperf : Space.IsPerfect B S hS f.hom)
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hc : IsCompactObject.{u} c) :
    Spaces.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj c).obj) := by
  have hcperf := (isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs c).1 hc
  have hbc := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g v f u sq hg.qc hg.qs
    (torIndependent_of_isFlat g hvf) c.obj c.property
  have h1 := isPerfect_smallEtaleDerivedModulePullback u c.obj hcperf
  have h2 := isPerfect_derivedModulePushforward_of_isProper B S hS hZ f hYN hfperf hfp _ h1
  rw [totalRightDerived_modulePushforward_eq] at h2
  exact RingedSite.IsPerfect.of_iso _ h2
    (asIso (smallEtaleDerivedModuleBaseChangeMap B S hS g v f u sq.w c.obj)).symm

/-- **GL26 Lemma 2.23, second part, case (1), for a quasi-compact open immersion** (`lem:neeman188`;
Neeman, arXiv:1406.7599, Lemma 5.20 (i)): in a cartesian square `W = X ×_Z Y` of Noetherian
algebraic spaces with `g : X ⟶ Z` proper, `v : Y ⟶ Z` a quasi-compact open immersion and
`f : W ⟶ Y` perfect, the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an isomorphism
for **every** `E ∈ D_qc(Z)`.  GL26 asks `f` to be of finite Tor dimension; for `f` of finite type
with Noetherian target this is perfectness (Stacks 068B / 069C,
`isPerfect_iff_hasFiniteTorDimension`); the general flat case with GL26's hypothesis is
`isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension`. -/
theorem isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1) (hYN : IsNoetherian B S hS hZ Y.1)
    (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
    (hvf : IsFlat B S hS v.hom) (hfperf : Space.IsPerfect B S hS f.hom)
    (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) :=
  isIso_upperTimesBaseChange_app_of_isPerfect_pull hZ sq hg hgp hXN hZN hv hvqc hYN.1 hYN.2.1 hvf
    (isPerfect_pull_push_of_isPerfect hZ sq hg hvf hYN
      ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp) hfperf) E

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isPerfect_of_isFlat_of_isLocallyOfFinitePresentation
#print axioms
  RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.isPerfect_pull_push_of_isPerfect
#print axioms
  RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect
