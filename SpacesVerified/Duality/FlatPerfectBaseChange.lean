/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.UnboundedRestriction
import SpacesVerified.Duality.FiniteTorDimension
import SpacesVerified.Duality.PerfectBaseChange
import SpacesVerified.Duality.Lemma515
import SpacesVerified.Duality.NonVacuity
import SpacesVerified.PerfectLocus.Space
import Spaces.QuasiPerfectRest.Proposition512
import StacksFrontier.CategoryTheory.Triangulated.LocallySmallCompactEnvelope
import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.NoetherianDerivedEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangeMap
import Spaces.Points.QuasiAffine

/-!
# Lemma 2.23, second part, case (1), for a flat base change (Neeman, Lemma 5.20 (i))

GL26 Lemma 2.23 (`lem:neeman188`), second part, case (1); Neeman, *An improvement on the
base-change theorem and the functor f^!*, arXiv:1406.7599, Lemma 5.20 (i).

* `isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension`: the statement as printed,
  with `f` of finite Tor dimension, from the next item and Stacks 068B / 069C.
* `isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`: in a cartesian square
  `W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper, `v : Y ⟶ Z` flat and
  `f : W ⟶ Y` perfect, the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an
  isomorphism for **every** `E ∈ D_qc(Z)`; first for `Y` a quasi-affine scheme
  (`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect_of_isQuasiAffine`), then in general
  through an affine étale chart of `Y`.  Non-vacuity:
  `upperTimesBaseChange_flat_perfect_nonVacuity`.
* `isPerfect_pull_push_of_isCompactObject`: if `Lj^*Rg_*M` is perfect for a compact weak
  generator `M` of `D_qc(X)` and a quasi-compact open immersion `j`, then `Lj^*Rg_*c` is perfect
  for every compact `c`: the compact objects are the triangulated envelope of `M` (Stacks 09SR,
  AxiomMath's `triangEnvelope_eq_isCompactObject_of_locallySmall`), and the objects `c` with
  `Lj^*Rg_*c` compact (= perfect, the source of `j` being quasi-compact and quasi-separated) form
  a triangulated subcategory closed under retracts (Stacks 09QH).
* `isCompactObject_and_isWeakTriangulatedGenerator_pull_of_isOpenImmersion`: the restriction of a
  compact weak generator to a quasi-compact open is a compact weak generator.

Uses Neeman's Lemma 5.14 for algebraic spaces (`SpacesVerified/PerfectLocus/`), the trace-diagram
argument of `FlatBaseChange.lean`, the open-immersion case of `UnboundedRestriction.lean`, the
étale case of `PerfectBaseChange.lean`, and AxiomMath's Stacks 0E5F
(`quasicoherentDerivedRightAdjointBaseChangeMap_horizontal`).

The proof works with `f` perfect; GL26's hypothesis, `f` of finite Tor dimension, gives it for
`f` of finite type with Noetherian target (Stacks 068B / 069C, `FiniteTorDimension.lean`), and
`isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension` is the statement as printed.
Boundedness: none is assumed of `E`; the only bounded object is `Rg_*M ∈ D^{≥ a}` for the perfect
generator `M ∈ D^{≥ a}` (pushforward is left t-exact), which is what Lemma 5.14 needs.

## Main results

* `isPerfect_pull_push_of_isCompactObject`: Perfectness of `Lj^*Rg_*` on a compact generator
  propagates to all compact objects.
* `isCompactObject_and_isWeakTriangulatedGenerator_pull_of_isOpenImmersion`: The restriction of a
  compact weak generator to a quasi-compact open is a compact weak generator.
* `isIso_upperTimesBaseChange_app_congr`: The base change map of a square depends on the top arrow
  only through its value.
* `isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect_of_isQuasiAffine`: GL26 Lemma 2.23, second
  part, case (1), for a flat base change from a quasi-affine scheme (`lem:neeman188` …
* `isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension`: GL26 Lemma 2.23, second part,
  case (1), for a flat base change (`lem:neeman188`; Neeman, arXiv:1406.7599 …
* `upperTimesBaseChange_flat_perfect_nonVacuity`: Non-vacuity of Lemma 2.23, case (1), for a flat
  base change (`lem:neeman188`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

universe u

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.LP26 RelativeFM.Spaces.Kernels
  RelativeFM.Spaces.Statements

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Envelope

variable (hZ : B.Contains (⊤_ Scheme.{u})) {X Z V : AlgebraicSpaces B S hS}

attribute [local instance] Dqc_isTriangulated in
/-- **Perfectness of `Lj^*Rg_*` on a compact generator propagates to all compact objects**:
for `g : X ⟶ Z` quasi-compact and quasi-separated, `j : V ⟶ Z` a quasi-compact open immersion
with `V` quasi-compact and quasi-separated, and `M` a compact weak generator of `D_qc(X)` with
`Lj^*Rg_*M` perfect, `Lj^*Rg_*c` is perfect for every compact `c ∈ D_qc(X)` (Stacks 09SR,
09QH). -/
theorem isPerfect_pull_push_of_isCompactObject (g : X ⟶ Z) (hg : IsQcqsHom hZ g) (j : V ⟶ Z)
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hVqc : IsQuasiCompactSpace B S hS V.1) (hVqs : IsAbsolutelyQuasiSeparated B S hS hZ V.1)
    (M : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hMc : IsCompactObject.{u} M)
    (hMgen : (ObjectProperty.singleton M).IsWeakTriangulatedGenerator)
    (hM : Spaces.Perf V ((pull j).obj ((pushQc g hg.qc hg.qs).obj M).obj))
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hc : IsCompactObject.{u} c) :
    Spaces.Perf V ((pull j).obj ((pushQc g hg.qc hg.qs).obj c).obj) := by
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1 V.2
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) j).IsTriangulated :=
    (openAdj j hj hjqc).isTriangulated_leftAdjoint
  let F := quasicoherentDerivedPushforward B S hS g hg.qc hg.qs ⋙
    quasicoherentDerivedModulePullback j
  let Q : ObjectProperty (Space.QuasicoherentDerivedCategory.{u, u} B S hS V.1 V.2) :=
    IsCompactObject.{u, _, _}
  obtain ⟨_, _, -, -⟩ : Q.IsClosedUnderIsomorphisms ∧ Q.IsTriangulated ∧ _ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject
      (D := Space.QuasicoherentDerivedCategory.{u, u} B S hS V.1 V.2)
  have : Q.IsStableUnderRetracts :=
    ⟨fun r hB => isCompactObject_of_retract hB r.i r.r r.retract⟩
  have := isStableUnderRetracts_inverseImage Q F
  have hle : (ObjectProperty.singleton M).triangEnvelope ≤ Q.inverseImage F := by
    rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
    exact (isCompactObject_iff_isPerfect V hVqc hVqs (F.obj M)).2 hM
  rw [triangEnvelope_eq_isCompactObject_of_locallySmall M hMc hMgen] at hle
  exact (isCompactObject_iff_isPerfect V hVqc hVqs (F.obj c)).1 (hle c hc)

end Envelope

section Generator

variable {X' X : AlgebraicSpaces B S hS}

/-- **The restriction of a compact weak generator to a quasi-compact open is a compact weak
generator**: for `p : X' ⟶ X` a quasi-compact open immersion and `G` a compact weak generator of
`D_qc(X)`, `Lp^*G` is a compact weak generator of `D_qc(X')`.  If `Hom(Lp^*G[n], K) = 0` for all
`n`, then `Hom(G[n], Rp_*K) = 0`, so `Rp_*K = 0` and `K ≅ Lp^*Rp_*K = 0` (Stacks 08GE).  This is
AxiomMath's `isCompactObject_and_isWeakTriangulatedGenerator_quasicoherentDerivedModulePullback`
with the affine morphism replaced by an open immersion. -/
theorem isCompactObject_and_isWeakTriangulatedGenerator_pull_of_isOpenImmersion (p : X' ⟶ X)
    (hp : IsOpenImmersion B S hS p.hom) (hpqc : IsQuasiCompact B S hS p.hom)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hGc : IsCompactObject.{u} G)
    (hG : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator) :
    IsCompactObject.{u} ((quasicoherentDerivedModulePullback p).obj G) ∧
      (ObjectProperty.singleton
        ((quasicoherentDerivedModulePullback p).obj G)).IsWeakTriangulatedGenerator := by
  have hpqs := isQuasiSeparated_of_isOpenImmersion p hp
  refine ⟨isCompactObject_quasicoherentDerivedModulePullback p hpqc hpqs G hGc, ?_⟩
  rw [ObjectProperty.isWeakTriangulatedGenerator_iff]
  intro K hK
  let R := quasicoherentDerivedPushforward B S hS p hpqc hpqs
  let adj := openAdj p hp hpqc
  have := isIso_openAdj_counit p hp hpqc
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) p).Additive :=
    adj.left_adjoint_additive
  have hRK : ¬ IsZero (R.obj K) := fun h =>
    hK (((quasicoherentDerivedModulePullback p).map_isZero h).of_iso
      (asIso (adj.counit.app K)).symm)
  obtain ⟨E, hE, n, f, hf⟩ := (ObjectProperty.isWeakTriangulatedGenerator_iff _).1 hG _ hRK
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hE
  refine ⟨_, (ObjectProperty.singleton_iff _ _).2 rfl, n,
    adj.homEquiv _ _ |>.symm (f ≫ (R.commShiftIso n).inv.app K), fun h0 => hf ?_⟩
  have := congrArg (adj.homEquiv _ _) h0
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero] at this
  rw [← cancel_mono ((R.commShiftIso n).inv.app K), this, zero_comp]

end Generator

section Affine

variable (hZ : B.Contains (⊤_ Scheme.{u})) {W X Z : AlgebraicSpaces B S hS}
  {Y₀ : BigFppfOver B S hS} {u : W ⟶ X} {f : W ⟶ Space.yonedaSpace B S hS Y₀} {g : X ⟶ Z}
  {v : Space.yonedaSpace B S hS Y₀ ⟶ Z}

/-- The base change map of a square depends on the top arrow only through its value. -/
theorem isIso_upperTimesBaseChange_app_congr {u₁ u₂ : W ⟶ X} (h : u₁ = u₂)
    {Y : AlgebraicSpaces B S hS} {f : W ⟶ Y} {v : Y ⟶ Z} (sq₁ : IsPullback u₁ f g v)
    (sq₂ : IsPullback u₂ f g v) (hg : IsQcqsHom hZ g) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hv : IsFlat B S hS v.hom)
    (E : (Spaces.Dqc Z).FullSubcategory)
    (h₁ : IsIso ((upperTimesBaseChange sq₁ hg hYqc hYqs hv).app E)) :
    IsIso ((upperTimesBaseChange sq₂ hg hYqc hYqs hv).app E) := by
  subst h
  exact h₁

/-- **GL26 Lemma 2.23, second part, case (1), for a flat base change from a quasi-affine
scheme** (`lem:neeman188`; Neeman, arXiv:1406.7599, Lemma 5.20 (i)): in a cartesian square
`W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper, `v : Y ⟶ Z` flat, `Y` a
quasi-affine scheme and `f : W ⟶ Y` perfect, the base change map `Lu^*g^×E ⟶ f^×Lv^*E`
(Stacks 0E5D) is an isomorphism for every `E ∈ D_qc(Z)`.

Proof (Neeman's, with the open of Lemma 5.14 made quasi-compact): for a compact generator `M` of
`D_qc(X)`, `Lv^*Rg_*M ≅ Rf_*Lu^*M` is perfect (Stacks 08IR, 0E4U), so `v` factors through a
quasi-compact open `j : V ⟶ Z` with `Lj^*Rg_*M` perfect
(`exists_isQuasiCompactSpace_lift_isPerfect`;
`Rg_*M` is pseudo-coherent and bounded below).  The base change map for `v = v' ≫ j` is the
pasting of those for `j` and `v'` (Stacks 0E5F).  For `j`: `Lj^*Rg_*c` is perfect for every
compact `c` (`isPerfect_pull_push_of_isCompactObject`), and
`isIso_upperTimesBaseChange_app_of_isPerfect_pull` applies.  For `v'`: on `X_V = X ×_Z V` the
restriction `M_V` of `M` is a perfect generator with `Rg_{V*}M_V ≅ Lj^*Rg_*M` perfect; the trace
maps are invertible (Stacks 0GG4 (1)), `R𝓗om` out of a perfect object commutes with pullback, and
`Ru'_*` reflects zero (`v'`, hence its base change `u'`, is quasi-affine, GL26 Lemmas 2.19, 3.2),
so `isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects` applies.

As in GL26, up to the hypothesis on `f`
(see `isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`). -/
theorem isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect_of_isQuasiAffine
    (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom)
    (hXN : IsNoetherian B S hS hZ X.1) (hZN : IsNoetherian B S hS hZ Z.1)
    (hY₀ : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj Y₀))
    (hYN : IsNoetherian B S hS hZ (Space.yonedaSpace B S hS Y₀).1) (hvf : IsFlat B S hS v.hom)
    (hfperf : Space.IsPerfect B S hS f.hom) (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := isNoetherian_of_isProper' hZ f hYN hfp
  -- a compact generator `M` of `D_qc(X)`; `Rg_*M` is pseudo-coherent and bounded below
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS hZ X hg.srcQc hg.srcQs
  have hM := (isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs M).1 hMc
  obtain ⟨a, -, ha, -⟩ := exists_isGE_isLE_of_isPerfect hg.srcQc M.obj hM
  have hCa : ((pushQc g hg.qc hg.qs).obj M).obj.IsGE a :=
    isGE_derivedModulePushforward_obj_of_isGE B S hS g M.obj a ha
  have hvC := isPerfect_pull_push_of_isPerfect hZ sq hg hvf hYN hfp hfperf M hMc
  -- `v` factors through a quasi-compact open `V` on which `Rg_*M` is perfect
  obtain ⟨V, j, v', hj, hVqc, rfl, hjC⟩ :=
    PerfectLocus.exists_isQuasiCompactSpace_lift_isPerfect
    ((pushQc g hg.qc hg.qs).obj M).obj hZ hZN.2.2 ((pushQc g hg.qc hg.qs).obj M).property
    (isPseudoCoherent_pushQc_of_isCompactObject hZ hg hgp hXN hZN M hMc) a hCa _ hYN.1 hvC
  have hVN := isNoetherian_of_isOpenImmersion_of_isQuasiCompactSpace B S hS hZ V.2 Z.2 j.hom hj
    hVqc hZN
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Z.2 hZN.2.1 hVqc j.hom
  have hjét : IsEtale B S hS j.hom := isEtale_of_isOpenImmersion B S hS hj
  have hjf : IsFlat B S hS j.hom := isFlat_of_isEtale B S hS hjét
  have : Mono j.hom := mono_of_isOpenImmersion B S hS j.hom hj
  have hv'f : IsFlat B S hS v'.hom :=
    isFlat_of_isPullback B S hS (IsPullback.of_vert_isIso_mono (fst := v'.hom)
      (snd := 𝟙 _) (f := j.hom) (g := (v' ≫ j).hom) ⟨by simp⟩)
      (presheaf_etale_of_isOpenImmersion B S hS hj) hvf
  -- the two squares
  have sqr := IsPullback.of_hasPullback g j
  let gV := pullback.snd g j
  let p := pullback.fst g j
  have hgV : IsQcqsHom hZ gV := isQcqsHom_of_isPullback sqr hg hVqc hVN.2.1
  have hgVp : IsProper B S hS gV.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqr hgp
  have hXVN := isNoetherian_of_isProper' hZ gV hVN hgVp
  let u' : W ⟶ pullback g j := pullback.lift u (f ≫ v') (by rw [sq.w, Category.assoc])
  have sql : IsPullback u' f gV v' := IsPullback.of_right (by simpa [u'] using sq)
    (pullback.lift_snd _ _ _) sqr
  refine isIso_upperTimesBaseChange_app_congr hZ (pullback.lift_fst _ _ _)
    (sql.paste_horiz sqr) sq hg hYN.1 hYN.2.1 hvf E ?_
  have hTr : TorIndependent X.2 V.2 Z.2 g.hom j.hom := torIndependent_of_isFlat g hjf
  have hTl : TorIndependent (pullback g j).2 (Space.yonedaSpace B S hS Y₀).2 V.2 gV.hom v'.hom :=
    torIndependent_of_isFlat gV hv'f
  -- Step D: the open immersion `j`
  have hD : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sqr hg.srcQc hg.srcQs
      hg.tgtQs hVqc hVN.2.1 hTr).app E) :=
    isIso_upperTimesBaseChange_app_of_isPerfect_pull hZ sqr hg hgp hXN hZN hj hjqc hVqc hVN.2.1
      hjf (fun c hc => isPerfect_pull_push_of_isCompactObject hZ g hg j hj hjqc hVqc hVN.2.1 M hMc
        hMgen hjC c hc) E
  -- Step C: `v' : Y ⟶ V`, with the restriction `M_V` of `M` to `X_V`
  have hp : IsOpenImmersion B S hS p.hom := isOpenImmersion_of_isPullback _ _ _ sqr.flip hj
  have hpqc : IsQuasiCompact B S hS p.hom := isQuasiCompact_of_isPullback' sqr.flip hjqc
  let MV := (quasicoherentDerivedModulePullback p).obj M
  have hMV : (smallEtaleRingedSite B S hS (pullback g j).1 (pullback g j).2).IsPerfect MV.obj :=
    isPerfect_smallEtaleDerivedModulePullback p M.obj hM
  have hMVgen := (isCompactObject_and_isWeakTriangulatedGenerator_pull_of_isOpenImmersion p hp
    hpqc M hMc hMgen).2
  have hbc := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g j gV p sqr hg.qc
    hg.qs hTr M.obj M.property
  have hgVM : (smallEtaleRingedSite B S hS V.1 V.2).IsPerfect
      ((derivedModulePushforward B S hS gV).obj MV.obj) :=
    RingedSite.IsPerfect.of_iso _ hjC
      (@asIso _ _ _ _ _ hbc)
  have hv'qa : Statements.IsQuasiAffineHom v' :=
    Points.isQuasiAffineHom_of_isQuasiAffine hZ hVN.2.1 Y₀ hY₀ v'
  have hu'qa : Statements.IsQuasiAffineHom u' :=
    IsQuasiAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sql).flip hv'qa
  have hu'qc : IsQuasiCompact B S hS u'.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ (pullback g j).2 hXVN.2.1 hWN.1 u'.hom
  have hu'qs : IsQuasiSeparated B S hS u'.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ W.2 hWN.2.1 u'.hom
  let K' := (quasicoherentDerivedModulePullback j).obj E
  have hu'M := isPerfect_smallEtaleDerivedModulePullback u' MV.obj hMV
  have hfM := isPerfect_derivedModulePushforward_of_isProper B S hS hZ f hYN hfperf hfp _ hu'M
  rw [totalRightDerived_modulePushforward_eq] at hfM
  have hC : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sql hXVN.1 hXVN.2.1
      hVN.2.1 hYN.1 hYN.2.1 hTl).app K') :=
    isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects hZ sql hXVN.1 hXVN.2.1 hVN.2.1 hYN.1
      hYN.2.1 hTl hu'qc hu'qs MV hMV hMVgen K'
      (isIso_smallEtalePushforwardTrace_of_isPerfect hZ gV hXVN.1 hXVN.2.1 hVN.2.1 MV K' hVqc
        hMV hgVM)
      (isIso_smallEtalePushforwardTrace_of_isPerfect hZ f
        (isQuasiCompactSpace_of_isPullback hZ sql hXVN.1 hVN.2.1 hYN.1)
        (isAbsolutelyQuasiSeparated_of_isPullback hZ sql hXVN.2.1 hYN.2.1) hYN.2.1
        ((quasicoherentDerivedModulePullback u').obj MV)
        ((quasicoherentDerivedModulePullback v').obj K') hYN.1 hu'M hfM)
      (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect v' _ hgVM K'.obj)
      (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect u' MV.obj hMV _)
      (fun E' hE' => (isZero_iff_isZero_obj _).2
          (isZero_of_isZero_push_of_isQuasiAffineHom_unconditional hZ u' hu'qa hWN.1
        hWN.2.1 hXVN.2.1 E'.obj E'.property ((isZero_iff_isZero_obj _).1 hE')))
  -- paste (Stacks 0E5F)
  change IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ (sql.paste_horiz sqr)
    hg.srcQc hg.srcQs hg.tgtQs hYN.1 hYN.2.1
    (torIndependent_rectangle_horizontal sqr hTr hTl)).app E)
  rw [quasicoherentDerivedRightAdjointBaseChangeMap_horizontal hZ sqr sql hg.srcQc hg.srcQs
    hg.tgtQs hXVN.1 hXVN.2.1 hVqc hVN.2.1 hYN.1 hYN.2.1 hTr hTl E]
  exact IsIso.comp_isIso'
    (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso u' p).app _).inv))
    (IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso' hC
      (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso v' j).app E).hom)))

end Affine

section General

variable (hZ : B.Contains (⊤_ Scheme.{u})) {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **GL26 Lemma 2.23, second part, case (1), for a flat base change** (`lem:neeman188`;
Neeman, arXiv:1406.7599, Lemma 5.20 (i)): in a cartesian square `W = X ×_Z Y` of Noetherian
algebraic spaces with `g : X ⟶ Z` proper, `v : Y ⟶ Z` flat and `f : W ⟶ Y` perfect, the base
change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an isomorphism for every `E ∈ D_qc(Z)`.

Reduction to a quasi-affine source: for an affine étale surjective chart `t : Y' ⟶ Y`, the map
for `v ∘ t` is the pasting of `L(t')^*` of the map for `v` with the map for `t` (Stacks 0E5F);
the first is invertible by
`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect_of_isQuasiAffine`, the map for `t` by the
étale case with `f` proper and perfect
(`isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect`), and `L(t')^*` reflects isomorphisms,
`t'` being flat and surjective (GL26 Lemma 2.14).

The statement as printed, with `f` of finite Tor dimension, is
`isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension`: `f` is proper with Noetherian
target, so it is perfect iff it has finite Tor dimension (Stacks 068B / 069C,
`isPerfect_iff_hasFiniteTorDimension`). -/
@[paper GL26 "lem:neeman188" "second part (1), f perfect",
  paper Nee23 "5.20" "(i), Noetherian algebraic spaces, f perfect"]
theorem isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1) (hYN : IsNoetherian B S hS hZ Y.1)
    (hvf : IsFlat B S hS v.hom) (hfperf : Space.IsPerfect B S hS f.hom)
    (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := isNoetherian_of_isProper' hZ f hYN hfp
  have hf : IsQcqsHom hZ f := isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1
  -- an affine étale surjective chart `t : Y' ⟶ Y`
  obtain ⟨U, htsurj, htaff, -, hY'N, htqa⟩ := exists_noetherian_chart hZ Y hYN
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) := htaff
  let t := chartToSpace B S hS Y U
  have htét : IsEtale B S hS t.hom := isEtale_chartToSpace B S hS Y U
  have htf : IsFlat B S hS t.hom := isFlat_of_isEtale B S hS htét
  have sqt := IsPullback.of_hasPullback f t
  let t' := pullback.fst f t
  let f' := pullback.snd f t
  have hf'perf : Space.IsPerfect B S hS f'.hom :=
    isPerfect_of_isPullback_of_isFlat B S hS inferInstance sqt htf hfperf
  have htvf : IsFlat B S hS (t ≫ v).hom :=
    isFlat_comp B S hS (chartSpace B S hS Y U).2 Y.2 Z.2 t.hom v.hom htf hvf
  have hTr : TorIndependent X.2 Y.2 Z.2 g.hom v.hom := torIndependent_of_isFlat g hvf
  have hTl : TorIndependent W.2 (chartSpace B S hS Y U).2 Y.2 f.hom t.hom :=
    torIndependent_of_isFlat f htf
  -- the outer rectangle: quasi-affine source
  have hP : IsIso ((upperTimesBaseChange (sqt.paste_horiz sq) hg hY'N.1 hY'N.2.1 htvf).app E) :=
    isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect_of_isQuasiAffine (Y₀ := U.1.left) hZ
      (sqt.paste_horiz sq) hg hgp hXN hZN inferInstance hY'N htvf hf'perf E
  change IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ (sqt.paste_horiz sq)
    hg.srcQc hg.srcQs hg.tgtQs hY'N.1 hY'N.2.1
    (torIndependent_rectangle_horizontal sq hTr hTl)).app E) at hP
  rw [quasicoherentDerivedRightAdjointBaseChangeMap_horizontal hZ sq sqt hg.srcQc hg.srcQs
    hg.tgtQs hWN.1 hWN.2.1 hYN.1 hYN.2.1 hY'N.1 hY'N.2.1 hTr hTl E] at hP
  -- the map for the étale `t`
  have hEt := isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect hZ sqt hf hfp hfperf hWN hYN
    hY'N htét htqa htf ((quasicoherentDerivedModulePullback v).obj E)
  have h1 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso t' u).app _).inv)) hP
  have hCD := IsIso.comp_isIso' hEt
    (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso t v).app E).hom)
  have hB := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hCD h1
  -- `L(t')^*` reflects isomorphisms
  have ht'f : Statements.IsFlatHom t' :=
    isFlat_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS sqt)
      (chartSpace B S hS Y U).2 Y.2 htf
  have ht's : IsSurjective B S hS t'.hom := isSurjective_of_isPullback B S hS sqt.flip htsurj
  let φ := (upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E
  have hφ : IsIso ((pull t').map φ.hom) :=
    Iso.isIso_hom ((ObjectProperty.ι _).mapIso (@asIso _ _ _ _ _ hB))
  have := isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional t' ht'f ht's φ.hom
    ((upperTimes g hg ⋙ pullQc u).obj E).property
    ((pullQc v ⋙ upperTimes f (isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1)).obj E).property hφ
  have : IsIso ((ObjectProperty.ι (Spaces.Dqc W)).map φ) := this
  exact isIso_of_reflects_iso φ (ObjectProperty.ι _)

/-- **GL26 Lemma 2.23** (`lem:neeman188`), second part, case (1), unconditional, as stated: in a
cartesian square `W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper,
`v : Y ⟶ Z` flat and `f : W ⟶ Y` of finite Tor dimension, the base change map
`Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an isomorphism for every `E ∈ D_qc(Z)`.

`f` is proper (a base change of `g`), in particular locally of finite type, with Noetherian
target, so it is perfect (Stacks 068B / 069C, `isPerfect_of_hasFiniteTorDimension`), and
`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect` applies.

The other cases of Lemma 2.23 are `isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension`
(first part, case (1), `SpacesVerified/Duality/TorLocus/ShriekFiniteTorDimension.lean`),
`isIso_shriekBaseChange_app_of_isFlat` and `isIso_upperTimesBaseChange_app_of_isFlat` (case (2),
`SpacesVerified/Duality/FlatBoundedBaseChange.lean`), and their étale and open-immersion forms
`isIso_shriekBaseChange_app_of_isEtale`, `isIso_shriekBaseChange_app_of_isOpenImmersion`,
`isIso_upperTimesBaseChange_app_of_isEtale`, `isIso_upperTimesBaseChange_app_of_isOpenImmersion`.
-/
@[paper GL26 "lem:neeman188" "(second part, (1))"]
theorem isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension
    (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom)
    (hXN : IsNoetherian B S hS hZ X.1) (hZN : IsNoetherian B S hS hZ Z.1)
    (hYN : IsNoetherian B S hS hZ Y.1) (hvf : IsFlat B S hS v.hom)
    (hftd : HasFiniteTorDimension f) (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  exact isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect hZ sq hg hgp hXN hZN hYN hvf
    (isPerfect_of_hasFiniteTorDimension hZ f hYN hfp.2.1.1 hftd) E

end General

/-- **Non-vacuity of Lemma 2.23, case (1), for a flat base change** (`lem:neeman188`),
unconditionally: over an affine, locally Noetherian base `S`, the square of identities of `h_S`
over `v = h(𝟙_S)` (flat) has `g = 𝟙_{h_S}` proper and `f = 𝟙_{h_S}` perfect, so it satisfies
every hypothesis of `isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`, whose conclusion
holds at every `E ∈ D_qc(h_S)`. -/
theorem upperTimesBaseChange_flat_perfect_nonVacuity (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (𝟙 (baseSpace B S hS)) (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom hZ (𝟙 (baseSpace B S hS)))
      (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1)
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      IsProperHom (𝟙 (baseSpace B S hS)) ∧
        Space.IsPerfect B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom ∧
        ∀ E : (Spaces.Dqc (baseSpace B S hS)).FullSubcategory,
          IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app E) := by
  obtain ⟨sq, hg, hN, hv, hp, hperf, -, -, -⟩ :=
    upperTimesBaseChange_etale_perfect_nonVacuity B S hS hZ
  exact ⟨sq, hg, hN, hv, hp, hperf, fun E =>
    isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect hZ sq hg hp hN hN hN hv hperf E⟩



end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isPerfect_pull_push_of_isCompactObject
open RelativeFM.SpacesVerified.Duality in
#print axioms isCompactObject_and_isWeakTriangulatedGenerator_pull_of_isOpenImmersion
open RelativeFM.SpacesVerified.Duality in
#print axioms isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect_of_isQuasiAffine
#print axioms
  RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_flat_perfect_nonVacuity
