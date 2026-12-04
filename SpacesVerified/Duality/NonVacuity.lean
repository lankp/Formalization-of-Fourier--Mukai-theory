/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Sigma
import SpacesVerified.Duality.BaseChange
import SpacesVerified.Duality.ProperRestriction
import SpacesVerified.Duality.UnboundedRestriction
import SpacesVerified.Duality.Independence
import SpacesVerified.Duality.Domination
import SpacesVerified.Duality.FlatBaseChange
import SpacesVerified.Duality.PerfectBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.IdentityMorphismProperties
import SpacesVerified.Duality.Rho
import SpacesVerified.Duality.RhoProper
import SpacesVerified.Duality.RhoComposite
import SpacesVerified.Duality.EtaleShriek
import SpacesVerified.Duality.Nagata
import SpacesVerified.Duality.ShriekBaseChange
import SpacesVerified.RelPerfect
import Spaces.LP26.NonVacuity
import SpacesVerified.Statements
import Spaces.Duality.NonVacuity
import Spaces.InternalHom.NonVacuity
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedKernelIdealSquareMapAgreement

/-!
# Non-vacuity of `SpacesVerified/Duality/`

CLAUDE.md, verification step 5: the hypotheses of `isIso_chi_of_perf_of_isNoethSepFpHom`,
`isIso_chi_and_isIso_sigma_of_perf`
and `isIso_upperTimesBaseChange_app_of_isAffine` (GL26 Lemmas 2.24, `lem:neeman189`, and 2.23,
`lem:neeman188`) are
jointly satisfiable, unconditionally.  Over an affine, locally Noetherian base scheme `S` (e.g.
`Spec k`), with `X` the base space `h_S`:

* `isIso_chi_and_isIso_sigma_of_perf_nonVacuity`: `f = 𝟙_X` is a 1-morphism of
  `(Sp/S)_{Noeth,sep,fp}` with the
  trivial compactification `𝟙 = 𝟙 ∘ 𝟙`, and `E = G = 0` (the zero object is perfect); the
  conclusions of `isIso_chi_and_isIso_sigma_of_perf` hold;
* `upperTimesBaseChange_open_nonVacuity`: the square of identities of `h_S`, with `g = 𝟙` proper
  between Noetherian spaces, `v = 𝟙` a quasi-compact open immersion and `E = 0 ∈ D^+_qc`, satisfies
  every hypothesis of `isIso_upperTimesBaseChange_app_of_isOpenImmersion`;
* `upperTimesBaseChange_isIso_nonVacuity`: the same square satisfies every hypothesis of
  `isIso_upperTimesBaseChange_app_of_isPerfect_pull` (including its perfectness hypothesis) and of
  `isIso_upperTimesBaseChange_app_of_isIso` (`f = 𝟙` is an isomorphism);
* `compactificationHom_nonVacuity`: a compactification of `𝟙_{h_S}` with the identity morphism
  of compactifications (the hypothesis of `upperShriekIsoOfHom`);
* `upperShriek_independence_nonVacuity`: the hypotheses of `nonempty_upperShriek_iso` and
  `exists_dominating_compactification` (a compactification of `𝟙_{h_S}`, `h_S` Noetherian);
* `upperTimesBaseChange_etale_nonVacuity`: the hypotheses of
  `isIso_upperTimesBaseChange_app_of_isEtale` (`v = h(𝟙_S)` étale and quasi-affine);
* `upperTimesBaseChange_open_perfect_nonVacuity`: the hypotheses of
  `isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect` (`v = 𝟙`, `f = 𝟙` perfect);
* `upperTimesBaseChange_etale_perfect_nonVacuity`: the hypotheses of
  `isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect` (`g = 𝟙_{h_S}` proper and perfect);
* `isIso_rho_app_of_dplusQc_nonVacuity`: a datum `RhoData (𝟙 h_S) (𝟙 h_S)` (trivial
  compactifications),
  with `ρ` invertible at `0 ∈ D^+_qc`;
* `isIso_rho_app_of_isProper_nonVacuity`: the same datum, with `g = 𝟙_{h_S}` proper; `ρ` is
  invertible
  at every `E ∈ D_qc` (`isIso_rho_app_of_isProper`);
* `isIso_rho_app_of_isProper_comp_nonVacuity`: the same datum, with `g ∘ f = 𝟙 ∘ 𝟙` proper; `ρ` is
  invertible at every `E ∈ D_qc` (`isIso_rho_app_of_isProper_comp`);
* `upperShriek_etale_nonVacuity`: `t = h(𝟙_S)` (étale, quasi-affine) with its trivial
  compactification and `E = 0` satisfy every hypothesis of `upperShriekIsoPullQcOfIsEtale`
  (Stacks 0FWI);
* `nagata_nonVacuity`: `𝟙_{h_S}` is separated and of finite type over the quasi-compact and
  quasi-separated `h_S`, the hypotheses of `nonempty_compactification` and `nonempty_rhoData`;
* `isIso_shriekBaseChange_app_nonVacuity`: the trivial compactification of `𝟙_{h_S}` with the
  squares of
  identities over `v = h(𝟙_S)` (étale, quasi-affine) and `v = 𝟙` (a quasi-compact open immersion)
  satisfies every hypothesis of `isIso_shriekBaseChange_app_of_isEtale` and
  `isIso_shriekBaseChange_app_of_isOpenImmersion` with
  `E = 0`;
* `isIso_upperTimesBaseChange_app_nonVacuity`: the square of identities over `v = h(𝟙_S)` (flat),
  with `g = 𝟙_X`
  proper, `X = h_S` Noetherian and affine, and `E = 0 ∈ D^+_qc`; the conclusion of
  `isIso_upperTimesBaseChange_app_of_isAffine` holds.

## Main results

* `isIso_chi_and_isIso_sigma_of_perf_nonVacuity`: Non-vacuity of Lemma 2.24 (`lem:neeman189`).
* `baseObj`: The base object `S → S` of the big fppf site, whose represented space is the base
  space.
* `isIso_upperTimesBaseChange_app_nonVacuity`: Non-vacuity of Lemma 2.23, second part, affine case
  (`lem:neeman188`).
* `upperTimesBaseChange_open_nonVacuity`: Non-vacuity of the `D^+` open-immersion case of Lemma 2.23
  (`lem:neeman188`, second part, case (2)).
* `upperTimesBaseChange_open_perfect_nonVacuity`: Non-vacuity of Lemma 2.23, case (1), for a
  quasi-compact open immersion and `f` perfect (`lem:neeman188`).
* `upperTimesBaseChange_isIso_nonVacuity`: Non-vacuity of the unbounded open-immersion case of Lemma
  2.23 (`lem:neeman188`, second part, case (1)).
* `compactificationHom_nonVacuity`: Non-vacuity of `upperShriekIsoOfHom`.
* `upperShriek_independence_nonVacuity`: Non-vacuity of the independence of the compactification.
* `upperTimesBaseChange_etale_nonVacuity`: Non-vacuity of the étale case of Lemma 2.23
  (`lem:neeman188`, second part, case (2)).
* `upperTimesBaseChange_etale_perfect_nonVacuity`: Non-vacuity of Lemma 2.23, case (1), along an
  étale chart, for `g` perfect (`lem:neeman188`).
* `isIso_rho_app_of_dplusQc_nonVacuity`: Non-vacuity of Lemma 2.21, case (4) (`lem:neeman186`).
* `isIso_shriekBaseChange_app_nonVacuity`: Non-vacuity of the `f^!` form of Lemma 2.23, case (2)
  (`lem:neeman188`).
* `isIso_rho_app_of_isProper_nonVacuity`: Non-vacuity of Lemma 2.21, case (2) (`lem:neeman186`).
* `isIso_rho_app_of_isProper_comp_nonVacuity`: Non-vacuity of Lemma 2.21, case (3)
  (`lem:neeman186`).
* `upperShriek_etale_nonVacuity`: Non-vacuity of Stacks 0FWI for spaces
  (`upperShriekIsoPullQcOfIsEtale`).
* `nagata_nonVacuity`: Non-vacuity of Nagata's theorem for spaces (`nonempty_compactification`,
  `nonempty_rhoData`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Non-vacuity of Lemma 2.24** (`lem:neeman189`), unconditionally: over an affine, locally
Noetherian base `S`, `f = 𝟙` on the base space is a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a
Nagata compactification, `E = 0` is perfect, and `χ(f,0,0)`, `σ(f,0,0)` are isomorphisms. -/
theorem isIso_chi_and_isIso_sigma_of_perf_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (hf : IsNoethSepFpHom hZ (𝟙 (baseSpace B S hS)))
      (c : Compactification (𝟙 (baseSpace B S hS))),
      Spaces.Perf _ (zeroQc (baseSpace B S hS)).obj ∧
        IsIso (chi (𝟙 _) hf.isQcqsHom (zeroQc _) (zeroQc _)) ∧
        IsIso (sigma c hf.noetherian_target.1 hf.noetherian_target.2.1 (zeroQc _) (zeroQc _)) := by
  obtain ⟨hf, -, ⟨c⟩⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS (tag06LT
      B S hS)
    (isQuasiCompactOfIsIso B S hS) (universallyClosedOfIsIso B S hS)
    (affineQuasiSeparated B S hS) hZ
  have h0 : Spaces.Perf _ (zeroQc (baseSpace B S hS)).obj := Perf_of_isZero (isZero_zero _)
  exact ⟨hf, c, h0, isIso_chi_and_isIso_sigma_of_perf hf c _ _ h0⟩

/-- The base object `S → S` of the big fppf site, whose represented space is the base space. -/
abbrev baseObj : BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))

instance [IsAffine S] : IsAffine ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)) :=
  inferInstanceAs (IsAffine S)

/-- **Non-vacuity of Lemma 2.23, second part, affine case** (`lem:neeman188`), unconditionally:
over an affine, locally Noetherian base `S`, the square of identities of `h_S` over
`v = h(𝟙_S)` satisfies every hypothesis of `isIso_upperTimesBaseChange_app_of_isAffine` with
`E = 0`. -/
theorem isIso_upperTimesBaseChange_app_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom hZ (𝟙 (baseSpace B S hS)))
      (hYqc : IsQuasiCompactSpace B S hS (baseSpace B S hS).1)
      (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1)
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      IsProperHom (𝟙 (baseSpace B S hS)) ∧
        IsNoetherian B S hS hZ (baseSpace B S hS).1 ∧
        DerivedCategoryB.IsBoundedBelow (zeroQc (baseSpace B S hS)).obj ∧
        IsIso ((upperTimesBaseChange sq hg hYqc hYqs hv).app (zeroQc _)) := by
  have hN := isNoetherianSpace_baseSpace B S hS (affineQuasiSeparated B S hS) hZ
  have hid : representedSpaceMap B S hS (𝟙 (baseObj B S hS)) = 𝟙 (baseSpace B S hS) :=
    representedSpaceMap_id B S hS _
  have sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
      (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) := by
    rw [hid]; exact IsPullback.of_id_fst
  have hf := isNoethSepFpHom_id hZ (isQuasiCompactOfIsIso B S hS) hN
  have hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom := by
    rw [hid]; exact isFlatId B S hS (baseSpace B S hS).2
  have hp : IsProperHom (𝟙 (baseSpace B S hS)) :=
    isProperHom_id B S hS (tag06LT B S hS) (isQuasiCompactOfIsIso B S hS)
      (universallyClosedOfIsIso B S hS) _
  have hE : DerivedCategoryB.IsBoundedBelow (zeroQc (baseSpace B S hS)).obj :=
    DerivedCategoryB.isBoundedBelow_of_isZero (isZero_zero _)
  exact ⟨sq, hf.isQcqsHom, hN.1, hN.2.1, hv, hp, hN, hE,
    isIso_upperTimesBaseChange_app_of_isAffine (𝟙 (baseObj B S hS)) sq hp hf.isQcqsHom hN hN.1
        hN.2.1 hv _ hE⟩

/-- **Non-vacuity of the `D^+` open-immersion case of Lemma 2.23** (`lem:neeman188`, second part,
case (2)), unconditionally: over an affine, locally Noetherian base `S`, the square of identities
of `h_S` satisfies every hypothesis of `isIso_upperTimesBaseChange_app_of_isOpenImmersion` with
`E = 0`. -/
theorem upperTimesBaseChange_open_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (𝟙 (baseSpace B S hS)))
      (hg : IsQcqsHom hZ (𝟙 (baseSpace B S hS)))
      (hYqc : IsQuasiCompactSpace B S hS (baseSpace B S hS).1)
      (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1)
      (hv : IsFlat B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom),
      IsProperHom (𝟙 (baseSpace B S hS)) ∧ IsNoetherian B S hS hZ (baseSpace B S hS).1 ∧
        IsOpenImmersion B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
        IsQuasiCompact B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
        DplusQc (baseSpace B S hS) (zeroQc (baseSpace B S hS)).obj ∧
        IsIso ((upperTimesBaseChange sq hg hYqc hYqs hv).app (zeroQc _)) := by
  have hN := isNoetherianSpace_baseSpace B S hS (affineQuasiSeparated B S hS) hZ
  have sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
      (𝟙 (baseSpace B S hS)) := IsPullback.of_id_fst
  have hf := isNoethSepFpHom_id hZ (isQuasiCompactOfIsIso B S hS) hN
  have hv : IsFlat B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom :=
    isFlatId B S hS (baseSpace B S hS).2
  have hp : IsProperHom (𝟙 (baseSpace B S hS)) :=
    isProperHom_id B S hS (tag06LT B S hS) (isQuasiCompactOfIsIso B S hS)
      (universallyClosedOfIsIso B S hS) _
  have hoi : IsOpenImmersion B S hS
      (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom :=
    LP26.isOpenImmersion_id (baseSpace B S hS)
  have hqc : IsQuasiCompact B S hS
      (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom :=
    hf.isQcqsHom.qc
  have hE : DplusQc (baseSpace B S hS) (zeroQc (baseSpace B S hS)).obj :=
    ⟨DerivedCategoryB.isBoundedBelow_of_isZero (isZero_zero _), (zeroQc _).property⟩
  exact ⟨sq, hf.isQcqsHom, hN.1, hN.2.1, hv, hp, hN, hoi, hqc, hE,
    isIso_upperTimesBaseChange_app_of_isOpenImmersion hZ sq hf.isQcqsHom hp hN hN hoi hqc hN.1
      hN.2.1 hv _ hE⟩

/-- **Non-vacuity of Lemma 2.23, case (1), for a quasi-compact open immersion and `f` perfect**
(`lem:neeman188`), unconditionally: over an affine, locally Noetherian base `S`, the square of
identities of `h_S` (`g = 𝟙` proper, `v = 𝟙` a quasi-compact open immersion, `f = 𝟙` perfect)
satisfies every hypothesis of `isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect`,
whose conclusion holds at every `E ∈ D_qc(h_S)`. -/
theorem upperTimesBaseChange_open_perfect_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (𝟙 (baseSpace B S hS)))
      (hg : IsQcqsHom hZ (𝟙 (baseSpace B S hS)))
      (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1)
      (hv : IsFlat B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom),
      IsProperHom (𝟙 (baseSpace B S hS)) ∧
        IsOpenImmersion B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
        IsQuasiCompact B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
        Space.IsPerfect B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom ∧
        ∀ E : (Spaces.Dqc (baseSpace B S hS)).FullSubcategory,
          IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app E) := by
  obtain ⟨sq, hg, -, -, hv, hp, hN, hoi, hqc, -, -⟩ := upperTimesBaseChange_open_nonVacuity B S hS
      hZ
  have hperf : Space.IsPerfect B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom :=
    isPerfect_of_isFlat_of_isLocallyOfFinitePresentation _ (isFlatId B S hS (baseSpace B S hS).2)
      (isLocallyOfFinitePresentation_id B S hS (baseSpace B S hS).2)
  exact ⟨sq, hg, hN, hv, hp, hoi, hqc, hperf, fun E =>
    isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect hZ sq hg hp hN hN hN hoi hqc hv
      hperf E⟩

/-- **Non-vacuity of the unbounded open-immersion case of Lemma 2.23** (`lem:neeman188`, second
part, case (1)), unconditionally: over an affine, locally Noetherian base `S`, the square of
identities of `h_S` satisfies every hypothesis of `isIso_upperTimesBaseChange_app_of_isPerfect_pull`
(its perfectness hypothesis included) and of `isIso_upperTimesBaseChange_app_of_isIso`. -/
theorem upperTimesBaseChange_isIso_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (𝟙 (baseSpace B S hS)))
      (hg : IsQcqsHom hZ (𝟙 (baseSpace B S hS)))
      (hYqc : IsQuasiCompactSpace B S hS (baseSpace B S hS).1)
      (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1)
      (hv : IsFlat B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom),
      IsProperHom (𝟙 (baseSpace B S hS)) ∧ IsNoetherian B S hS hZ (baseSpace B S hS).1 ∧
        IsOpenImmersion B S hS
          (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
        IsQuasiCompact B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
        IsIso (𝟙 (baseSpace B S hS)) ∧
        (∀ c : Space.QuasicoherentDerivedCategory.{u, u} B S hS (baseSpace B S hS).1
            (baseSpace B S hS).2, IsCompactObject.{u} c →
          Spaces.Perf (baseSpace B S hS) ((pull (𝟙 (baseSpace B S hS))).obj
            ((pushQc (𝟙 (baseSpace B S hS)) hg.qc hg.qs).obj c).obj)) ∧
        IsIso ((upperTimesBaseChange sq hg hYqc hYqs hv).app (zeroQc _)) := by
  obtain ⟨sq, hg, hYqc, hYqs, hv, hp, hN, hoi, hqc, -, -⟩ :=
    upperTimesBaseChange_open_nonVacuity B S hS hZ
  have hperf := isPerfect_pull_push_of_isIso hZ sq hg hv (inferInstance : IsIso (𝟙 _))
  exact ⟨sq, hg, hYqc, hYqs, hv, hp, hN, hoi, hqc, inferInstance, hperf,
    isIso_upperTimesBaseChange_app_of_isIso hZ sq hg hp hN hN hoi hqc hYqc hYqs hv inferInstance _⟩

/-- **Non-vacuity of `upperShriekIsoOfHom`**, unconditionally: over an affine, locally
Noetherian base `S`, `𝟙_{h_S}` has a compactification `c` (Noetherian target, quasi-compact and
quasi-separated source) with a morphism of compactifications `c ⟶ c` (the identity). -/
theorem compactificationHom_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsNoetherian B S hS hZ (baseSpace B S hS).1 ∧
      ∃ c : Compactification (𝟙 (baseSpace B S hS)), Nonempty (CompactificationHom c c) := by
  obtain ⟨hf, -, ⟨c⟩⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS (tag06LT
      B S hS)
    (isQuasiCompactOfIsIso B S hS) (universallyClosedOfIsIso B S hS)
    (affineQuasiSeparated B S hS) hZ
  refine ⟨hf.noetherian_target, c, ⟨{
    q := 𝟙 _
    isProper_q := isProperHom_id B S hS (tag06LT B S hS) (isQuasiCompactOfIsIso B S hS)
      (universallyClosedOfIsIso B S hS) _
    comm_p := Category.id_comp _
    isPullback := IsPullback.of_id_snd }⟩⟩

/-- **Non-vacuity of the independence of the compactification**, unconditionally: over an affine,
locally Noetherian base `S`, `𝟙_{h_S}` is quasi-compact and has a compactification, and `h_S` is
Noetherian (the hypotheses of `nonempty_upperShriek_iso` and
`exists_dominating_compactification`, with `c₁ = c₂`). -/
theorem upperShriek_independence_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsNoetherian B S hS hZ (baseSpace B S hS).1 ∧
      IsQuasiCompact B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
      Nonempty (Compactification (𝟙 (baseSpace B S hS))) := by
  obtain ⟨hf, -, hc⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS (tag06LT B
      S hS)
    (isQuasiCompactOfIsIso B S hS) (universallyClosedOfIsIso B S hS)
    (affineQuasiSeparated B S hS) hZ
  exact ⟨hf.noetherian_target, hf.isQcqsHom.qc, hc⟩

/-- **Non-vacuity of the étale case of Lemma 2.23** (`lem:neeman188`, second part, case (2)),
unconditionally: over an affine, locally Noetherian base `S`, the square of identities of `h_S`
over `v = h(𝟙_S)` (étale and quasi-affine, `isQuasiAffineHom_of_isEtale_of_isAffine`) satisfies
every hypothesis of `isIso_upperTimesBaseChange_app_of_isEtale` with `E = 0`. -/
theorem upperTimesBaseChange_etale_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom hZ (𝟙 (baseSpace B S hS)))
      (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1)
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      IsProperHom (𝟙 (baseSpace B S hS)) ∧
        IsEtale B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom ∧
        Statements.IsQuasiAffineHom (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) ∧
        DplusQc (baseSpace B S hS) (zeroQc (baseSpace B S hS)).obj ∧
        IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app (zeroQc _)) := by
  have hN := isNoetherianSpace_baseSpace B S hS (affineQuasiSeparated B S hS) hZ
  have hid : representedSpaceMap B S hS (𝟙 (baseObj B S hS)) = 𝟙 (baseSpace B S hS) :=
    representedSpaceMap_id B S hS _
  have sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
      (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) := by
    rw [hid]; exact IsPullback.of_id_fst
  have hf := isNoethSepFpHom_id hZ (isQuasiCompactOfIsIso B S hS) hN
  have hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom := by
    rw [hid]; exact isFlatId B S hS (baseSpace B S hS).2
  have hét : IsEtale B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom := by
    rw [hid]
    exact isEtale_of_isOpenImmersion B S hS (LP26.isOpenImmersion_id (baseSpace B S hS))
  have hqa : Statements.IsQuasiAffineHom (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) :=
    isQuasiAffineHom_of_isEtale_of_isAffine hZ hN.2.1 (baseObj B S hS) _ inferInstance hét
  have hp : IsProperHom (𝟙 (baseSpace B S hS)) :=
    isProperHom_id B S hS (tag06LT B S hS) (isQuasiCompactOfIsIso B S hS)
      (universallyClosedOfIsIso B S hS) _
  have hE : DplusQc (baseSpace B S hS) (zeroQc (baseSpace B S hS)).obj :=
    ⟨DerivedCategoryB.isBoundedBelow_of_isZero (isZero_zero _), (zeroQc _).property⟩
  exact ⟨sq, hf.isQcqsHom, hN, hv, hp, hét, hqa, hE,
    isIso_upperTimesBaseChange_app_of_isEtale hZ sq hf.isQcqsHom hp hN hN hN hét hqa hv _ hE⟩

/-- **Non-vacuity of Lemma 2.23, case (1), along an étale chart, for `g` perfect**
(`lem:neeman188`), unconditionally: over an affine, locally Noetherian base `S`, the square of
identities of `h_S` over `v = h(𝟙_S)` has `g = 𝟙_{h_S}` proper and perfect (flat and locally of
finite presentation) and `v` étale and quasi-affine, so it satisfies every hypothesis of
`isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect`, whose conclusion holds at every
`E ∈ D_qc(h_S)`. -/
theorem upperTimesBaseChange_etale_perfect_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom hZ (𝟙 (baseSpace B S hS)))
      (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1)
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      IsProperHom (𝟙 (baseSpace B S hS)) ∧ Space.IsPerfect B S hS (𝟙 (baseSpace B S hS) : baseSpace
          B S hS ⟶ _).hom ∧
        IsEtale B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom ∧
        Statements.IsQuasiAffineHom (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) ∧
        ∀ E : (Spaces.Dqc (baseSpace B S hS)).FullSubcategory,
          IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app E) := by
  obtain ⟨sq, hg, hN, hv, hp, hét, hqa, -, -⟩ := upperTimesBaseChange_etale_nonVacuity B S hS hZ
  have hperf : Space.IsPerfect B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom :=
    isPerfect_of_isFlat_of_isLocallyOfFinitePresentation _ (isFlatId B S hS (baseSpace B S hS).2)
      (isLocallyOfFinitePresentation_id B S hS (baseSpace B S hS).2)
  exact ⟨sq, hg, hN, hv, hp, hperf, hét, hqa, fun E =>
    isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect hZ sq hg hp hperf hN hN hN hét hqa hv E⟩

/-- **Non-vacuity of Lemma 2.21, case (4)** (`lem:neeman186`), unconditionally: over an affine,
locally Noetherian base `S`, `f = g = 𝟙_{h_S}` with the trivial compactifications is a datum for
`ρ`, `h_S` is Noetherian, and `ρ` is invertible at `0 ∈ D^+_qc`. -/
theorem isIso_rho_app_of_dplusQc_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (D : RhoData (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)))
      (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1),
      DplusQc (baseSpace B S hS) (zeroQc (baseSpace B S hS)).obj ∧
        IsIso ((rho D hN hN).app (zeroQc _)) := by
  have hN := isNoetherianSpace_baseSpace B S hS (affineQuasiSeparated B S hS) hZ
  have hp : IsProperHom (𝟙 (baseSpace B S hS)) :=
    isProperHom_id B S hS (tag06LT B S hS) (isQuasiCompactOfIsIso B S hS)
      (universallyClosedOfIsIso B S hS) _
  let c := Compactification.ofProper (𝟙 (baseSpace B S hS)) hp
  have hp' : IsProper B S hS (c.p ≫ c.j).hom := by
    change IsProper B S hS (𝟙 (baseSpace B S hS) ≫ 𝟙 (baseSpace B S hS)).hom
    rw [Category.id_comp]
    exact hp
  let D : RhoData (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) :=
    ⟨c, c, Compactification.ofProper _ hp'⟩
  have hE : DplusQc (baseSpace B S hS) (zeroQc (baseSpace B S hS)).obj :=
    ⟨DerivedCategoryB.isBoundedBelow_of_isZero (isZero_zero _), (zeroQc _).property⟩
  exact ⟨D, hN, hE, isIso_rho_app_of_dplusQc D hN hN _ hE⟩

/-- **Non-vacuity of the `f^!` form of Lemma 2.23, case (2)** (`lem:neeman188`), unconditionally:
over an affine, locally Noetherian base `S`, `f = 𝟙_{h_S}` with its trivial compactification and
the squares of identities over `v = h(𝟙_S)` (étale, quasi-affine) and over `v = 𝟙` (a quasi-compact
open immersion) satisfy every hypothesis of `isIso_shriekBaseChange_app_of_isEtale` and of
`isIso_shriekBaseChange_app_of_isOpenImmersion` with `E = 0`. -/
theorem isIso_shriekBaseChange_app_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (c : Compactification (𝟙 (baseSpace B S hS)))
      (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1),
      (∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
          (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
        (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
        IsEtale B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom ∧
          Statements.IsQuasiAffineHom (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) ∧
          DplusQc (baseSpace B S hS) (zeroQc (baseSpace B S hS)).obj ∧
          IsIso ((shriekBaseChange sq c hN hN hv).app (zeroQc _))) ∧
      (∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
          (𝟙 (baseSpace B S hS)))
        (hv : IsFlat B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom),
        IsOpenImmersion B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
          IsQuasiCompact B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
          IsIso ((shriekBaseChange sq c hN hN hv).app (zeroQc _))) := by
  obtain ⟨sq, -, hN, hv, hp, hét, hqa, hE, -⟩ := upperTimesBaseChange_etale_nonVacuity B S hS hZ
  obtain ⟨sq', -, -, -, hv', -, -, hoi, hqc, hE', -⟩ :=
    upperTimesBaseChange_open_nonVacuity B S hS hZ
  let c := Compactification.ofProper (𝟙 (baseSpace B S hS)) hp
  exact ⟨c, hN, ⟨sq, hv, hét, hqa, hE, isIso_shriekBaseChange_app_of_isEtale sq c hN hN hv hét hqa _
      hE⟩,
    ⟨sq', hv', hoi, hqc, isIso_shriekBaseChange_app_of_isOpenImmersion sq' c hN hN hv' hoi hqc _
        hE'⟩⟩

/-- **Non-vacuity of Lemma 2.21, case (2)** (`lem:neeman186`), unconditionally: over an affine,
locally Noetherian base `S`, `f = g = 𝟙_{h_S}` with the trivial compactifications is a datum for
`ρ` with `g` proper and `h_S` Noetherian, and `ρ` is invertible at every `E ∈ D_qc`. -/
theorem isIso_rho_app_of_isProper_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (D : RhoData (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)))
      (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1),
      IsProper B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
        ∀ E : (Spaces.Dqc (baseSpace B S hS)).FullSubcategory, IsIso ((rho D hN hN).app E) := by
  have hN := isNoetherianSpace_baseSpace B S hS (affineQuasiSeparated B S hS) hZ
  have hp : IsProperHom (𝟙 (baseSpace B S hS)) :=
    isProperHom_id B S hS (tag06LT B S hS) (isQuasiCompactOfIsIso B S hS)
      (universallyClosedOfIsIso B S hS) _
  let c := Compactification.ofProper (𝟙 (baseSpace B S hS)) hp
  have hp' : IsProper B S hS (c.p ≫ c.j).hom := by
    change IsProper B S hS (𝟙 (baseSpace B S hS) ≫ 𝟙 (baseSpace B S hS)).hom
    rw [Category.id_comp]
    exact hp
  let D : RhoData (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) :=
    ⟨c, c, Compactification.ofProper _ hp'⟩
  exact ⟨D, hN, hp, fun E => isIso_rho_app_of_isProper D hN hN hp E⟩

/-- **Non-vacuity of Lemma 2.21, case (3)** (`lem:neeman186`), unconditionally: over an affine,
locally Noetherian base `S`, `f = g = 𝟙_{h_S}` with the trivial compactifications is a datum for
`ρ` with `g ∘ f` proper and `h_S` Noetherian, and `ρ` is invertible at every `E ∈ D_qc`. -/
theorem isIso_rho_app_of_isProper_comp_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (D : RhoData (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)))
      (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1),
      IsProper B S hS (𝟙 (baseSpace B S hS) ≫ 𝟙 (baseSpace B S hS) :
        baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
        ∀ E : (Spaces.Dqc (baseSpace B S hS)).FullSubcategory, IsIso ((rho D hN hN).app E) := by
  obtain ⟨D, hN, hp, -⟩ := isIso_rho_app_of_isProper_nonVacuity B S hS hZ
  have hp' : IsProper B S hS (𝟙 (baseSpace B S hS) ≫ 𝟙 (baseSpace B S hS) :
      baseSpace B S hS ⟶ baseSpace B S hS).hom := by
    rw [Category.id_comp]; exact hp
  exact ⟨D, hN, hp', fun E => isIso_rho_app_of_isProper_comp D hN hN hp' E⟩

/-- **Non-vacuity of Stacks 0FWI for spaces** (`upperShriekIsoPullQcOfIsEtale`), unconditionally:
over an affine, locally Noetherian base `S`, `t = h(𝟙_S)` is étale and quasi-affine, has a
compactification, `h_S` is Noetherian, and `E = 0 ∈ D^+_qc`. -/
theorem upperShriek_etale_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1)
      (c : Compactification (representedSpaceMap B S hS (𝟙 (baseObj B S hS)))),
      IsEtale B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom ∧
        Statements.IsQuasiAffineHom (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) ∧
        DplusQc (baseSpace B S hS) (zeroQc (baseSpace B S hS)).obj ∧
        Nonempty ((upperShriek c hN.1 hN.2.1).obj (zeroQc _) ≅
          (pullQc (representedSpaceMap B S hS (𝟙 (baseObj B S hS)))).obj (zeroQc _)) := by
  obtain ⟨-, -, hN, -, hp, hét, hqa, hE, -⟩ := upperTimesBaseChange_etale_nonVacuity B S hS hZ
  have hid : representedSpaceMap B S hS (𝟙 (baseObj B S hS)) = 𝟙 (baseSpace B S hS) :=
    representedSpaceMap_id B S hS _
  have hp' : IsProper B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom := by
    rw [hid]; exact hp
  let c := Compactification.ofProper _ hp'
  exact ⟨hN, c, hét, hqa, hE, ⟨upperShriekIsoPullQcOfIsEtale _ hN hN c hét hqa _ hE⟩⟩

/-- **Non-vacuity of Nagata's theorem for spaces** (`nonempty_compactification`,
`nonempty_rhoData`), unconditionally: over an affine, locally Noetherian base `S`, `𝟙_{h_S}` is
separated and of finite type and `h_S` is quasi-compact and quasi-separated. -/
theorem nagata_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (baseSpace B S hS).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1 ∧
      IsSeparated B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
      IsFiniteType B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom ∧
      Nonempty (RhoData (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))) := by
  have hN := isNoetherianSpace_baseSpace B S hS (affineQuasiSeparated B S hS) hZ
  have hsep : IsSeparated B S hS
      (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom :=
    isSeparated_of_isIso B S hS _
  have hft : IsFiniteType B S hS
      (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ baseSpace B S hS).hom :=
    ⟨tag06LT B S hS _ (isEtale_of_isIso B S hS _), isQuasiCompactOfIsIso B S hS _⟩
  exact ⟨hN.1, hN.2.1, hsep, hft,
    nonempty_rhoData hZ _ _ hN.1 hN.2.1 hN.1 hN.2.1 hsep hft hsep hft⟩

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isIso_chi_and_isIso_sigma_of_perf_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_open_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_isIso_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.compactificationHom_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.upperShriek_independence_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_etale_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.isIso_rho_app_of_dplusQc_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.isIso_shriekBaseChange_app_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.isIso_rho_app_of_isProper_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.isIso_rho_app_of_isProper_comp_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.upperShriek_etale_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.nagata_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_etale_perfect_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_open_perfect_nonVacuity
