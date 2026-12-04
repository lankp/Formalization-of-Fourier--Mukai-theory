/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Projective
import SpacesVerified.Duality.Nagata
import SpacesVerified.Duality.ShriekBounded
import SpacesVerified.RelPerfect
import SpacesVerified.Duality.EtaleShriek
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartFppfDescent
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleMorphisms
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeProperties
import Spaces.Reflexive.Involution
import SpacesVerified.QuasiPerfectRest
import SpacesVerified.LP26Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentSectionApproximation
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.SpecialCoverings

/-!
# GL26 Lemma 5.15 over algebraic spaces: `f^!` preserves `D^+_coh`

Guisado Villalgordo–Lank (GL26), **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`): for
`f : Y ⟶ X` a separated morphism of finite presentation between Noetherian algebraic spaces,
`f^! D^+_coh(X) ⊆ D^+_coh(Y)`.

`upperShriekPreservesDplusCohStatement_holds` proves
`Reflexive.UpperShriekPreservesDplusCohStatement` (the form consumed by GL26 Lemma 8.5): for every
compactification `c` of `f` (`f^! = Lj^*p^×`) and `E ∈ D^+_coh(X)`, `f^!E ∈ D^+_coh(Y)`, with
`D^+_coh` stated through the cohomology sheaves (`Spaces.Coherence.DplusCoh`).

The proof is the paper's, over affine étale charts (`s : U ⟶ X`, `t : V ⟶ Y ×_X U`):
* `exists_noetherian_chart`: affine étale charts, surjective, of a Noetherian space;
* Lemma 2.23 (`isIso_shriekBaseChange_app_of_isEtale`) for `s`; Stacks 07UB (`Spaces.Coherence`) for
  `Ls^*` and
  for the descent along `s' ∘ t`;
* `dplusCoh_pull_chart_upperShriek`: on the chart `V`, `Lt^*f'^! ≅ t^!f'^!` (Stacks 0FWI,
  `upperShriekIsoPullQcOfIsEtale`) `≅ (f' ∘ t)^!` (Lemma 2.21 case (4), `isIso_rho_app_of_dplusQc`,
  with
  the data from Nagata, `nonempty_compactification`), and `(f' ∘ t)^!` preserves `D^+_coh` for a
  compactification by a projective scheme (`exists_compactification_dplusCoh_upperShriek`: Stacks
  0E6E, 0AU1), hence for every one (`nonempty_upperShriek_iso`).

Inputs discharged here: `CoherentEtaleChartInput` (`coherentEtaleChart`, AxiomMath's
`isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`, verbatim); `CoherentPullbackInput`
is `coherentPullback` (`Projective.lean`).  Nothing is assumed: every input is an AxiomMath theorem.

## Main results

* `coherentEtaleChart`: `CoherentEtaleChartInput`, discharged (Stacks 07UB (1) ⇔ (5)).
* `exists_affine_surjective_chart`: An affine étale chart surjective on points.
* `exists_noetherian_chart`: Chart data.
* `nonempty_compactification_p_comp_j`: The third compactification in the data defining `ρ`: for
  compactifications `c₁` of `f` and `c₂` of `g` with …
* `dplusCoh_pull_chart_upperShriek`: The chart step of Lemma 5.15.
* `upperShriekPreservesDplusCohStatement_holds`: GL26 Lemma 5.15
  (`lem:upper_shriek_coherent_cohomology`).
-/
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **`CoherentEtaleChartInput`, discharged** (Stacks 07UB (1) ⇔ (5)): AxiomMath's
`isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`, verbatim. -/
theorem coherentEtaleChart : Spaces.Coherence.CoherentEtaleChartInput B S hS :=
  fun X _ U hsurj M hM h => isCoherent_of_isCoherent_etaleModulePullback_chartToSpace B S hS X U
    hsurj M hM h

/-- **An affine étale chart surjective on points** of a quasi-compact algebraic space
(Stacks 03H6 for quasi-compact spaces: AxiomMath's
`isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`). -/
theorem exists_affine_surjective_chart (X : AlgebraicSpaces B S hS)
    (hX : IsQuasiCompactSpace B S hS X.1) :
    ∃ U : SmallEtale B S hS X.1, IsSurjective B S hS U.1.hom ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) := by
  obtain ⟨W, c, hW, hcs, hce⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  exact ⟨⟨CostructuredArrow.mk c, presheaf_etale_of_isEtale B S hS hce⟩,
    isSurjective_of_presheafSurjective B S hS c hcs, hW⟩

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- **Chart data**: a Noetherian algebraic space has an étale chart, surjective on points, by an
affine Noetherian scheme; the chart map is quasi-affine. -/
theorem exists_noetherian_chart (X : AlgebraicSpaces B S hS) (hXN : IsNoetherian B S hS hZ X.1) :
    ∃ U : SmallEtale B S hS X.1, IsSurjective B S hS U.1.hom ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) ∧
      IsNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) ∧
      IsNoetherian B S hS hZ (chartSpace B S hS X U).1 ∧
      Statements.IsQuasiAffineHom (chartToSpace B S hS X U) := by
  obtain ⟨U, hsurj, haff⟩ := exists_affine_surjective_chart X hXN.1
  have hLN : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun T : Scheme.{u} => IsLocallyNoetherian T)
      X.2).1 hXN.2.2 U.1.left U.1.hom U.2
  have := haff
  have := hLN
  have hN : IsNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) := {}
  refine ⟨U, hsurj, haff, hN, ⟨isQuasiCompactSpace_yoneda_obj B S hS
      (inferInstanceAs (CompactSpace ((BigFppfOver.toScheme B S hS).obj U.1.left))),
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS hZ _).2
      (inferInstanceAs (QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U.1.left))),
    hasEtaleLocalProperty_of_representable B S hS _ _ U.1.left (Iso.refl _) hLN⟩,
    isQuasiAffineHom_of_isEtale_of_isAffine hZ hXN.2.1 U.1.left _ haff
      (isEtale_chartToSpace B S hS X U)⟩

/-- The third compactification in the data defining `ρ`: for compactifications `c₁` of `f` and
`c₂` of `g` with qcqs targets, `p₁ ∘ j₂` (separated and of finite type) has a compactification
(Stacks 0F4D). -/
theorem nonempty_compactification_p_comp_j {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y}
    {g : Y ⟶ X} (c₁ : Compactification f) (c₂ : Compactification g)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    Nonempty (Compactification (c₁.p ≫ c₂.j)) := by
  have h₂ := qcqs_compactification_space hZ c₂ hXqc hXqs
  have hj₂sep : IsSeparated B S hS c₂.j.hom :=
    isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS c₂.isOpenImmersion_j)
  have hj₂ft : IsFiniteType B S hS c₂.j.hom :=
    ⟨tag06LT B S hS _ (isEtale_of_isOpenImmersion B S hS c₂.isOpenImmersion_j),
      isQuasiCompact_of_isQuasiCompactSpace B S hS hZ c₂.space.2 h₂.2 hYqc c₂.j.hom⟩
  exact nonempty_compactification hZ (c₁.p ≫ c₂.j) h₂.1 h₂.2
    (isSeparated_comp B S hS c₁.p.hom c₂.j.hom c₁.isProper_p.1 hj₂sep)
    (isFiniteType_comp B S hS c₁.space.2 Y.2 c₂.space.2 c₁.p.hom c₂.j.hom c₁.isProper_p.2.1 hj₂ft)

/-- **The chart step of Lemma 5.15**: for `f' : Y' ⟶ h_{T_U}` separated and locally of finite type
from a Noetherian space to an affine Noetherian scheme, a compactification `c` of `f'`,
`F ∈ D^+_coh(h_{T_U})` and an affine étale chart `t : V ⟶ Y'` (quasi-affine) with `V` Noetherian,
`Lt^*(f'^!F) ∈ D^+_coh(V)`: `Lt^*f'^!F ≅ t^!f'^!F` (Stacks 0FWI) `≅ (f' ∘ t)^!F` (`ρ`, Lemma 2.21
case (4)), and `f' ∘ t` is a morphism of finite type between affine Noetherian schemes, for which
`exists_compactification_dplusCoh_upperShriek` and the independence of the compactification
apply. -/
theorem dplusCoh_pull_chart_upperShriek {Y' : AlgebraicSpaces B S hS} {TU : BigFppfOver B S hS}
    {f' : Y' ⟶ representedSpace TU} [IsAffine ((BigFppfOver.toScheme B S hS).obj TU)]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj TU)]
    (hUN : IsNoetherian B S hS hZ (representedSpace TU).1) (hY'N : IsNoetherian B S hS hZ Y'.1)
    (hft : IsLocallyOfFiniteType B S hS f'.hom) (cB : Compactification f')
    (F : (Spaces.Dqc (representedSpace TU)).FullSubcategory)
    (hF : Spaces.Coherence.DplusCoh (representedSpace TU) F.obj) (Ut : SmallEtale B S hS Y'.1)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj Ut.1.left)]
    (hVN : IsNoetherian B S hS hZ (chartSpace B S hS Y' Ut).1)
    (hqa : Statements.IsQuasiAffineHom (chartToSpace B S hS Y' Ut)) :
    Spaces.Coherence.DplusCoh (chartSpace B S hS Y' Ut)
      ((pullQc (chartToSpace B S hS Y' Ut)).obj ((upperShriek cB hUN.1 hUN.2.1).obj F)).obj := by
  let tV := chartToSpace B S hS Y' Ut
  have hét : IsEtale B S hS tV.hom := isEtale_chartToSpace B S hS Y' Ut
  let G := (upperShriek cB hUN.1 hUN.2.1).obj F
  have hG : DplusQc Y' G.obj := dplusQc_upperShriek cB hUN F ⟨hF.1, F.property⟩
  -- `f' ∘ t` is represented by a morphism of the site
  let g : Ut.1.left ⟶ TU := yoneda.preimage (tV ≫ f').hom
  have hg : representedSpaceMap B S hS g = tV ≫ f' :=
    ObjectProperty.hom_ext _ (yoneda.map_preimage _)
  have hgsep : IsSeparated B S hS (tV ≫ f').hom := by
    rw [← hg]
    exact (isSeparated_yoneda_map_iff B S hS g).2 inferInstance
  have htsep : IsSeparated B S hS tV.hom := isSeparated_of_comp B S hS tV.hom f'.hom hgsep
  have htft : IsFiniteType B S hS tV.hom :=
    ⟨tag06LT B S hS _ hét,
      isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y'.2 hY'N.2.1 hVN.1 tV.hom⟩
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) := by
    have h := isLocallyOfFiniteType_comp' B S hS tV.hom f'.hom Y'.2 (representedSpace TU).2
      htft.1 hft
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← hg] at h
    exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      isEtaleLocalOnSourceAndTarget_locallyOfFiniteType g).1 h
  -- `t^!` through a Nagata compactification, `ρ(t, f')`
  let ct := (nonempty_compactification hZ tV hY'N.1 hY'N.2.1 htsep htft).some
  let c₃ := (nonempty_compactification_p_comp_j hZ ct cB hY'N.1 hUN.1 hUN.2.1).some
  let D : RhoData tV f' := ⟨ct, cB, c₃⟩
  have hρ := isIso_rho_app_of_dplusQc D hUN hY'N F ⟨hF.1, F.property⟩
  let e2 := upperShriekIsoPullQcOfIsEtale tV hY'N hVN ct hét hqa G hG
  -- a compactification of `f' ∘ t` along which `D^+_coh` is preserved
  have key : ∀ (φ : chartSpace B S hS Y' Ut ⟶ representedSpace TU)
      (_ : representedSpaceMap B S hS g = φ), ∃ c : Compactification φ,
        Spaces.Coherence.DplusCoh (chartSpace B S hS Y' Ut)
          ((upperShriek c hUN.1 hUN.2.1).obj F).obj := by
    intro φ hφ
    subst hφ
    exact exists_compactification_dplusCoh_upperShriek hZ g hUN.1 hUN.2.1 F hF
  obtain ⟨c'', hc''⟩ := key _ hg
  obtain ⟨eI⟩ := nonempty_upperShriek_iso D.comp c'' hUN hVN.1 hVN.2.1
  exact dplusCoh_of_iso ((ObjectProperty.ι _).mapIso
    ((eI.app F).symm ≪≫ @asIso _ _ _ _ ((rho D hUN hY'N).app F) hρ ≪≫ e2)) hc''

/-- **GL26 Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`), over algebraic spaces: for a
separated morphism of finite presentation `f : Y ⟶ X` of Noetherian algebraic spaces and any
compactification `c` of `f`, `f^! = Lj^*p^×` maps `D^+_coh(X)` into `D^+_coh(Y)`.  This is
exactly `Reflexive.UpperShriekPreservesDplusCohStatement` (the premise of GL26 Lemma 8.5,
`isIso_reflexMap_and_isDerivedReflexive_upperShriek`).

Proof (the paper's): `s : U ⟶ X` an affine étale chart, surjective; `Y' = Y ×_X U`; `t : V ⟶ Y'`
an affine étale chart, surjective.  `Ls'^*f^!E ≅ f'^!Ls^*E` (Lemma 2.23,
`isIso_shriekBaseChange_app_of_isEtale`),
`Ls^*E ∈ D^+_coh(U)` (Stacks 07UB), `Lt^*f'^!Ls^*E ∈ D^+_coh(V)` (`dplusCoh_pull_chart_upperShriek`:
Stacks 0FWI, Lemma 2.21 case (4), Stacks 0E6E and 0AU1 on the affine chart, the independence of
the compactification), and `s' ∘ t` is an étale chart of `Y`, surjective, along which `D^+_coh`
descends (Stacks 07UB). -/
@[paper GL26 "lem:upper_shriek_coherent_cohomology"]
theorem upperShriekPreservesDplusCohStatement_holds :
    Reflexive.UpperShriekPreservesDplusCohStatement hZ (tag08FA B S hS) (tag08F4 B S hS)
    (tag0E55 B S hS) (quasiCompactSource B S hS) := by
  intro Y X f hf c E hE
  have hXN : IsNoetherian B S hS hZ X.1 := hf.noetherian_target
  have hYN : IsNoetherian B S hS hZ Y.1 := hf.noetherian_source
  obtain ⟨Us, hUsurj, hUaff, hUN0, hUN, hsqa⟩ := exists_noetherian_chart hZ X hXN
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj Us)) :=
    hUaff
  have : IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj Us)) :=
    hUN0
  let s := chartToSpace B S hS X Us
  have hsét : IsEtale B S hS s.hom := isEtale_chartToSpace B S hS X Us
  have hsf : IsFlat B S hS s.hom := isFlat_of_isEtale B S hS hsét
  have sq := IsPullback.of_hasPullback f s
  let cB := compactificationBaseChange sq c
  let F := (pullQc s).obj E
  have hF : Spaces.Coherence.DplusCoh (chartSpace B S hS X Us) F.obj :=
    Spaces.Coherence.dplusCoh_pull_of_isFlat (flatPullbackExact B S hS) (coherentOfIso B S hS)
      (coherentPullback B S hS) s hsf hUN.2.2 hE
  have h23 := isIso_shriekBaseChange_app_of_isEtale sq c hXN hUN hsf hsét hsqa E ⟨hE.1, E.property⟩
  -- `Y' = Y ×_X U` is Noetherian and `f' : Y' ⟶ U` is locally of finite type
  have hsnd : IsQcqsHom hZ (pullback.snd f s) :=
    isQcqsHom_of_isPullback sq hf.isQcqsHom hUN.1 hUN.2.1
  have hfLFT : IsLocallyOfFiniteType B S hS f.hom :=
    isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.finitePresentation.1
  have hsndLFT : IsLocallyOfFiniteType B S hS (pullback.snd f s).hom := by
    have := isLocallyOfFiniteType_isStableUnderBaseChange B S hS
    exact MorphismProperty.of_isPullback (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (φ : F ⟶ G) =>
      IsLocallyOfFiniteType B S hS φ.hom) sq hfLFT
  have hY'N : IsNoetherian B S hS hZ (pullback f s).1 :=
    ⟨hsnd.srcQc, hsnd.srcQs, isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (pullback f s).2
      (chartSpace B S hS X Us).2 (pullback.snd f s).hom hsndLFT hUN.2.2⟩
  -- an affine chart of `Y'`
  obtain ⟨Ut, htsurj, htaff, htN0, hVN, htqa⟩ := exists_noetherian_chart hZ (pullback f s) hY'N
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS (pullback f s).1).obj Ut)) := htaff
  have := htaff
  let tV := chartToSpace B S hS (pullback f s) Ut
  have h1 := dplusCoh_pull_chart_upperShriek hZ (f' := pullback.snd f s) hUN hY'N hsndLFT cB F hF
    Ut hVN htqa
  have h2 : Spaces.Coherence.DplusCoh (chartSpace B S hS (pullback f s) Ut)
      ((pullQc tV).obj ((pullQc (pullback.fst f s)).obj
        ((upperShriek c hXN.1 hXN.2.1).obj E))).obj :=
    dplusCoh_of_iso ((ObjectProperty.ι _).mapIso ((pullQc tV).mapIso
      (@asIso _ _ _ _ ((shriekBaseChange sq c hXN hUN hsf).app E) h23)).symm) h1
  -- `s' ∘ t` is an étale chart of `Y`, surjective
  let w := tV ≫ pullback.fst f s
  have hwét : IsEtale B S hS w.hom :=
    isEtale_comp B S hS (isEtale_chartToSpace B S hS (pullback f s) Ut)
      (isEtale_of_isPullback B S hS _ _ _ _ sq.flip hsét)
  have hwsurj : IsSurjective B S hS w.hom :=
    isSurjective_comp B S hS htsurj (isSurjective_of_isPullback B S hS sq.flip hUsurj)
  let Uy : SmallEtale B S hS Y.1 :=
    ⟨CostructuredArrow.mk w.hom, presheaf_etale_of_isEtale B S hS hwét⟩
  have h3 : Spaces.Coherence.DplusCoh (chartSpace B S hS Y Uy)
      ((pull (chartToSpace B S hS Y Uy)).obj ((upperShriek c hXN.1 hXN.2.1).obj E).obj) :=
    dplusCoh_of_iso ((ObjectProperty.ι _).mapIso
      ((quasicoherentDerivedModulePullbackCompIso tV (pullback.fst f s)).app _)) h2
  exact Spaces.Coherence.dplusCoh_of_pull_chart (flatPullbackExact B S hS)
    (coherentOfIso B S hS) (flatPullbackSupport B S hS) (supportEmpty B S hS)
    (coherentEtaleChart B S hS) Y Uy hwsurj hYN.2.2
    ((upperShriek c hXN.1 hXN.2.1).obj E).property h3

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.coherentEtaleChart
#print axioms RelativeFM.SpacesVerified.Duality.exists_affine_surjective_chart
#print axioms RelativeFM.SpacesVerified.Duality.exists_noetherian_chart
#print axioms RelativeFM.SpacesVerified.Duality.nonempty_compactification_p_comp_j
#print axioms RelativeFM.SpacesVerified.Duality.dplusCoh_pull_chart_upperShriek
#print axioms RelativeFM.SpacesVerified.Duality.upperShriekPreservesDplusCohStatement_holds
