/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.UpperTimes
import Spaces.BaseChangeAdjoints.BetaIso
import Spaces.BaseChangeAdjoints.RelativeDual
import Spaces.Duality.NonVacuity
import Spaces.InternalHom.NonVacuity

/-!
# Non-vacuity of GL26 Lemmas 9.1 and 9.2 over algebraic spaces

CLAUDE.md, verification step 5, for `isIso_upperTimesBeta_app_of_etaleChartBaseChange`
(`Spaces/BaseChangeAdjoints/UpperTimes.lean`;
GL26 Lemma 9.1, `lem:base_change_relative_formula`) and
`isIso_relativeDualBaseChange_of_pullbackCompactGenerator`
(`Spaces/BaseChangeAdjoints/Lemma92.lean`; GL26 Lemma 9.2,
`lem:base_change_relative_dualizing_complex`).

* `etaleChartBaseChange_of_isIso`, `affineBaseChange_of_isIso`: the two premises of
  `isIso_upperTimesBeta_app_of_etaleChartBaseChange`
  (GL26 Lemma 2.23 (1) and Stacks 0E5I (1), in the forms used) hold when `f` is an isomorphism:
  every base change of `f` is an isomorphism, and the `^*`-`^×` base change map of a square of
  isomorphisms is invertible (`PullPushData.isIso_beta_of_isIso`).
* `isIso_upperTimesBeta_app_of_etaleChartBaseChange_nonVacuity`: over an affine, locally Noetherian
  base scheme `S` (e.g. `Spec k`), the
  base space is a Noetherian object of `Sp`, its identity is flat and satisfies both premises,
  and the identity square is fibered; so all hypotheses of
  `isIso_upperTimesBeta_app_of_etaleChartBaseChange` hold.
* `isIso_relativeDualBaseChange_nonVacuity`: the hypotheses of `RelativeDualBaseChangeStatement` and
  of `baseChangeTransformAdjOfRelativeDualBaseChange`,
  `baseChangeTransformLeftAdjOfRelativeDualBaseChange` (`Proposition93.lean`) on the identity square
  of the base space:
  Noetherian, `𝟙` proper, flat and quasi-affine, a coherator, and `E = 0` in `D^b_coh`,
  relatively perfect, quasi-perfect and pseudo-coherent.  (The invertibility `hθ` of the
  `^*`-`_*` base change map holds for every square with a flat side, Stacks 08IR,
  `Mates.Tag08IRInput`.)

The premises are not vacuous in general either: for `f` proper, flat and of finite presentation
they are GL26 Lemma 2.23 (1) and Stacks 0E5I (1) (module docstring of `UpperTimes.lean`).  The
inputs used are AxiomMath theorems, tagged in the files that define them.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces.Mates RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- A base change of an isomorphism of `Sp` is an isomorphism. -/
theorem isIso_of_isPullback_of_isIso {Y X T YT : Sp B S hS hZ} {f : Y ⟶ X} {t : T ⟶ X}
    {t' : YT ⟶ Y} {fT : YT ⟶ T} (sq : IsPullback t'.hom fT.hom f.hom t.hom) [IsIso f] :
    IsIso fT := by
  have : IsIso f.hom := (ObjectProperty.ι (IsQcqs hZ)).map_isIso f
  have : IsIso ((ObjectProperty.ι (IsQcqs hZ)).map fT) := sq.isIso_snd_of_isIso
  exact (ObjectProperty.fullyFaithfulι (IsQcqs hZ)).isIso_of_isIso_map fT

variable (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h0E55 : Duality.Tag0E55Input B S hS)

/-- The premise `EtaleChartBaseChange` of `isIso_upperTimesBeta_app_of_etaleChartBaseChange` holds
for an isomorphism. -/
theorem etaleChartBaseChange_of_isIso {Y X : Sp B S hS hZ} (f : Y ⟶ X) [IsIso f] :
    EtaleChartBaseChange h08F4 h08FA h0E55 f := by
  intro T YT U YU t t' fT v v' fU sqT _ _ _ sq hθ E
  have := isIso_of_isPullback_of_isIso sqT
  have := isIso_of_isPullback_of_isIso sq
  have := (dqcPullPushData hZ h08F4 h08FA).isIso_beta_of_isIso (commSq_of_isPullback sq)
    (upperTimesAdj h08F4 h08FA h0E55 fT) (upperTimesAdj h08F4 h08FA h0E55 fU)
  exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ this E

/-- The premise `AffineBaseChange` of `isIso_upperTimesBeta_app_of_etaleChartBaseChange` holds for
an isomorphism. -/
theorem affineBaseChange_of_isIso {Y X : Sp B S hS hZ} (f : Y ⟶ X) [IsIso f] :
    AffineBaseChange h08F4 h08FA h0E55 f := by
  intro U YU W YW s s' fU c c' fW sqU _ _ sq hθ E
  have := isIso_of_isPullback_of_isIso sqU
  have := isIso_of_isPullback_of_isIso sq
  have := (dqcPullPushData hZ h08F4 h08FA).isIso_beta_of_isIso (commSq_of_isPullback sq)
    (upperTimesAdj h08F4 h08FA h0E55 fU) (upperTimesAdj h08F4 h08FA h0E55 fW)
  exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ this E

/-- **Lemma 9.1, non-vacuity**: over an affine, locally Noetherian base scheme `S`, the base space
`X` is a Noetherian object of `Sp`, `f = 𝟙 X` is flat and satisfies `EtaleChartBaseChange` and
`AffineBaseChange`, and the identity square is fibered; so all hypotheses of
`isIso_upperTimesBeta_app_of_etaleChartBaseChange`
hold. -/
theorem isIso_upperTimesBeta_app_of_etaleChartBaseChange_nonVacuity (hqs : AffineQuasiSeparatedInput
    B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (X : Sp B S hS hZ), IsNoetherian B S hS hZ X.obj.1 ∧ IsFlat B S hS (𝟙 X : X ⟶ X).hom.hom ∧
      EtaleChartBaseChange h08F4 h08FA h0E55 (𝟙 X) ∧ AffineBaseChange h08F4 h08FA h0E55 (𝟙 X) ∧
      IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom := by
  have hN := isNoetherianSpace_baseSpace B S hS hqs hZ
  refine ⟨⟨baseSpace B S hS, hN.1, hN.2.1⟩, hN,
    isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _),
    etaleChartBaseChange_of_isIso h08F4 h08FA h0E55 _,
    affineBaseChange_of_isIso h08F4 h08FA h0E55 _, IsPullback.id_horiz _⟩

/-- **Lemma 9.2 and Propositions 9.3, 9.6 (from Lemma 9.2), non-vacuity**: over an affine,
locally Noetherian base scheme `S`, the identity of the base space is proper, flat and
quasi-affine between Noetherian objects of `Sp`, the base space has a coherator, and `E = 0` is
in `D^b_coh`, relatively perfect, quasi-perfect and pseudo-coherent. -/
theorem isIso_relativeDualBaseChange_nonVacuity (hqs : AffineQuasiSeparatedInput B S hS)
    (h06LT : Tag06LTInput B S hS) (hqc : IsQuasiCompactOfIsIsoInput B S hS)
    (huc : UniversallyClosedOfIsIsoInput B S hS) (h0CR4 : Tag0CR4Input B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (X : Sp B S hS hZ), IsNoetherian B S hS hZ X.obj.1 ∧
      IsProper B S hS (𝟙 X : X ⟶ X).hom.hom ∧ IsFlat B S hS (𝟙 X : X ⟶ X).hom.hom ∧
      IsQuasiAffineHom (𝟙 X : X ⟶ X).hom ∧
      (∃ Q : D B S hS X.obj ⥤ (Dqc X.obj).FullSubcategory, Nonempty ((Dqc X.obj).ι ⊣ Q)) ∧
      DbCoh X.obj (zeroQc X.obj).obj ∧ IsRelativelyPerfect (𝟙 X : X ⟶ X).hom (zeroQc X.obj).obj ∧
      IsQuasiPerfect (𝟙 X : X ⟶ X).hom (zeroQc X.obj).obj ∧
      IsPseudoCoherent X.obj (zeroQc X.obj).obj := by
  have hN := isNoetherianSpace_baseSpace B S hS hqs hZ
  exact ⟨⟨baseSpace B S hS, hN.1, hN.2.1⟩, hN, isProperHom_id B S hS h06LT hqc huc _,
    isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _), isQuasiAffineHom_id _,
    ⟨_, ⟨coheratorAdj h0CR4 hZ _ hN.1 hN.2.1⟩⟩, DbCoh_of_isZero (Limits.isZero_zero _),
    isRelativelyPerfect_of_isZero _ (Limits.isZero_zero _),
    isQuasiPerfect_of_isZero _ (Limits.isZero_zero _),
    IsPseudoCoherent_of_isZero (Limits.isZero_zero _)⟩

end RelativeFM.Spaces.BaseChangeAdjoints
