/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Coherence
import SpacesVerified.Conservative
import Spaces.Coherence.NonVacuity
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModulePullback
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentSectionApproximation

/-!
# Stacks 07UB for `D^+_coh` and `D^b_coh`, unconditional (piece P1 of GL26 Lemma 5.15)

The inputs of `Spaces/Coherence/Inputs.lean`, proved from AxiomMath:

* `coherentPullback : CoherentPullbackInput` (Stacks 07UB (1) ⇔ (2)): AxiomMath's
  `isCoherent_modulePullback_of_hasEtaleLocalProperty`;
* `coherentEtaleChart : CoherentEtaleChartInput` (Stacks 07UB (1) ⇔ (5)): AxiomMath's
  `isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`;

and the results of `Spaces/Coherence/EtaleLocal.lean` with all inputs proved:
`dplusCoh_pull_of_isFlat_unconditional`, `dbCohH_pull_of_isFlat_unconditional` (`Lt^*` preserves
`D^+_coh`, `D^b_coh` for `t` flat with locally Noetherian source) and
`dplusCoh_of_pull_chart_unconditional`, `dbCohH_of_pull_chart_unconditional` (they descend along a
surjective étale scheme chart of a locally Noetherian space).  Non-vacuity: the zero object lies
in `D^+_coh`, `D^b_coh` (`Spaces.Coherence.dplusCoh_of_isZero`, `dbCohH_of_isZero`, with
`coherentOfIsZero`), and the base space over a locally Noetherian affine `S` is locally Noetherian
(`hasEtaleLocalProperty_baseSpace`): `coherence_etaleLocal_nonVacuity`.

## Main results

* `coherentPullback`: Stacks 07UB (1) ⇔ (2).
* `coherentEtaleChart`: Stacks 07UB (1) ⇔ (5).
* `dplusCoh_pull_of_isFlat_unconditional`: Stacks 07UB for `D^+_coh`, pullback.
* `dbCohH_pull_of_isFlat_unconditional`: Stacks 07UB for `D^b_coh`, pullback.
* `dplusCoh_of_pull_chart_unconditional`: Stacks 07UB for `D^+_coh`, descent.
* `dbCohH_of_pull_chart_unconditional`: Stacks 07UB for `D^b_coh`, descent.
* `coherence_etaleLocal_nonVacuity`: Non-vacuity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Coherence

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 07UB (1) ⇔ (2)**, proved: AxiomMath's
`isCoherent_modulePullback_of_hasEtaleLocalProperty`. -/
theorem coherentPullback : CoherentPullbackInput B S hS := fun f hLN G hG =>
  isCoherent_modulePullback_of_hasEtaleLocalProperty B S hS f hLN G hG

/-- **Stacks 07UB (1) ⇔ (5)**, proved: AxiomMath's
`isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`. -/
theorem coherentEtaleChart : CoherentEtaleChartInput B S hS := fun X _ U hsurj M hM h =>
  isCoherent_of_isCoherent_etaleModulePullback_chartToSpace B S hS X U hsurj M hM h

variable {B S hS}

/-- **Stacks 07UB for `D^+_coh`, pullback**, unconditional: for `t : V ⟶ Y` flat with `V` locally
Noetherian, `Lt^*` maps `D^+_coh(Y)` into `D^+_coh(V)`. -/
theorem dplusCoh_pull_of_isFlat_unconditional {V Y : AlgebraicSpaces B S hS} (t : V ⟶ Y)
    (ht : IsFlat B S hS t.hom)
    (hV : HasEtaleLocalProperty B S hS V.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : DplusCoh Y E) : DplusCoh V ((pull t).obj E) :=
  Coherence.dplusCoh_pull_of_isFlat (hex := flatPullbackExact B S hS)
    (hiso := coherentOfIso B S hS) (hpull := coherentPullback B S hS) t ht hV hE

/-- **Stacks 07UB for `D^b_coh`, pullback**, unconditional: for `t : V ⟶ Y` flat with `V` locally
Noetherian, `Lt^*` maps `D^b_coh(Y)` into `D^b_coh(V)`. -/
theorem dbCohH_pull_of_isFlat_unconditional {V Y : AlgebraicSpaces B S hS} (t : V ⟶ Y)
    (ht : IsFlat B S hS t.hom)
    (hV : HasEtaleLocalProperty B S hS V.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : DbCohH Y E) : DbCohH V ((pull t).obj E) :=
  Coherence.dbCohH_pull_of_isFlat (hex := flatPullbackExact B S hS)
    (hiso := coherentOfIso B S hS) (hpull := coherentPullback B S hS) t ht hV hE

/-- **Stacks 07UB for `D^+_coh`, descent**, unconditional: for `Y` locally Noetherian, an étale
scheme chart `t : U ⟶ Y` surjective on points and `E ∈ D_qc(Y)`, if `Lt^*E ∈ D^+_coh(U)` then
`E ∈ D^+_coh(Y)`. -/
theorem dplusCoh_of_pull_chart_unconditional (Y : AlgebraicSpaces B S hS)
    (U : SmallEtale B S hS Y.1) (hsurj : IsSurjective B S hS U.1.hom)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : Spaces.Dqc Y E)
    (h : DplusCoh (chartSpace B S hS Y U) ((pull (chartToSpace B S hS Y U)).obj E)) :
    DplusCoh Y E :=
  Coherence.dplusCoh_of_pull_chart (hex := flatPullbackExact B S hS)
    (hiso := coherentOfIso B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (hdesc := coherentEtaleChart B S hS) Y U hsurj hY hE h

/-- **Stacks 07UB for `D^b_coh`, descent**, unconditional: for `Y` locally Noetherian, an étale
scheme chart `t : U ⟶ Y` surjective on points and `E ∈ D_qc(Y)`, if `Lt^*E ∈ D^b_coh(U)` then
`E ∈ D^b_coh(Y)`. -/
theorem dbCohH_of_pull_chart_unconditional (Y : AlgebraicSpaces B S hS)
    (U : SmallEtale B S hS Y.1) (hsurj : IsSurjective B S hS U.1.hom)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : Spaces.Dqc Y E)
    (h : DbCohH (chartSpace B S hS Y U) ((pull (chartToSpace B S hS Y U)).obj E)) :
    DbCohH Y E :=
  Coherence.dbCohH_of_pull_chart (hex := flatPullbackExact B S hS)
    (hiso := coherentOfIso B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (hdesc := coherentEtaleChart B S hS) Y U hsurj hY hE h

open ZeroObject in
/-- **Non-vacuity**, unconditional: over an affine locally Noetherian base scheme `S`, the base
space is locally Noetherian, and `0` lies in `D^b_coh` and `D^+_coh` of every algebraic space. -/
theorem coherence_etaleLocal_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] (X : AlgebraicSpaces B S hS) :
    HasEtaleLocalProperty B S hS (baseSpace B S hS).1
        (fun W : Scheme.{u} => IsLocallyNoetherian W) ∧
      DbCohH X (0 : D B S hS X) ∧ DplusCoh X (0 : D B S hS X) :=
  ⟨hasEtaleLocalProperty_baseSpace (affineQuasiSeparated B S hS) hZ,
    dbCohH_of_isZero (coherentOfIsZero B S hS) (isZero_zero _),
    dplusCoh_of_isZero (coherentOfIsZero B S hS) (isZero_zero _)⟩

end RelativeFM.SpacesVerified
