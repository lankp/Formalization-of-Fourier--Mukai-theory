/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Coherence.EtaleLocal
import Spaces.Statements.NonVacuity

/-!
# Non-vacuity of `Spaces/Coherence/`

CLAUDE.md, verification step 5, for `Spaces/Coherence/EtaleLocal.lean` (Stacks 07UB for
`D^+_coh`, `D^b_coh`; piece P1 of GL26 Lemma 5.15, `lem:upper_shriek_coherent_cohomology`).

* `dplusCoh_of_isZero`, `dbCohH_of_isZero`: the zero object lies in `D^+_coh(X)` and `D^b_coh(X)`
  for every algebraic space `X` (the zero module is coherent, `LP26.CoherentOfIsZeroInput`).
* `hasEtaleLocalProperty_baseSpace`: over a locally Noetherian affine base scheme the base
  space is locally Noetherian, the hypothesis on `V` and `Y` in `EtaleLocal.lean`.
* Flat morphisms and étale scheme charts surjective on points exist: the identity is étale, and
  every quasi-compact algebraic space has an affine étale chart surjective on points
  (Stacks 03H6, `RelPerfect.exists_affine_etale_chart`).

The inputs used are AxiomMath theorems, tagged in the files that define them.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Coherence

open RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The zero object lies in `D^b_coh(X)`. -/
theorem dbCohH_of_isZero (hzero : LP26.CoherentOfIsZeroInput B S hS) {X : AlgebraicSpaces B S hS}
    {E : D B S hS X} (hE : IsZero E) : DbCohH X E :=
  ⟨DerivedCategoryB.isBounded_of_isZero hE, fun n =>
    ⟨Dqc_of_isZero hE n, hzero X (isZero_homology_of_isZero hE n)⟩⟩

/-- The zero object lies in `D^+_coh(X)`. -/
theorem dplusCoh_of_isZero (hzero : LP26.CoherentOfIsZeroInput B S hS) {X : AlgebraicSpaces B S hS}
    {E : D B S hS X} (hE : IsZero E) : DplusCoh X E :=
  ⟨(dbCohH_of_isZero hzero hE).1.1, (dbCohH_of_isZero hzero hE).2⟩

/-- Over a locally Noetherian affine base scheme, the base space is locally Noetherian. -/
theorem hasEtaleLocalProperty_baseSpace (hqs : AffineQuasiSeparatedInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    HasEtaleLocalProperty B S hS (baseSpace B S hS).1
      (fun W : Scheme.{u} => IsLocallyNoetherian W) :=
  (isNoetherianSpace_baseSpace B S hS hqs hZ).2.2

end RelativeFM.Spaces.Coherence
