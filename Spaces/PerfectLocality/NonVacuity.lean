/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.PerfectLocality.Etale
import Spaces.PerfectLocality.Descent
import Spaces.PerfectLocality.Representatives
import Spaces.Conservative.NonVacuity
import Spaces.Statements.NonVacuity

/-!
# Non-vacuity of the hypotheses of `Spaces/PerfectLocality/`

CLAUDE.md, verification step 5: the hypothesis-carrying notions of GL26 Lemmas 3.5
(`lem:perf_pullback_characterize`), 3.7 (`lem:pseudocoherence_affine_faithfully_flat_cover`) and
3.8 (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`) are satisfiable.

* **Lemma 3.5**: over an affine, locally Noetherian base scheme `S` (e.g. `Spec k`), the base space
  is quasi-compact and quasi-separated (it is Noetherian, `Statements.isNoetherianSpace_baseSpace`),
  so it has an étale presentation (`exists_isEtalePresentation`), and `0` is perfect
  (`nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull`).
* **Lemma 3.7**: the base space is Noetherian, `𝟙` is faithfully flat
  (`Conservative.nonVacuity_faithfullyFlat`), and `0 ∈ D_qc` is pseudo-coherent and perfect
  (`nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull`).
* **Lemma 3.8**: every point has a representative (`Statements.Representative.exists_represents`)
  and `0` is pseudo-coherent (`nonVacuity_exists_dbCoh_pull_iff_forall_dbCoh_pull`).

The tagged inputs used are AxiomMath theorems (`Spaces/Statements/Inputs.lean`,
`Spaces/LP26/Inputs.lean`, `Spaces/Conservative/Inputs.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open ZeroObject

namespace RelativeFM.Spaces.PerfectLocality

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.5**: over an affine, locally Noetherian base scheme, the base space
is quasi-compact and quasi-separated, it has an étale presentation (from an affine scheme), and
`0 ∈ D(X)` is perfect. -/
theorem nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull (hqs : AffineQuasiSeparatedInput B
    S hS)
    (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (baseSpace B S hS).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1 ∧
      (∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ baseSpace B S hS), IsEtalePresentation s) ∧
      Perf (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) := by
  have hN := isNoetherianSpace_baseSpace B S hS hqs hZ
  obtain ⟨T, s, -, hs⟩ := exists_isEtalePresentation hZ h073B h073B2 _ hN.1 hN.2.1
  exact ⟨hN.1, hN.2.1, ⟨_, s, hs⟩, Perf_of_isZero (isZero_zero _)⟩

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.7**: over an affine, locally Noetherian base scheme, the base space
`X` is Noetherian, `𝟙 X` is faithfully flat, and `0 ∈ D_qc(X)` is pseudo-coherent and
perfect. -/
theorem nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull (hqs : AffineQuasiSeparatedInput B S
    hS)
    (hsm : Conservative.FlatOfSmoothInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace hZ (baseSpace B S hS) ∧ IsFlatHom (𝟙 (baseSpace B S hS)) ∧
      IsSurjective B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom ∧
      Dqc (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) ∧
      IsPseudoCoherent (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) ∧
      Perf (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) :=
  ⟨isNoetherianSpace_baseSpace B S hS hqs hZ,
    (Conservative.nonVacuity_faithfullyFlat hsm _).1,
    (Conservative.nonVacuity_faithfullyFlat hsm _).2.1,
    Dqc_of_isZero (isZero_zero _), IsPseudoCoherent_of_isZero (isZero_zero _),
    Perf_of_isZero (isZero_zero _)⟩

/-- **Non-vacuity of Lemma 3.8**: every point `p ∈ |X|` has a representative, and `0 ∈ D(X)` is
pseudo-coherent. -/
theorem nonVacuity_exists_dbCoh_pull_iff_forall_dbCoh_pull {X : AlgebraicSpaces B S hS} (p : Pts X)
    :
    (∃ x : Representative X, x.Represents p) ∧ IsPseudoCoherent X (0 : D B S hS X) :=
  ⟨Representative.exists_represents p, IsPseudoCoherent_of_isZero (isZero_zero _)⟩

/-- Example: over `Spec k`, `k` a field, the hypotheses of Lemmas 3.5 and 3.7 hold. -/
example (k : Type u) [Field k] (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of k)))
    (hqs : AffineQuasiSeparatedInput B _ hk) (h073B : LP26.Tag073BInput B _ hk)
    (h073B2 : LP26.Tag073BTwoInput B _ hk) (hsm : Conservative.FlatOfSmoothInput B _ hk)
    (hZ : B.Contains (⊤_ Scheme.{u})) :
    (∃ (U : AlgebraicSpaces B _ hk) (s : U ⟶ baseSpace B _ hk), IsEtalePresentation s) ∧
      IsNoetherianSpace hZ (baseSpace B _ hk) :=
  ⟨(nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull B _ hk hqs h073B h073B2 hZ).2.2.1,
    (nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull B _ hk hqs hsm hZ).1⟩

end RelativeFM.Spaces.PerfectLocality
