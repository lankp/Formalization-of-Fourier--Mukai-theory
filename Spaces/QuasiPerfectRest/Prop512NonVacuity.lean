/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.Prop512Perfect
import Spaces.QuasiPerfectRest.NonVacuity

/-!
# Non-vacuity of GL26 Proposition 5.12 for perfect `B`, and of the dualizability of perfect objects

CLAUDE.md, verification step 5, for `isIso_tensorComparisonQc_of_perf`
(`Spaces/QuasiPerfectRest/Prop512Perfect.lean`; GL26 Proposition 5.12,
`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`) and for
`Mates.exactPairingD`, `Mates.exactPairingDqc` (`Spaces/Mates/Dualizable.lean`).

`isIso_tensorComparisonQc_of_perf_nonVacuity`: on an affine space `X = h_{T₀}` (quasi-compact and
quasi-separated), the identity satisfies the hypotheses of Stacks 0E55
(`QuasiPerfect.isQcqsHom_id`), a coherator of `X` exists (Stacks 0CR4, `coheratorAdj`), and the zero
object of `D_qc(X)` is perfect; so all hypotheses of `isIso_tensorComparisonQc_of_perf` (with `E`,
`G` arbitrary objects of `D_qc(X)`, e.g. zero) and of `exactPairingDqc` hold.

The inputs used are AxiomMath theorems, tagged in the files that define them.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

open ZeroObject

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 5.12 for perfect `B`, non-vacuity**: on an affine space `X = h_{T₀}`, with
`f = 𝟙`, the morphism satisfies `IsQcqsHom`, a coherator of `X` exists, and `B = 0 ∈ D_qc(X)` is
perfect; so all hypotheses of `isIso_tensorComparisonQc_of_perf` (and of `Mates.exactPairingDqc`)
hold. -/
theorem isIso_tensorComparisonQc_of_perf_nonVacuity (hqsA : Supported.AffineQuasiSeparatedInput B S
    hS)
    (hqcI : Statements.IsQuasiCompactOfIsIsoInput B S hS) (h0CR4 : Tag0CR4Input B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQcqsHom hZ (𝟙 (Supported.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Supported.representedSpace T₀) ⥤
          (Dqc (Supported.representedSpace T₀)).FullSubcategory,
        Nonempty ((Dqc (Supported.representedSpace T₀)).ι ⊣ Q)) ∧
      Perf (Supported.representedSpace T₀) (zeroQc (Supported.representedSpace T₀)).obj := by
  obtain ⟨hqc, hqs, h1, h2, -⟩ :=
      isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity hqsA hqcI h0CR4 hZ T₀
      hT₀
  exact ⟨h1, h2, Perf_of_isZero (isZero_zero _)⟩

end RelativeFM.Spaces.QuasiPerfectRest
