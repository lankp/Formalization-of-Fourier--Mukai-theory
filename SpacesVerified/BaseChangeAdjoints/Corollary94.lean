/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.Proposition93
import SpacesVerified.Reflexive.Involution
import SpacesVerified.Theorem13
import SpacesVerified.Dbcoh
import SpacesVerified.PerfectLocality

/-!
# GL26 Proposition 9.3 ("in particular") and Corollary 9.4, unconditional

The "in particular" clause of GL26 Proposition 9.3 and Corollary 9.4, with every input proved.

## Main results

* `rightAdjointKernelBoundedPseudoCoherentStatement_unconditional`: **Proposition 9.3**
  (`prop:right_adjoint_pullback`),
  the "in particular" clause at `t = 1`
  (`Spaces.BaseChangeAdjoints.RightAdjointKernelBoundedPseudoCoherentStatement`):
  in Setup 2.20, for `K` pseudo-coherent and relatively perfect over `Y₂`,
  `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` is bounded and pseudo-coherent.
* `rightAdjointPreservesDbCoh_unconditional`: **Corollary 9.4**
  (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`), as stated
  (`Spaces.BaseChangeAdjoints.RightAdjointPreservesDbCohStatement`).

## Implementation notes

`rightAdjointKernelBoundedPseudoCoherentStatement_unconditional` is
`BaseChangeAdjoints.rightAdjointKernelBoundedPseudoCoherentStatement_of_upperShriekCoherent`
with Lemma 5.15 (`Duality.upperShriekPreservesDplusCohStatement_holds`) and Lemma 5.3 (3)
(`isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional`) proved, and its tagged inputs
and Proposition 6.2 (`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional`)
discharged.  `rightAdjointPreservesDbCoh_unconditional` is
`rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel` applied to the above.

The statements are those of `Spaces`; their deviations are recorded there.  Non-vacuity: the
hypotheses (Setup 2.20 with `K ∈ D_qc` pseudo-coherent and relatively perfect over both factors)
hold for `S' = h_S` affine Noetherian, `f₁ = f₂ = 𝟙` and `K = 0`
(`setup_hypotheses_satisfiable_unconditional`).

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Setup 2.20, Lemmas 5.3, 5.15, Proposition 6.2, Proposition 9.3,
  Corollary 9.4.

## Tags

Fourier–Mukai transform, right adjoint, relatively perfect, bounded coherent, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.SpacesVerified.Duality RelativeFM.SpacesVerified.Reflexive

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), **"in particular" clause at `t = 1`**,
unconditional: for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over `Y₂`
(`f₁`, `f₂` proper flat, `S'` Noetherian), `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` lies in `D^b_qc` and
is pseudo-coherent. -/
theorem rightAdjointKernelBoundedPseudoCoherentStatement_unconditional :
    Spaces.BaseChangeAdjoints.RightAdjointKernelBoundedPseudoCoherentStatement (tag08FA B S hS)
        (tag0E55 B S hS) :=
  Spaces.BaseChangeAdjoints.rightAdjointKernelBoundedPseudoCoherentStatement_of_upperShriekCoherent
      (h08FA := tag08FA B S hS)
    (h08F4 := tag08F4 B S hS) (h0E55 := tag0E55 B S hS) (hqcs := quasiCompactSource B S hS)
    (hN := properNoetherian B S hS) (h08IKp := properness08IK B S hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (hcoi :=
        coherentOfIso B S hS)
    (hcoz := coherentOfIsZero B S hS) (hO := structureSheafQcoh B S hS) (h08F5 := tag08F5 B S hS)
    (h0A8A := tag0A8A B S hS) (h08FAb := tag08FABound B S hS) (htr := qcohTruncLE B S hS)
    (hPq := perfectQcoh B S hS) (h09M8 := tag09M8 B S hS) (h09MB := tag09MB B S hS)
    (hbd := perfectBoundedAbove B S hS) (h0GFH := tag0GFH B S hS)
    (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS) (h073B := tag073B B S hS)
    (hcounit := openImmersionCounit B S hS) (hres := etaleRestrictionSupport B S hS)
    (hsuppT := supportTriangulated B S hS) (hEDS := edsOfComplSubset B S hS)
    (h08GGu := tag08GGUnit B S hS) (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS)
    (fun hZ => upperShriekPreservesDplusCohStatement_holds hZ)
        isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional

variable (B S hS) in
/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`),
unconditional.  In Setup 2.20 (`S'` Noetherian, `f₁`, `f₂` proper flat), let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over `Y₁` and over `Y₂`.  Then
every right adjoint of `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)` maps `D^b_coh(Y₂)` into `D^b_coh(Y₁)`. -/
@[paper GL26 "cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh"
  "for every right adjoint of Φ_K"]
theorem rightAdjointPreservesDbCoh_unconditional :
    Spaces.BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS :=
  Spaces.BaseChangeAdjoints.rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel (hassoc :=
      pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
    (h08FA := tag08FA B S hS) (h08IN := tag08IN B S hS) (h0E55 := tag0E55 B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h0A8A := tag0A8A B S hS) (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS)
    (h0CR4 := tag0CR4 B S hS) (h08FAb := tag08FABound B S hS) (htr := qcohTruncLE B S hS)
    (h09JB := tag09JB B S hS) (hGEt := perfectTensorGE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08IK := tag08IK B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h08HP := tag08HP B S hS) (h073B := tag073B B S hS)
    (hqcs := openSubspaceQuasiCompact B S hS) (hiso := coherentOfIso B S hS)
    (hle := tensorIsLE B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hN := properNoetherian B S hS) (h62 :=
        isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS)
    (rightAdjointKernelBoundedPseudoCoherentStatement_unconditional B S hS)

end RelativeFM.SpacesVerified.BaseChangeAdjoints

open RelativeFM.SpacesVerified.BaseChangeAdjoints in
#print axioms rightAdjointKernelBoundedPseudoCoherentStatement_unconditional
#print axioms RelativeFM.SpacesVerified.BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional
