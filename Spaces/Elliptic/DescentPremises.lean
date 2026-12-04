/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.Lemma111
import Spaces.Elliptic.Coherence
import Spaces.Elliptic.Fibration

/-!
# The hypotheses of Theorem 10.13 for the ideal sheaf of the diagonal

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): Theorem 10.13 (`thm:descent_ascent`) is
applied with `f₁ = f₂ = f` an elliptic `X`-fibration (Reminder 11.2, `rem:elliptic_fibration`) and
`K = 𝓘_{Δ_f}`.  This file proves every hypothesis of `Statements.DescentAscentTFAEStatement` for
these
data (`IsEllipticFibration.descentAscent_hypotheses_diagIdeal`):

* `X` Noetherian and `f` proper: part of Reminder 11.2;
* `f` flat: a Gorenstein morphism is flat at every point (Stacks 0E14);
* `𝓘_{Δ_f} ∈ D_qc` and pseudo-coherent: `dbCoh_diagIdeal` (`Spaces/Elliptic/Coherence.lean`);
* `𝓘_{Δ_f}` relatively perfect over both factors: Lemma 11.1
  (`lem:ideal_sheaf_relatively_perfect`, `isRelativelyPerfect_fst_snd_diagCone`) for `C_f`, and
  relative perfectness is
  stable under shifts (`isRelativelyPerfect_shift`), with `𝓘_{Δ_f} = C_f[-1]`.

Inputs: those of `dbCoh_diagIdeal` and of `isRelativelyPerfect_fst_snd_diagCone`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (h06UQ : Tag06UQInput B S hS)

include h06UQ in
/-- **Relative perfectness is stable under shifts** (Definition 4.1, `def:relative_perf_stacks`):
if `E` is `f`-perfect, so is `E[n]`, since `E[n] ⊗^L Lf^*A ≅ (E ⊗^L Lf^*A)[n]` and `D_qc`, `D^b_qc`
are stable under shifts (Stacks 06UQ). -/
theorem isRelativelyPerfect_shift {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS Y}
    (hE : IsRelativelyPerfect f E) (n : ℤ) : IsRelativelyPerfect f (E⟦n⟧) := by
  have := Dqc_isTriangulated h06UQ Y
  refine ⟨(Dqc Y).le_shift n _ hE.1, fun A hA => ?_⟩
  let := (smallEtaleDerivedTensorProduct B S hS Y).commShift_left ((pull f).obj A)
  exact Perfectness.dbqc_of_iso
    ((((tensor Y).flip.obj ((pull f).obj A)).commShiftIso n).app E).symm
    (Dbcoh.dbqc_shift h06UQ (hE.2 A hA) n)

variable (h08IK : LP26.Tag08IKInput B S hS) (h08GK : Properness.Tag08GKInput B S hS)
  (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS) (hN : Dbcoh.ProperNoetherianInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS) (hIN : BaseChange.Tag08INInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS) (hle : RelPerfect.AffinePushIsLEInput B S hS)

include h06UQ h08IK h08GK hps hft hN h08F4 h08FA hIN hex hle in
/-- **The hypotheses of Theorem 10.13 for `𝓘_{Δ_f}`** (GL26, proof of Theorem 1.7,
`thm:elliptic_fibration_autoequivalence`): for an elliptic `X`-fibration `f : Y ⟶ X`, the data
`f₁ = f₂ = f`, `K = 𝓘_{Δ_f}` satisfy the hypotheses of `Statements.DescentAscentTFAEStatement`: `X`
is
Noetherian, `f` is proper and flat, and `𝓘_{Δ_f}` lies in `D_qc(Y ×_X Y)`, is pseudo-coherent, and
is relatively perfect over both factors. -/
theorem IsEllipticFibration.descentAscent_hypotheses_diagIdeal {hZ : B.Contains (⊤_ Scheme.{u})}
    {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsEllipticFibration hZ f) :
    IsNoetherianSpace hZ X ∧ IsProperHom f ∧ IsFlatHom f ∧ Dqc _ (diagIdeal f) ∧
      IsPseudoCoherent _ (diagIdeal f) ∧ IsRelPerfOverFst f f (diagIdeal f) ∧
      IsRelPerfOverSnd f f (diagIdeal f) := by
  have hfl : IsFlatHom f :=
    (isFlat_iff_forall_isFlatAt B S hS f.hom).2 fun y => (hf.isGorenstein y).1
  have hK := dbCoh_diagIdeal h06UQ h08IK h08GK hps hft hN hZ f hf.isNoetherian_base hf.isProper
  have h11 := isRelativelyPerfect_fst_snd_diagCone f h06UQ h08F4 h08FA hIN hex hle hf.isProper hfl
  exact ⟨hf.isNoetherian_base, hf.isProper, hfl, ((Perfectness.dbqc_iff _).1 hK.1).2, hK.2,
    isRelativelyPerfect_shift h06UQ _ h11.1 (-1), isRelativelyPerfect_shift h06UQ _ h11.2 (-1)⟩

end RelativeFM.Spaces.Elliptic
