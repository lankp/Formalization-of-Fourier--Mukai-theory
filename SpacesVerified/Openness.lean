/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Section6Rest
import SpacesVerified.DescentAscent.Equivalences
import StacksFrontier.AlgebraicGeometry.Spaces.DualityPushforwardTraceProper
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedModulePushforwardLeftTExact
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentDevissage

/-!
# GL26 Remark 2.7 (the case of `D_qc`), unconditional

The input of `Spaces/Openness/Inputs.lean` is proved from AxiomMath, and with every input and
premise proved, **Remark 2.7, the case of `D_qc`** (`rem:rel_perfect_is_free`) of
Guisado Villalgordo–Lank (GL26) holds unconditionally.

## Main results

* `properPushforwardMinusCoh : Openness.ProperPushforwardMinusCohInput` (`Rf_*` carries
  `D^-_Coh` into `D^-_Coh` for `f` proper with Noetherian target; Stacks 08GK with the way-out
  argument): AxiomMath's `derivedCategoryBMinus_derivedModulePushforward`, stated there for
  `derivedModulePushforward` and transported along `derivedModulePushforwardIsoTotalRightDerived`
  (the input's docstring calls it verbatim; it differs by that canonical isomorphism);
* `isPseudoCoherent_push_of_isProper_unconditional`: proper pushforward preserves
  pseudo-coherence (`Openness.isPseudoCoherent_push_of_isProper`);
* **Remark 2.7, the case of `D_qc`** (`rem:rel_perfect_is_free`),
  `isRelPerfOver_of_isEquivalenceOn_dqc_unconditional`:
  `Openness.isRelPerfOver_of_isEquivalenceOn_dqc` with Corollary 1.4
  (`Section6.isRelativelyPerfect_iff_transformOver_preserves_unconditional`) and
  Lemma 6.1 (`Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero` with its inputs proved).

## Implementation notes

Statements are those of `Spaces/Openness/`.  Non-vacuity: `Spaces/Openness/NonVacuity.lean`
(`isRelPerfOver_of_isEquivalenceOn_dqc` applies to `K = 0` over the identities of the base space,
whose hypotheses `setup_hypotheses_satisfiable_unconditional` provides).

## References

* GL26 Remark 2.7, Corollary 1.4, Lemma 6.1; Stacks Project, Tag 08GK.

## Tags

relatively perfect object, Fourier–Mukai equivalence, proper pushforward, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.BaseChangeAdjoints RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Equivalences RelativeFM.Spaces.Openness
  RelativeWeakApprox

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **`Rf_*` carries `D^-_Coh` into `D^-_Coh`** for `f` proper with Noetherian target, proved:
AxiomMath's `derivedCategoryBMinus_derivedModulePushforward`, which states it for
`derivedModulePushforward` (the derived direct image of the morphism of small étale ringed topoi),
transported to `totalRightDerived (modulePushforward f)`, the functor of the input, along
AxiomMath's `derivedModulePushforwardIsoTotalRightDerived`. -/
theorem properPushforwardMinusCoh : Openness.ProperPushforwardMinusCohInput B S hS := by
  intro X Y hZ f hf hY E hE
  obtain ⟨⟨a, ha⟩, hc⟩ := derivedCategoryBMinus_derivedModulePushforward hZ f hf hY E hE
  let e := (derivedModulePushforwardIsoTotalRightDerived B S hS f).app E
  exact ⟨⟨a, fun i hi => (ha i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)⟩,
    fun i => isCoherent_of_iso B S hS Y.2 ((DerivedCategory.homologyFunctor _ i).mapIso e) (hc i)⟩

variable {B S hS}

/-- **Proper pushforward preserves pseudo-coherence**, unconditional: for `f : Y ⟶ X` proper with
`X` Noetherian and `E ∈ D_qc(Y)` pseudo-coherent, `Rf_*E` is pseudo-coherent
(`Openness.isPseudoCoherent_push_of_isProper` with its inputs proved). -/
theorem isPseudoCoherent_push_of_isProper_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X)
    (hf : IsProperHom f) {E : D B S hS Y} (hEq : Spaces.Dqc Y E) (hE : IsPseudoCoherent Y E) :
    IsPseudoCoherent X ((push f).obj E) :=
  Openness.isPseudoCoherent_push_of_isProper (properPushforwardMinusCoh B S hS)
    (properness08IK B S hS) (properNoetherian B S hS) hZ f hX hf hEq hE

/-- **Remark 2.7, the case of `D_qc`** (`rem:rel_perfect_is_free`), unconditional: let
`f_i : Y_i ⟶ S'` be proper morphisms with `S'` Noetherian and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If
`Φ_K` is an equivalence `D_qc(Y₁) ⟶ D_qc(Y₂)`, then `K` is relatively perfect over each `Y_i`
(`Openness.isRelPerfOver_of_isEquivalenceOn_dqc` with Corollary 1.4, Lemma 6.1 and every input
proved). -/
@[paper GL26 "rem:rel_perfect_is_free" "case of D_qc"]
theorem isRelPerfOver_of_isEquivalenceOn_dqc_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K)
    (hKe : IsEquivalenceOn (Spaces.Dqc Y₁) (Spaces.Dqc Y₂) (transformOver f₁ f₂ K)) :
    IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K :=
  Openness.isRelPerfOver_of_isEquivalenceOn_dqc (h14 :=
      Section6.isRelativelyPerfect_iff_transformOver_preserves_unconditional (B := B) (S := S) (hS
          := hS))
    (h61 := Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero (tag08F3 B S hS) (supportedDirectSums B S
        hS)
      (tag0GFD B S hS) (stepInputs B S hS) (perfectQcohSupported B S hS)
      (supportTriangulated B S hS))
    (hpush := properPushforwardMinusCoh B S hS) (h06 := tag06UQ B S hS) (h09M8 := tag09M8 B S hS)
    (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
    (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (h08FA := tag08FA B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h08IK := tag08IK B S hS)
    (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS)
    (h073B := tag073B B S hS)
    (hqcs := openSubspaceQuasiCompact B S hS) (hiso := coherentOfIso B S hS)
    (hle := tensorIsLE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (hN := properNoetherian B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hO := structureSheafQcoh B S hS) (hZ := hZ) f₁ f₂ hS' hf₁ hf₂
    hK hKe

end RelativeFM.SpacesVerified
