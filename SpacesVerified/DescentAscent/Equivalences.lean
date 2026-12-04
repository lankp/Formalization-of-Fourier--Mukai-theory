/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Theorem1013
import Spaces.DescentAscent.Lemma109
import SpacesVerified.BaseChangeAdjoints.Corollary94
import SpacesVerified.BaseChangeAdjoints.Lemma92
import SpacesVerified.ReflexiveLocus
import SpacesVerified.RelPerfect
import SpacesVerified.Section6

/-!
# GL26 Lemma 10.9, Propositions 10.11 (1) and 10.12, Theorem 10.13 (1) ⇔ (2)

The `§10` results of `Spaces/DescentAscent/` with Corollary 9.4 proved
(`rightAdjointPreservesDbCoh_unconditional`) and every tagged input discharged.

## Main results

* `tfae_fFOrEquivOn_dqc_dbCoh_perf_unconditional`: **Lemma 10.9** (`lem:equivalences_induced`),
  as stated;
* `ascent_dbCoh_quasiAffine_unconditional`: **Proposition 10.12** (`prop:ascending`), as stated;
* `descent_dbCoh_quasiAffine_faithfullyFlat_unconditional`: **Proposition 10.11 (1)**
  (`prop:descent`,
  `prop:descent1`), as stated, with **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`)
  proved;
* `fFOrEquivOn_dbCoh_iff_forall_quasiAffine_unconditional`: **Theorem 10.13**
  (`thm:descent_ascent`), (1) ⇔ (2),
  likewise.

## Implementation notes

Lemma 9.2 is `isIso_relativeDualBaseChange_unconditional`.
The statements are those of `Spaces`; their deviations are recorded there.  Non-vacuity: the
hypotheses (Setup 2.20 with `K` pseudo-coherent and relatively perfect over both factors) hold
for `S' = h_S` affine Noetherian, `f₁ = f₂ = 𝟙` and `K = 0`
(`setup_hypotheses_satisfiable_unconditional`); `t = 𝟙` is quasi-affine, flat and surjective.

## References

* GL26, §10: Lemma 10.9 (`lem:equivalences_induced`), Proposition 10.11 (`prop:descent`),
  Proposition 10.12 (`prop:ascending`), Theorem 10.13 (`thm:descent_ascent`); Corollary 9.4,
  Lemma 9.2, Setup 2.20.

## Tags

descent, ascent, Fourier–Mukai transform, equivalence, quasi-affine morphism, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.SpacesVerified.BaseChangeAdjoints

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Lemma 10.9** (`lem:equivalences_induced`), unconditional.  Let `S'` be a Noetherian algebraic
space, `f_i : Y_i ⟶ S'` proper flat morphisms from Noetherian algebraic spaces and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over each `Y_i`.  Then `Φ_K` is fully faithful (an
equivalence) on `D_qc` iff it restricts to a fully faithful functor (an equivalence) on `D^b_coh`
iff it does so on `Perf`. -/
@[paper GL26 "lem:equivalences_induced"]
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf_unconditional :
    Spaces.DescentAscent.FFOrEquivOnDqcDbCohPerfTFAEStatement B S hS :=
  Spaces.DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_of_rightAdjoint_dbCoh (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0E55 := Duality.tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS)
    (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS) (h08F4 := tag08F4 B S hS)
    (h08F5 := tag08F5 B S hS) (h08H4 := pseudoCoherentPullback B S hS) (h08IK := tag08IK B S hS)
    (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS)
    (h073B := tag073B B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (hN := properNoetherian B S hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS)
    (h08IN := tag08IN B S hS) (hO := structureSheafQcoh B S hS)
    (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
    (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (rightAdjointPreservesDbCoh_unconditional B S hS)

/-- **Proposition 10.12** (`prop:ascending`), unconditional: in Setup 2.20 with `S'`, `T`
Noetherian and `t : T ⟶ S'` quasi-affine, if `Φ_K` is fully faithful (an equivalence) on
`D^b_coh`, so is the transform `Φ_{K_T}` of the base change to `T`. -/
@[paper GL26 "prop:ascending"]
theorem ascent_dbCoh_quasiAffine_unconditional :
    Spaces.DescentAscent.AscentDbCohQuasiAffineStatement B S hS :=
  Spaces.DescentAscent.ascent_dbCoh_quasiAffine_of_rightAdjoint_dbCoh (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0E55 := Duality.tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS)
    (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS) (h4 := tag08F4 B S hS) (h5 :=
        tag08F5 B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h08IK := tag08IK B S hS)
    (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS)
    (h073B := tag073B B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (hN := properNoetherian B S hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (hFA := tag08FA B S hS) (h08FAb := tag08FABound B S hS)
    (hIN := tag08IN B S hS) (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS) (hF := flatBaseChange B S hS)
    (hA := compIsoAgree B S hS) (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h32 :=
        Section6.quasiAffinePushConservativeStatement_unconditional B S hS)
    (h44 := quasiAffinePushReflectsBoundedStatement_unconditional)
        (rightAdjointPreservesDbCoh_unconditional B S hS)

/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`), unconditional (Lemma 9.2,
`lem:base_change_relative_dualizing_complex`, is `isIso_relativeDualBaseChange_unconditional`): in
Setup 2.20 with
`S'`, `T` Noetherian and `t : T ⟶ S'` faithfully flat (flat and surjective) and quasi-affine, if
`Φ_{K_T}` is fully faithful (an equivalence) on `D^b_coh`, so is `Φ_K`. -/
@[paper GL26 "prop:descent" "(1)"]
theorem descent_dbCoh_quasiAffine_faithfullyFlat_unconditional :
    Spaces.DescentAscent.DescentDbCohQuasiAffineFaithfullyFlatStatement B S hS :=
  Spaces.DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat_of_rightAdjoint_dbCoh (h06 :=
      tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS)
    (h0E55 := Duality.tag0E55 B S hS) (h0CR4 := tag0CR4 B S hS)
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS)
    (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS) (hIN := tag08IN B S hS)
    (hN := properNoetherian B S hS) (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h08FAb := tag08FABound B S hS)
    (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS) (h08IR := tag08IR B S hS)
    (hTF := torIndependentOfFlat B S hS) (hTS := torIndependentSymm B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (h08IKp := properness08IK B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h62 :=
        isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS)
    (h44 := quasiAffinePushReflectsBoundedStatement_unconditional) (h92 :=
        isIso_relativeDualBaseChange_unconditional B S hS)
    (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS)
    (rightAdjointPreservesDbCoh_unconditional B S hS)

/-- **Theorem 10.13** (`thm:descent_ascent`), **(1) ⇔ (2)**, unconditional (Lemma 9.2,
`lem:base_change_relative_dualizing_complex`, is `isIso_relativeDualBaseChange_unconditional`): in
Setup 2.20 with
`S'` Noetherian and `K` pseudo-coherent and relatively perfect over both factors, `Φ_K` is fully
faithful (an equivalence) on `D^b_coh` iff `Φ_{K_T}` is so for every quasi-affine `t : T ⟶ S'`
from a Noetherian space. -/
@[paper GL26 "thm:descent_ascent" "(1) ⇔ (2)"]
theorem fFOrEquivOn_dbCoh_iff_forall_quasiAffine_unconditional
    (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)} (hKq : Spaces.Dqc _
      K)
    (hKpc : IsPseudoCoherent _ K) (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (equiv : Bool) :
    FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
        IsQuasiAffineHom t → FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) :=
  Spaces.DescentAscent.fFOrEquivOn_dbCoh_iff_forall_quasiAffine_of_rightAdjoint_dbCoh (h06 :=
      tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS)
    (h0E55 := Duality.tag0E55 B S hS) (h0CR4 := tag0CR4 B S hS)
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS)
    (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS) (hIN := tag08IN B S hS)
    (hN := properNoetherian B S hS) (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h08FAb := tag08FABound B S hS)
    (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS) (h08IR := tag08IR B S hS)
    (hTF := torIndependentOfFlat B S hS) (hTS := torIndependentSymm B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (h08IKp := properness08IK B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h62 :=
        isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS)
    (h44 := quasiAffinePushReflectsBoundedStatement_unconditional) (h92 :=
        isIso_relativeDualBaseChange_unconditional B S hS)
    (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS)
    (h32 := Section6.quasiAffinePushConservativeStatement_unconditional B S hS) (hfl := isFlatId B S
        hS) (hZ := hZ) (f₁ := f₁)
    (f₂ := f₂) (rightAdjointPreservesDbCoh_unconditional B S hS) hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1
        h2 equiv

end RelativeFM.SpacesVerified.DescentAscent

#print axioms RelativeFM.SpacesVerified.DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_unconditional
#print axioms RelativeFM.SpacesVerified.DescentAscent.ascent_dbCoh_quasiAffine_unconditional
open RelativeFM.SpacesVerified.DescentAscent in
#print axioms descent_dbCoh_quasiAffine_faithfullyFlat_unconditional
open RelativeFM.SpacesVerified.DescentAscent in
#print axioms fFOrEquivOn_dbCoh_iff_forall_quasiAffine_unconditional
