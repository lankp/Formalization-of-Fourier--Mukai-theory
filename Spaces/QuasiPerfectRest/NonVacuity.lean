/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.Shriek
import Spaces.QuasiPerfectRest.Zero
import Spaces.QuasiPerfectRest.Preservation
import Spaces.QuasiPerfectRest.Ballard
import Spaces.QuasiPerfectRest.SmallCoproducts
import Spaces.QuasiPerfect.NonVacuity
import Spaces.Duality.NonVacuity
import Spaces.InternalHom.NonVacuity
import Spaces.BoxGeneration.NonVacuity

/-!
# Non-vacuity of GL26 Proposition 5.6 and Lemmas 5.10, 5.11, 5.13, 5.14 over algebraic spaces

CLAUDE.md, verification step 5: the hypotheses of `isQuasiPerfect_snd_iff_perf_transformOver_obj`
(`Spaces/QuasiPerfectRest/Preservation.lean`), `isZero_iff_isZero_push_tensorObj`
(`Spaces/QuasiPerfectRest/Zero.lean`) and `exists_isGE_upperShriek_obj`
(`Spaces/QuasiPerfectRest/Shriek.lean`) are satisfiable.

* `isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`: on an affine space `h_{T₀}`, with
  `f = 𝟙`, `E = 0` (which is `𝟙`-quasi-perfect and pseudo-coherent) and `P = 0` (perfect), all
  hypotheses of `isQuasiPerfect_sheafHomObj_upperTimes_of_perf` hold.
* `isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`: on an affine space
  `h_{T₀}`, with `f = 𝟙`, a coherator of `h_{T₀}` exists (Stacks 0CR4, `InternalHom.coheratorAdj`)
  and `0 ∈ D_qc`; so all hypotheses of
  `isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom` hold.
* `isQuasiPerfect_snd_iff_perf_transformOver_obj_nonVacuity`: on an affine space `h_{T₀}`
  (quasi-compact and quasi-separated) with `S' = Y₁ = Y₂ = h_{T₀}` and `f₁ = f₂ = 𝟙`, the spaces are
  quasi-compact and quasi-separated and `0 ∈ D_qc(Y₁ ×_{S'} Y₂)`.  The hypothesis
  `BoxObjIsCompactGeneratorQcStatement` is GL26 Lemma 5.4, proved in `SpacesVerified`
  (`SpacesVerified.boxObjIsCompactGeneratorQcStatement_holds_unconditional`).

* `isZero_iff_isZero_push_tensorObj_nonVacuity`: on an affine space `h_{T₀}` (quasi-compact and
  quasi-separated), `𝟙` satisfies the hypotheses of Stacks 0E55 (`QuasiPerfect.isQcqsHom_id`), a
  compact generator of `D_qc` exists (Stacks 09IY via Lemma A.9,
  `BoxGeneration.exists_isCompactGeneratorQc`), and `0 ∈ D_qc`.
* `exists_isGE_upperShriek_obj_nonVacuity`: over an affine locally Noetherian base `S`, the identity
  of the base is a separated morphism of finite presentation between Noetherian spaces with a Nagata
  compactification (`Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable`), and
  `0 ∈ D^+_qc`.

The inputs used here are AxiomMath theorems, tagged in the files that define them.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open ZeroObject

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 5.13, non-vacuity**: on an affine space `X = h_{T₀}`, with `f = 𝟙`, a compact generator
`P` of `D_qc(X)` exists and `0 ∈ D_qc(X)`, so all hypotheses of `isZero_iff_isZero_push_tensorObj`
hold. -/
theorem isZero_iff_isZero_push_tensorObj_nonVacuity (h06 : Tag06UQInput B S hS)
    (hsuppT : Supported.SupportTriangulatedInput B S hS) (h0AEC : Supported.Tag0AECInput B S hS)
    (h0AED : Supported.Tag0AEDInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
    (hqsA : Supported.AffineQuasiSeparatedInput B S hS)
    (hqcI : Statements.IsQuasiCompactOfIsIsoInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (_ : IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1)
      (_ : IsAbsolutelyQuasiSeparated B S hS hZ (Supported.representedSpace T₀).1),
      IsQcqsHom hZ (𝟙 (Supported.representedSpace T₀)) ∧
      (∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Supported.representedSpace T₀).1
          (Supported.representedSpace T₀).2, IsCompactGeneratorQc P) ∧
      Dqc (Supported.representedSpace T₀) 0 := by
  obtain ⟨hqc, hqs, -, -⟩ := Supported.nonVacuity_affine_univ hqsA hZ T₀ hT₀
  exact ⟨hqc, hqs, QuasiPerfect.isQcqsHom_id hZ hqcI hqc hqs,
    exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 _ hqc hZ hqs,
    Dqc_of_isZero (isZero_zero _)⟩

/-- **Lemma 5.14, non-vacuity**: over an affine locally Noetherian base `S`, `𝟙` of the base space
is a separated morphism of finite presentation between Noetherian spaces with a Nagata
compactification, and `0 ∈ D^+_qc`; so all hypotheses of `exists_isGE_upperShriek_obj` hold. -/
theorem exists_isGE_upperShriek_obj_nonVacuity (h06LT : Statements.Tag06LTInput B S hS)
    (hqc : Statements.IsQuasiCompactOfIsIsoInput B S hS)
    (huc : Statements.UniversallyClosedOfIsIsoInput B S hS)
    (hqs : Statements.AffineQuasiSeparatedInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    IsNoethSepFpHom hZ (𝟙 (baseSpace B S hS)) ∧
      Nonempty (Compactification (𝟙 (baseSpace B S hS))) ∧
      ∃ a : ℤ, (zeroQc (baseSpace B S hS)).obj.IsGE a := by
  obtain ⟨h1, -, h3⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS h06LT hqc
      huc hqs hZ
  exact ⟨h1, h3, ⟨0, DerivedCategory.TStructure.t.isGE_of_isZero (isZero_zero _) 0⟩⟩

/-- **Proposition 5.6, non-vacuity**: on an affine space `X = h_{T₀}`, with `S' = Y₁ = Y₂ = X` and
`f₁ = f₂ = 𝟙`, all spaces are quasi-compact and quasi-separated and `0 ∈ D_qc(X ×_X X)`, so all
hypotheses of `isQuasiPerfect_snd_iff_perf_transformOver_obj` other than
`BoxObjIsCompactGeneratorQcStatement` (proved in `SpacesVerified`) hold. -/
theorem isQuasiPerfect_snd_iff_perf_transformOver_obj_nonVacuity (hqsA :
    Supported.AffineQuasiSeparatedInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (Supported.representedSpace T₀).1 ∧
      Dqc (pullback (𝟙 (Supported.representedSpace T₀)) (𝟙 (Supported.representedSpace T₀))) 0 :=
  let h := Supported.nonVacuity_affine_univ hqsA hZ T₀ hT₀
  ⟨h.1, h.2.1, Dqc_of_isZero (isZero_zero _)⟩

/-- **Lemma 5.10, non-vacuity**: on an affine space `X = h_{T₀}`, with `f = 𝟙`, `E = 0` and
`P = 0`, all hypotheses of `isQuasiPerfect_sheafHomObj_upperTimes_of_perf` hold. -/
theorem isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity (hqsA :
    Supported.AffineQuasiSeparatedInput B S hS)
    (hqcI : Statements.IsQuasiCompactOfIsIsoInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (_ : IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1)
      (_ : IsAbsolutelyQuasiSeparated B S hS hZ (Supported.representedSpace T₀).1),
      IsQcqsHom hZ (𝟙 (Supported.representedSpace T₀)) ∧
      IsQuasiPerfect (𝟙 (Supported.representedSpace T₀)) 0 ∧
      IsPseudoCoherent (Supported.representedSpace T₀) 0 ∧
      Perf (Supported.representedSpace T₀) (zeroQc (Supported.representedSpace T₀)).obj := by
  obtain ⟨hqc, hqs, -, -⟩ := Supported.nonVacuity_affine_univ hqsA hZ T₀ hT₀
  exact ⟨hqc, hqs, QuasiPerfect.isQcqsHom_id hZ hqcI hqc hqs,
    isQuasiPerfect_of_isZero _ (isZero_zero _), IsPseudoCoherent_of_isZero (isZero_zero _),
    Perf_of_isZero (isZero_zero _)⟩

/-- **Lemma 5.11, non-vacuity**: on an affine space `X = h_{T₀}`, with `f = 𝟙`, a coherator
`adjY : i ⊣ Q` of `X` exists and `0 ∈ D_qc(X)`, so all hypotheses of
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom` hold. -/
theorem isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity (hqsA :
    Supported.AffineQuasiSeparatedInput B S hS)
    (hqcI : Statements.IsQuasiCompactOfIsIsoInput B S hS) (h0CR4 : Tag0CR4Input B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (_ : IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1)
      (_ : IsAbsolutelyQuasiSeparated B S hS hZ (Supported.representedSpace T₀).1),
      IsQcqsHom hZ (𝟙 (Supported.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Supported.representedSpace T₀) ⥤
          (Dqc (Supported.representedSpace T₀)).FullSubcategory,
        Nonempty ((Dqc (Supported.representedSpace T₀)).ι ⊣ Q)) ∧
      Dqc (Supported.representedSpace T₀) 0 := by
  obtain ⟨hqc, hqs, -, -⟩ := Supported.nonVacuity_affine_univ hqsA hZ T₀ hT₀
  exact ⟨hqc, hqs, QuasiPerfect.isQcqsHom_id hZ hqcI hqc hqs,
    ⟨_, ⟨coheratorAdj h0CR4 hZ _ hqc hqs⟩⟩, Dqc_of_isZero (isZero_zero _)⟩

end RelativeFM.Spaces.QuasiPerfectRest
