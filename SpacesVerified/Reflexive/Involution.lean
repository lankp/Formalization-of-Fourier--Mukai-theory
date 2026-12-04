/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Reflexive.Involution
import SpacesVerified.Duality.RepresentedCoherentNonVacuity
import SpacesVerified.Dualizable
import SpacesVerified.Properness
import SpacesVerified.QuasiPerfect

/-!
# GL26 Lemma 8.5, unconditional

GL26 **Lemma 8.5** (`lem:involution_for_f_perfect`) with every input proved:
`isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional`.  It is
`Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek` with

* its premises discharged: Lemma 5.15 by `Duality.upperShriekPreservesDplusCohStatement_holds`
  (`SpacesVerified/Duality/Lemma515.lean`), Lemma 5.7 by
  `isQuasiPerfect_of_isRelativelyPerfect_unconditional`
  (`SpacesVerified/Properness.lean`) and Lemma 5.3 (3) by
  `isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`
  (`SpacesVerified/QuasiPerfect.lean`);
* its tagged inputs (those of Lemma 2.22, Lemma 5.3 (2) and Proposition 5.16) discharged by the
  AxiomMath theorems recorded in `SpacesVerified`.

## Main results

* `isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional`: **Lemma 8.5** for `f`
  separated of finite presentation, with the derived sheaf Hom:
  `E ⟶ ℝ𝓗om(ℝ𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism and `E` is derived
  `f^!𝒪_X`-reflexive.
* `isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect`: **Lemma 8.5**, as stated, for `f`
  proper between Noetherian algebraic spaces and the internal Hom `𝐑𝓗om` of `D_qc(Y)`.
* `isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional`: Lemma 5.3 (3) in the statement
  form taken by Lemma 8.5 and Proposition 9.3.

## Implementation notes

The statement is that of `Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek`,
as stated in GL26 (with `f` taken
separated of finite presentation, which follows from `f` proper between Noetherian spaces).
Non-vacuity: `isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional_nonVacuity`
(`f = 𝟙_{h_S}` over an
affine Noetherian base, `E = 0`).

## References

* GL26, Lemma 8.5 (`lem:involution_for_f_perfect`); Lemmas 2.22, 5.3, 5.7, 5.15, Proposition
  5.16, Proposition 9.3.

## Tags

reflexive complex, dualizing complex, upper shriek, relatively perfect, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Reflexive

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Reflexive RelativeFM.SpacesVerified.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 5.3** (`lem:quasi-perfect_bounded`), claim (3), in the statement form taken by
Lemma 8.5 and Proposition 9.3 (`Spaces.Reflexive.IsPseudoCoherentSheafHomObjUpperTimesStatement`):
`isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`. -/
theorem isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional (hZ : B.Contains (⊤_
    Scheme.{u})) :
    IsPseudoCoherentSheafHomObjUpperTimesStatement hZ (tag08FA B S hS) (tag0E55 B S hS)
      (structureSheafQcoh B S hS) :=
  fun f hf hXqc _ hE hpc hY hω => isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc f hf hXqc
      hE hpc hY hω

/-- **Lemma 8.5** (`lem:involution_for_f_perfect`), unconditional.  Let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces, taken separated of finite presentation (which follows),
and `f = p ∘ j` a Nagata compactification defining `f^!`.  If `E` is an
`f`-perfect pseudo-coherent complex on `Y`, then the canonical morphism
`E ⟶ ℝ𝓗om(ℝ𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism; in fact `E` is derived
`f^!𝒪_X`-reflexive.  As stated in GL26.  This is
`Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek` with its premises
(Lemmas 5.15, 5.7 and 5.3 (3)) and inputs proved. -/
@[paper GL26
  "lem:involution_for_f_perfect" "for f separated of finite presentation, with the sheaf Hom"]
theorem isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional {hZ : B.Contains (⊤_
    Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsNoethSepFpHom hZ f)
    (hfp : IsProperHom f) (c : Compactification f) {E : D B S hS Y}
    (hrp : IsRelativelyPerfect f E) (hpc : IsPseudoCoherent Y E) :
    IsIso (reflexMap E ((upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
        (quasiCompactSource B S hS) c hf.noetherian_target.1 hf.noetherian_target.2.1).obj
          (QuasiPerfectRest.structureQcObj X)).obj) ∧
      IsDerivedReflexive E ((upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
        (quasiCompactSource B S hS) c hf.noetherian_target.1 hf.noetherian_target.2.1).obj
          (QuasiPerfectRest.structureQcObj X)).obj :=
  Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek (hcoi := coherentOfIso B S hS)
      (hcoz := coherentOfIsZero B S hS)
    (hZ := hZ) (h08FA := tag08FA B S hS) (h08F4 := tag08F4 B S hS) (h0E55 := tag0E55 B S hS)
    (hqcs := quasiCompactSource B S hS) (h08F5 := tag08F5 B S hS)
    (hO := structureSheafQcoh B S hS) (h0A8A := tag0A8A B S hS) (h0CR4 := tag0CR4 B S hS)
    (h08FAb := tag08FABound B S hS) (htr := qcohTruncLE B S hS) (hPq := perfectQcoh B S hS)
    (h09M8 := tag09M8 B S hS) (h09MB := tag09MB B S hS) (hbd := perfectBoundedAbove B S hS)
    (h0GFH := tag0GFH B S hS) (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS)
    (h073B := tag073B B S hS) (hcounit := openImmersionCounit B S hS)
    (hres := etaleRestrictionSupport B S hS) (hsuppT := supportTriangulated B S hS)
    (hEDS := edsOfComplSubset B S hS) (h08GGu := tag08GGUnit B S hS)
    (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS) (h08IN := tag08IN B S hS)
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (h0GFD := tag0GFD B S hS)
    (h57 := isQuasiPerfect_of_isRelativelyPerfect_unconditional) (h515 :=
        upperShriekPreservesDplusCohStatement_holds hZ)
    (h53 := isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional hZ) hf hfp c hrp hpc

/-- **Lemma 8.5** (`lem:involution_for_f_perfect`), unconditional, as stated: let `f : Y ⟶ X`
be a proper morphism of Noetherian algebraic spaces, `f^!` defined by a Nagata compactification
`c`, and `E` an `f`-perfect pseudo-coherent complex on `Y`.  Then the canonical morphism
`E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism, for `𝐑𝓗om` the internal Hom of
`D_qc(Y)` given by a coherator `adj` (Lemma 2.11), and `E` is derived `f^!𝒪_X`-reflexive.

As in GL26: `f` is a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` (`isNoethSepFpHom_of_isProperHom`),
`isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional` gives the isomorphism for the
derived sheaf Hom `ℝ𝓗om` and the
reflexivity, and Lemma 2.11 with Stacks 0A8A passes to `𝐑𝓗om`: `f^!𝒪_X ∈ D^+_coh(Y)` (Lemma
5.15), so `ℝ𝓗om(E, f^!𝒪_X)` and `ℝ𝓗om(𝐑𝓗om(E, f^!𝒪_X), f^!𝒪_X)` have quasi-coherent cohomology,
and the two canonical morphisms correspond (`isIso_qcReflexMap_iff`). -/
@[paper GL26 "lem:involution_for_f_perfect"]
theorem isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect
    {hZ : B.Contains (⊤_ Scheme.{u})} {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hY : IsNoetherianSpace hZ Y) (hX : IsNoetherianSpace hZ X) (hfp : IsProperHom f)
    (c : Compactification f) {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory}
    (adj : (Spaces.Dqc Y).ι ⊣ Q) {E : D B S hS Y} (hrp : IsRelativelyPerfect f E)
    (hpc : IsPseudoCoherent Y E) :
    IsIso (qcReflexMap (tag08F5 B S hS) adj ⟨E, hrp.1⟩
        ((upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
          (quasiCompactSource B S hS) c hX.1 hX.2.1).obj (QuasiPerfectRest.structureQcObj X))) ∧
      IsDerivedReflexive E ((upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
        (quasiCompactSource B S hS) c hX.1 hX.2.1).obj
          (QuasiPerfectRest.structureQcObj X)).obj := by
  have hf := BaseChangeAdjoints.isNoethSepFpHom_of_isProperHom hZ hY hX hfp
  obtain ⟨hδ, hrefl⟩ := isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional hf hfp c
      hrp hpc
  refine ⟨?_, hrefl⟩
  set A := (upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
    (quasiCompactSource B S hS) c hX.1 hX.2.1).obj (QuasiPerfectRest.structureQcObj X)
  have hA : Coherence.DplusCoh Y A.obj := Duality.upperShriekPreservesDplusCohStatement_holds hZ hf
      c _
    (structureQcObj_mem_dplusCoh (hcoi := coherentOfIso B S hS) (hcoz := coherentOfIsZero B S hS)
      hZ hX)
  have hAqc : DplusQc Y A.obj := ⟨hA.1, fun n => (hA.2 n).1⟩
  have hD : Spaces.Dqc Y (sheafHomObj E A.obj) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent (tag0A8A B S hS) hpc hAqc
  have := isIso_counit_app_of_mem adj hD
  have hDD : Spaces.Dqc Y (sheafHomObj ((Spaces.Dqc Y).ι.obj ((qcHom adj ⟨E, hrp.1⟩).obj A))
      A.obj) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent (tag0A8A B S hS)
      (Properness.isPseudoCoherent_of_iso (asIso (adj.counit.app (sheafHomObj E A.obj))).symm
        hrefl.boundedPseudoCoherent_sheafHom.2) hAqc
  exact (isIso_qcReflexMap_iff (tag08F5 B S hS) adj ⟨E, hrp.1⟩ A hD hDD).2 hδ

open ZeroObject in
/-- **Non-vacuity of Lemma 8.5**, unconditional: over an affine Noetherian base `S`, `f = 𝟙_{h_S}`
is a proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a Nagata compactification `c`, `E = 0` is
`f`-perfect and pseudo-coherent, and the conclusion of
`isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional` holds. -/
theorem isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional_nonVacuity (hZ : B.Contains
    (⊤_ Scheme.{u})) [IsAffine S] [IsNoetherian S] :
    ∃ (hf : IsNoethSepFpHom hZ (𝟙 (baseSpace B S hS))) (_ : IsProperHom (𝟙 (baseSpace B S hS)))
      (c : Compactification (𝟙 (baseSpace B S hS))),
      IsRelativelyPerfect (𝟙 (baseSpace B S hS)) (0 : D B S hS (baseSpace B S hS)) ∧
      IsPseudoCoherent (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) ∧
      IsIso (reflexMap (0 : D B S hS (baseSpace B S hS))
        ((upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
          (quasiCompactSource B S hS) c hf.noetherian_target.1 hf.noetherian_target.2.1).obj
            (QuasiPerfectRest.structureQcObj (baseSpace B S hS))).obj) := by
  obtain ⟨hf, hfp, ⟨c⟩⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS
      (tag06LT B S hS)
    (isQuasiCompactOfIsIso B S hS) (universallyClosedOfIsIso B S hS)
    (affineQuasiSeparated B S hS) hZ
  have hrp := isRelativelyPerfect_of_isZero (𝟙 (baseSpace B S hS))
    (isZero_zero (D B S hS (baseSpace B S hS)))
  have hpc := IsPseudoCoherent_of_isZero (isZero_zero (D B S hS (baseSpace B S hS)))
  exact ⟨hf, hfp, c, hrp, hpc, (isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional hf
      hfp c hrp hpc).1⟩

end RelativeFM.SpacesVerified.Reflexive

open RelativeFM.SpacesVerified.Reflexive in
#print axioms isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional
open RelativeFM.SpacesVerified.Reflexive in
#print axioms isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional
open RelativeFM.SpacesVerified.Reflexive in
#print axioms isIso_reflexMap_and_isDerivedReflexive_upperShriek_unconditional_nonVacuity
open RelativeFM.SpacesVerified.Reflexive in
#print axioms isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect
