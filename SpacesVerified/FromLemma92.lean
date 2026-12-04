/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Equivalences.Remark26
import SpacesVerified.ReflexiveLocus
import SpacesVerified.Lemma102
import SpacesVerified.PointsSupport
import SpacesVerified.BaseChangeAdjoints.Lemma92
import SpacesVerified.DescentAscent.Equivalences
import Spaces.Openness.Corollary125
import Spaces.Openness.Partners

/-!
# GL26 §10 and §12 with Lemma 9.2 proved

The results of GL26 that rest on **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`,
proved as `isIso_relativeDualBaseChange_unconditional`,
`SpacesVerified/BaseChangeAdjoints/Lemma92.lean`), with every
premise and every tagged input proved:

* **Proposition 10.11 (2)** (`prop:descent`, `prop:descent2_closed`),
  `descent_dbCoh_closedFibres_unconditional`;
* **Theorem 10.13** (`thm:descent_ascent`), `tfae_descentAscent_unconditional`, and
  **Theorem 1.6** (`introthm:descent_ascent`), `tfae_descentAscent_closedFibres_unconditional`;
* **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`), **Theorem 12.3**
  (`thm:openness_for_equivalence_fullfaithful_dbcoh`), **Corollary 12.4** (`cor:deform`),
  **Theorem 12.9** (`thm:fm_locus_weak_approx`), `isOpen_FMLocus_and_preimage_FMLocus_eq`, and
  **Theorem 1.2** (`thm:fm_locus`);
* **Corollary 12.5** (`cor:FM_partners_detects_surjectivity`),
  `fFOrEquivOn_dbCoh_baseChange_and_surjective_descent_unconditional`,
  and its "in particular" clause, `areFourierMukaiPartners_baseChange_unconditional`.

The premises discharged here include Lemma 9.2, Corollary 9.4
(`BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional`), Proposition 10.12
(`DescentAscent.ascent_dbCoh_quasiAffine_unconditional`), closed points of finite type
(`closedPointFiniteType`), Lemma 2.9 (`PointsSupport.supp_eq_derivedFibreSupport_unconditional`),
Lemmas 3.2, 6.7
(`Section6.quasiAffinePushConservativeStatement_unconditional`,
`Section6.perfectLocusIsOpenStatement_unconditional`), Lemma 6.1
(`existsIsGEIffHomShiftEqZeroStatement_unconditional`),
Corollary 1.4 and Propositions 3.12, 6.2.  The statements are those of `Spaces/DescentAscent/` and
`Spaces/Openness/`, with the deviations recorded there.  Non-vacuity: the identities of the base
space with `K = 0` (`setup_hypotheses_satisfiable_unconditional`).

## Main results

* `fFOrEquivOn_fibreTransform_iff_of_point_eq_unconditional`: Lemma 12.2
  (`lem:independence_for_rep_with_ff_or_eq`).
* `isOpen_FMLocus_fmLocus_and_preimage_eq_unconditional`: Theorem 1.2 (`thm:fm_locus`).
* `isOpen_FMLocus_and_isOpen_fmLocus_unconditional`: Theorem 12.3
  (`thm:openness_for_equivalence_fullfaithful_dbcoh`).
* `isOpen_FMLocus_and_preimage_FMLocus_eq`: Theorem 12.9 (`thm:fm_locus_weak_approx`).
* `descent_dbCoh_closedFibres_unconditional`: Proposition 10.11 (2) (`prop:descent`, case
  `prop:descent2_closed`).
* `tfae_descentAscent_unconditional`: Theorem 10.13 (`thm:descent_ascent`).
* `tfae_descentAscent_closedFibres_unconditional`: Theorem 1.6 (`introthm:descent_ascent`).
* `preimage_fmLocus_eq_and_preimage_FMLocus_eq_unconditional`: Corollary 12.4 (`cor:deform`).
* `fFOrEquivOn_dbCoh_baseChange_and_surjective_descent_unconditional`: Corollary 12.5
  (`cor:FM_partners_detects_surjectivity`).
* `areFourierMukaiPartners_baseChange_unconditional`: Corollary 12.5 (1), "in particular"
  (`cor:FM_partners_detects_surjectivity`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`), unconditional:
`Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange` with every premise
(Lemma 9.2 among them) and input proved. -/
@[paper GL26 "lem:independence_for_rep_with_ff_or_eq"]
theorem fFOrEquivOn_fibreTransform_iff_of_point_eq_unconditional :
    FibreRepresentativeIndependenceStatement B S hS :=
  Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange (h06 := tag06UQ B S
      hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h44 := fun hZ =>
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (h92 := isIso_relativeDualBaseChange_unconditional B S hS) (h312 :=
        Section6.perfOfTensorPointBoundedStatement_holds
        B S hS)
    (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (h32 :=
        Section6.quasiAffinePushConservativeStatement_unconditional B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS)
    (h94 := BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional B S hS)

/-- **Theorem 1.2** (`thm:fm_locus`), unconditional:
`Openness.isOpen_FMLocus_fmLocus_and_preimage_eq_of_relativeDualBaseChange` with
every premise (Lemma 9.2 among them) and input proved. -/
@[paper GL26 "thm:fm_locus"]
theorem isOpen_FMLocus_fmLocus_and_preimage_eq_unconditional :
    FMLociIsOpenAndBaseChangeStatement B S hS :=
  Openness.isOpen_FMLocus_fmLocus_and_preimage_eq_of_relativeDualBaseChange (h06 := tag06UQ B S hS)
      (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h44 := fun hZ =>
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (h92 := isIso_relativeDualBaseChange_unconditional B S hS) (h312 :=
        Section6.perfOfTensorPointBoundedStatement_holds
        B S hS)
    (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (h32 :=
        Section6.quasiAffinePushConservativeStatement_unconditional B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS)
    (h94 := BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional B S hS)
    (h29 := PointsSupport.supp_eq_derivedFibreSupport_unconditional (B := B) (S := S) (hS := hS))
    (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S hS) (h67 :=
        Section6.perfectLocusIsOpenStatement_unconditional B S hS)
    (h0GFD := tag0GFD B S hS) (h54 := fun hZ =>
        boxObjIsCompactGeneratorQcStatement_holds_unconditional hZ)
    (h09JB := tag09JB B S hS)
    (h14 := Section6.isRelativelyPerfect_iff_transformOver_preserves_unconditional (B := B) (S := S)
        (hS := hS))
    (h61 := existsIsGEIffHomShiftEqZeroStatement_unconditional B S hS) (hpush :=
        properPushforwardMinusCoh B S hS)

/-- **Theorem 12.3** (`thm:openness_for_equivalence_fullfaithful_dbcoh`), unconditional:
`Openness.isOpen_FMLocus_and_isOpen_fmLocus` with every premise (Lemma 9.2 among them) and input
proved. -/
@[paper GL26 "thm:openness_for_equivalence_fullfaithful_dbcoh"]
theorem isOpen_FMLocus_and_isOpen_fmLocus_unconditional :
    FMLociIsOpenStatement (B := B) (S := S) (hS := hS) :=
  Openness.isOpen_FMLocus_and_isOpen_fmLocus (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (h08IKp := properness08IK B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h62 :=
        isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS)
    (h44 := fun hZ => quasiAffinePushReflectsBoundedStatement_unconditional hZ) (h92 :=
        isIso_relativeDualBaseChange_unconditional
        B S hS)
    (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS) (h32 :=
        Section6.quasiAffinePushConservativeStatement_unconditional B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS)
    (h29 := PointsSupport.supp_eq_derivedFibreSupport_unconditional (B := B) (S := S) (hS := hS))
    (h94 := BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS) (hempty := supportEmpty B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (h08IK := tag08IK B S hS) (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)

/-- **Theorem 12.9** (`thm:fm_locus_weak_approx`), unconditional.  Consider proper flat morphisms
`f₁ : Y₁ ⟶ S'` and `f₂ : Y₂ ⟶ S'` with `S'` Noetherian, and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  Then
(1) `FM(E)` is an open subset of `|S'|`; (2) `FM(E)` commutes with arbitrary base change: for every
morphism `t : T ⟶ S'` of algebraic spaces, `|t|⁻¹(FM(E)) = FM(L(t')^*E)`.
(`Openness.isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq` with Lemma 12.2,
Theorem 12.3 and every input proved; `Y₁`, `Y₂` are
Noetherian, being proper over `S'`.) -/
@[paper GL26 "thm:fm_locus_weak_approx"]
theorem isOpen_FMLocus_and_preimage_FMLocus_eq (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : DbCoh _ E) :
    IsOpen (FMLocus f₁ f₂ E) ∧
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
        ptsMap t ⁻¹' FMLocus f₁ f₂ E =
          FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t E) :=
  have h := Openness.isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq (h312 :=
      Section6.perfOfTensorPointBoundedStatement_holds B S hS)
    (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h67 :=
        Section6.perfectLocusIsOpenStatement_unconditional B S hS)
    (h32 := Section6.quasiAffinePushConservativeStatement_unconditional B S hS) (h08IK :=
        properness08IK B S hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
    (h08F4 := tag08F4 B S hS) (h08FA := tag08FA B S hS) (h08F5 := tag08F5 B S hS)
    (h08FAb := tag08FABound B S hS) (hPq := perfectQcoh B S hS) (h08IN := tag08IN B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (hZ := hZ) (hN := properNoetherian B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS) (hex := flatPullbackExact B S hS)
    (hqcO := openSubspaceQuasiCompact B S hS) (h06 := tag06UQ B S hS) (h09M8 := tag09M8 B S hS)
    (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsuppT := supportTriangulated B S hS) (h08F3 := tag08F3 B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (h0GFD := tag0GFD B S hS)
    (h54 := boxObjIsCompactGeneratorQcStatement_holds_unconditional hZ) (h09JB := tag09JB B S hS)
    (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (h08IR := tag08IR B S hS) (hsrc := quasiCompactSource B S hS)
    (h44 := quasiAffinePushReflectsBoundedStatement_unconditional hZ) (htor := torIndependentOfFlat
        B S hS)
    (hsymm := torIndependentSymm B S hS)
    (h14 := Section6.isRelativelyPerfect_iff_transformOver_preserves_unconditional (B := B) (S := S)
        (hS := hS))
    (h61 := existsIsGEIffHomShiftEqZeroStatement_unconditional B S hS) (hpush :=
        properPushforwardMinusCoh B S hS)
    (h08IKl := tag08IK B S hS) (h08HP := tag08HP B S hS) (hiso := coherentOfIso B S hS)
    (hle := tensorIsLE B S hS) (h122 := fFOrEquivOn_fibreTransform_iff_of_point_eq_unconditional B S
        hS)
    (h123 := isOpen_FMLocus_and_isOpen_fmLocus_unconditional B S hS) (f₁ := f₁) (f₂ := f₂) (hS' :=
        hS') (hf₁ := hf₁)
    (hfl₁ := hfl₁) (hf₂ := hf₂) (hfl₂ := hfl₂) (hE := hE)
  ⟨h.1, h.2.1⟩

/-- **Proposition 10.11 (2)** (`prop:descent`, case `prop:descent2_closed`), unconditional:
`DescentAscent.descent_dbCoh_closedFibres` with every premise (Lemma 9.2, Corollary 9.4, closed
points of finite type, Lemma 2.9, Propositions 3.12, 6.2, Lemma 4.4) and input proved. -/
@[paper GL26 "prop:descent" "(2)"]
theorem descent_dbCoh_closedFibres_unconditional :
    DescentDbCohClosedFibresStatement B S hS :=
  DescentAscent.descent_dbCoh_closedFibres (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h44 := fun hZ =>
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (h92 := isIso_relativeDualBaseChange_unconditional B S hS) (h312 :=
        Section6.perfOfTensorPointBoundedStatement_holds
        B S hS)
    (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (hqs := affineQuasiSeparatedYoneda B S hS)
    (h29 := PointsSupport.supp_eq_derivedFibreSupport_unconditional (B := B) (S := S) (hS := hS))
    (hfin := closedPointFiniteType B S hS)
    (h94 := BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional B S hS)

/-- **Theorem 10.13** (`thm:descent_ascent`), unconditional:
`DescentAscent.tfae_descentAscent_of_rightAdjoint_dbCoh`
with every premise (Lemma 9.2, Corollary 9.4, closed points of finite type) and input proved. -/
@[paper GL26 "thm:descent_ascent"]
theorem tfae_descentAscent_unconditional :
    DescentAscentTFAEStatement B S hS :=
  DescentAscent.tfae_descentAscent_of_rightAdjoint_dbCoh (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B
      S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h44 := fun hZ =>
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (h92 := isIso_relativeDualBaseChange_unconditional B S hS) (h312 :=
        Section6.perfOfTensorPointBoundedStatement_holds
        B S hS)
    (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (h32 :=
        Section6.quasiAffinePushConservativeStatement_unconditional B S hS)
    (hfl := isFlatId B S hS) (hqs := affineQuasiSeparatedYoneda B S hS)
    (h29 := PointsSupport.supp_eq_derivedFibreSupport_unconditional (B := B) (S := S) (hS := hS))
    (hfin := closedPointFiniteType B S hS)
    (h94 := BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional B S hS)

/-- **Theorem 1.6** (`introthm:descent_ascent`), unconditional:
`DescentAscent.tfae_descentAscent_closedFibres_of_rightAdjoint_dbCoh`
with every premise (Lemma 9.2 among them) and input proved. -/
@[paper GL26 "introthm:descent_ascent"]
theorem tfae_descentAscent_closedFibres_unconditional :
    DescentAscentClosedFibresTFAEStatement B S hS :=
  DescentAscent.tfae_descentAscent_closedFibres_of_rightAdjoint_dbCoh (h06 := tag06UQ B S hS) (h08F3
      := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h44 := fun hZ =>
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (h92 := isIso_relativeDualBaseChange_unconditional B S hS) (h312 :=
        Section6.perfOfTensorPointBoundedStatement_holds
        B S hS)
    (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (h32 :=
        Section6.quasiAffinePushConservativeStatement_unconditional B S hS)
    (hfl := isFlatId B S hS) (hqs := affineQuasiSeparatedYoneda B S hS)
    (h29 := PointsSupport.supp_eq_derivedFibreSupport_unconditional (B := B) (S := S) (hS := hS))
    (hfin := closedPointFiniteType B S hS)
    (h94 := BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional B S hS)

/-- **Corollary 12.4** (`cor:deform`), unconditional:
`Openness.preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence` with Lemma 12.2
proved (`fFOrEquivOn_fibreTransform_iff_of_point_eq_unconditional`).  In Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent
and relatively perfect over each `Y_i`, `|t|⁻¹(fm(K)) = fm(L(t')^*K)` and
`|t|⁻¹(FM(K)) = FM(L(t')^*K)`. -/
@[paper GL26 "cor:deform"]
theorem preimage_fmLocus_eq_and_preimage_FMLocus_eq_unconditional : FMLociBaseChangeStatement B S hS
    :=
  Openness.preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence (tag08F4 B S
      hS) (fFOrEquivOn_fibreTransform_iff_of_point_eq_unconditional B S hS)

/-- **Corollary 12.5** (`cor:FM_partners_detects_surjectivity`), unconditional: in Setup 2.20
(`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` proper flat), let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`.

1. If `Φ_K` is fully faithful (resp. an equivalence) on `D^b_coh`, then so is `Φ_{L(t')^*K}`.
2. If `t` is surjective and `Φ_{L(t')^*K}` is fully faithful (resp. an equivalence) on `D^b_coh`,
   then so is `Φ_K`.

`Openness.fFOrEquivOn_dbCoh_baseChange_and_surjective_descent` with Proposition 10.12, Theorem
10.13, Corollaries 12.4 and 9.4 and every
input proved. -/
@[paper GL26 "cor:FM_partners_detects_surjectivity"]
theorem fFOrEquivOn_dbCoh_baseChange_and_surjective_descent_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Spaces.Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    (FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
        FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K)) ∧
      (IsSurjective B S hS t.hom →
        FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) →
        FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) :=
  Openness.fFOrEquivOn_dbCoh_baseChange_and_surjective_descent (h06 := tag06UQ B S hS) (h08F3 :=
      tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (h0E55 := tag0E55 B S hS) (h0CR4 := tag0CR4 B S hS)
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
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS) (h08IR := tag08IR B S hS)
    (hTF := torIndependentOfFlat B S hS) (hTS := torIndependentSymm B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h44 := fun hZ => quasiAffinePushReflectsBoundedStatement_unconditional hZ) (hqs :=
        affineQuasiSeparatedYoneda B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (hZ := hZ)
    f₁ f₂ t (DescentAscent.ascent_dbCoh_quasiAffine_unconditional B S hS)
    (tfae_descentAscent_unconditional B S hS)
        (preimage_fmLocus_eq_and_preimage_FMLocus_eq_unconditional B S hS) hS' hT hf₁ hfl₁
    hf₂ hfl₂ hKq hKpc h1 h2 equiv
    (fun _ => BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional B S hS)

/-- **Corollary 12.5 (1), "in particular"** (`cor:FM_partners_detects_surjectivity`),
unconditional: in Setup 2.20 (`t : T ⟶ S'` a morphism of Noetherian algebraic spaces,
`f_i : Y_i ⟶ S'` proper flat), if `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners, then
`Y₁ ×_{S'} T` and `Y₂ ×_{S'} T` are Fourier–Mukai `T`-partners
(`Openness.areFourierMukaiPartners_baseChange` with every premise and input proved). -/
@[paper GL26 "cor:FM_partners_detects_surjectivity" "(in particular)"]
theorem areFourierMukaiPartners_baseChange_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (h : AreFourierMukaiPartners f₁ f₂) :
    AreFourierMukaiPartners (pullback.snd f₁ t) (pullback.snd f₂ t) :=
  Openness.areFourierMukaiPartners_baseChange (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (h0E55 := tag0E55 B S hS) (h0CR4 := tag0CR4 B S hS)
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
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS) (h08IR := tag08IR B S hS)
    (hTF := torIndependentOfFlat B S hS) (hTS := torIndependentSymm B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h44 := fun hZ => quasiAffinePushReflectsBoundedStatement_unconditional hZ) (hqs :=
        affineQuasiSeparatedYoneda B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (hZ := hZ)
    f₁ f₂ t (Section6.isRelativelyPerfect_iff_transformOver_preserves_unconditional (B := B) (S :=
        S) (hS := hS))
    (existsIsGEIffHomShiftEqZeroStatement_unconditional B S hS) (properPushforwardMinusCoh B S hS)
    (DescentAscent.ascent_dbCoh_quasiAffine_unconditional B S hS) (tfae_descentAscent_unconditional
        B S hS)
    (preimage_fmLocus_eq_and_preimage_FMLocus_eq_unconditional B S hS)
        (BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional B S hS)
    hS' hT hf₁ hfl₁ hf₂ hfl₂ h

end RelativeFM.SpacesVerified
