# Open inputs of the older layer

This file lists every named hypothesis of the tree: the structures and `Prop`s that a declaration
takes as an argument in place of a proof (`…Input`, `…Interface`, and the few named `Prop`s of
the same kind).  The open ones live in the older layer `FourierMukai/Scheme/` (abstract
interfaces, affine models, and the repository's own scheme model `Dqc X`, `DqcSupported X Z`,
`SchemeD X` built on Mathlib's `DerivedCategory X.Modules`).  They are open items, not permitted
inputs (`CLAUDE.md`, hard rule 2), and no result of GL26 or LP26 depends on them: no declaration
that `results/COVERAGE.md` or a `@[paper]` tag names for a numbered result of GL26 or LP26 takes
one of the open inputs below.  The only named `Prop` of `FourierMukai/` among the hypotheses of a
tagged declaration is `StacksInterface.Tag09SN` (Stacks 09SN), taken by the variants of GL26
Lemmas 2.4 and 2.5 tagged `"Stacks 09SN as a hypothesis"`; `Spaces.Stacks.tag09SN` proves it from
AxiomMath, and the forms as printed take no hypothesis (§3).

`WeakApprox/` has no named hypothesis.

Marks in the consumer columns: **[P]** a declaration pinned in a
`results/statement-baseline*.txt`, **[A]** one with a `#print axioms` line in
`FourierMukai/Audit.lean`.

## 1. Inputs of `Spaces`

`Spaces` has 130 tagged AxiomMath inputs (`def …Input : Prop`, each an AxiomMath theorem
outside the import closure of `Spaces`, stated verbatim): in `Spaces/AxiomMathInputs.lean`, the
`Inputs.lean` of each area, `Spaces/Supported/DetectingInputs.lean` and
`Spaces/BaseChange/TorIndependence.lean`.  All are proved: 129 in `SpacesVerified` by the
AxiomMath declarations they name, and `QuasiAffineCompInput` (Stacks 03WN) in `Spaces` itself
(`Spaces.Conservative.quasiAffineComp`); the bundle `Spaces.Supported.StepInputs` is
`SpacesVerified.stepInputs`.  `python3 scripts/verify_sources.py inputs` checks this (130 inputs
and 59 statements, all proved).  `Spaces.Supported.KoszulDetectionInput` is one of these
AxiomMath inputs, distinct from the proved `StacksInterface.KoszulDetectionInput` of §4.

## 2. Open named hypotheses (`FourierMukai/Scheme/`)

None of these is inhabited in the tree.  File names are relative to `FourierMukai/Scheme/`.

### 2.1 Neeman's weak approximability in the repository's scheme model

`NeemanSupportedWeakApproximability X Z` is Neeman 2024, Theorem 3.2(iv) for `D_qc,Z(X)` in the
repository's model.  Its counterpart over algebraic spaces, LP26 Corollary 1.2
(`cor:weak_approx_spaces`), is proved with no input (`Spaces.LP26.satisfiesWA_of_qcqs`).

| name (file) | assumes | consumers | GL26 / LP26 |
|---|---|---|---|
| `AffineSupportedSchemeComparisonInput A I` (`AffineSupportedSchemeBaseM1.lean`) | a triangulated equivalence `D_{V(I)}(A-Mod) ≌ D_qc,V(I)(Spec A)` carrying the standard `t`-structure to the restricted one | `neemanSupported_of_finiteIdeal`, **[P]** `neemanSupported_of_qc_closedComplement`, **[P]** `neemanSupportedWeakApproximability_of_isAffine` | affine base of LP26 Cor 1.2 in the repository's model.  It follows from Stacks 06Z0 in that model with support matching; over algebraic spaces the same comparison is proved (`Spaces.Affine.supportedComparison`, `isEquivalence_supportedComparison`) |
| `NeemanSupportedCoverInput` (`SchemeNeemanFiniteCoverAssembly.lean`) | the four steps of the finite-cover induction: affine base, transport along isomorphisms, excision `Z ⊆ U`, open/closed gluing | `toSetInductionData`, `neemanSupported_of_qcqs` (through `variable (J : …)`) | LP26 Cor 1.2 (scheme model); produced from the next two rows by `NeemanSupportedCoverInputWithoutExcision.toCoverInput` |
| `NeemanSupportedCoverInputWithoutExcision` (`SchemeSupportedExcision.lean`) | the same steps without excision | `NeemanSupportedCoverInputWithoutExcision.toCoverInput`, `neemanSupported_of_qcqs_with_stacksExcision` | as above |
| `StacksSupportedExcisionInput` (`SchemeSupportedExcision.lean`) | Stacks 08DF: for `Z ⊆ U`, a triangulated equivalence `D_qc,Z(U) ≌ D_qc,Z(X)` compatible with cohomology | **[A]** `neemanSupported_of_qcqs_of_frameInput`, `neemanSupportedWeakApproximability_of_stacksExcision`, `stacksExcisionDatum_closedComplement`, `NeemanSupportedCoverInputWithoutExcision.toCoverInput`, `neemanSupported_of_qcqs_with_stacksExcision` | LP26 Cor 1.2 (scheme model).  AxiomMath has 08DF (`PushforwardRestriction.isIso_derivedOpenPushforward_restrictionUnit_app_of_supported`) in its own model |
| `NeemanCompactSupportedCoverInput` (`OpenClosedGlue.lean`) | the four induction steps, with gluing only for `X` quasi-compact | `neemanCompact_toSetInductionData`, `neemanSupported_of_qcqs_with_compactGlue` (through `variable (K : …)`) | as above |
| `SupportedCategoryInput` (`OpenClosedCompletion.lean`) | for `X` qcqs and `Z` closed with quasi-compact complement: `HasCoproducts.{u+1} (D_qc,Z(X))`, `Tag09SRPaper (D_qc,Z(X))`, Neeman 3.2(iii) (the restricted standard `t`-structure is in the preferred class), and `CompactHomZeroAtTop (D_qc,Z(X))` | **[A]** `compact_open_closed_glue_of_frameInput`, **[A]** `neemanSupported_of_qcqs_of_frameInput` | over algebraic spaces the fields are Stacks 09SR (proved, §3), GL26 Lemma A.9 (`lem:preferred_eq_class`, `Spaces.AppendixA.pec_of_qcqs`) and LP26 Lemma 5.6 (`lem:perf_vanishing`, `Spaces.LP26.exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ`) |
| `OpenClosedFrameInput` (`OpenClosedCompletion.lean`) | for `X` qcqs, `V` quasi-compact open, `Z` closed: an `OpenClosedFrame`, i.e. the recollement `D_qc,Z∖V(X) → D_qc,Z(X) → D_qc,Z∩V(V)` with compact zero-detecting generators, compactly generated `t`-structures and the normalizing integer `m` | the same two **[A]** | over algebraic spaces the recollement is GL26 Lemma A.4 (`lem:spacey_recollement`, `Spaces.LP26.exists_recollement_dqcZ_of_isOpenImmersion`) and `m` is LP26 Lemma 4.3 (`lem:normalize`) |
| `DqcNeemanOpenClosedInput g`, `DqcSupportedNeemanOpenClosedInput g SX SZ SU` (`SchemeSupportedTwoOpen.lean`) | abbreviations of `PaperSchemeOpenClosedDerived`: LP26 Setup 4.4 data (`PaperSetupMainMinimal`, with approximation data on both ends) for an open/closed square of `D_qc`, resp. of supported `D_qc` | `neemanWeakApproximability_of_openClosed`, `neemanSupportedWeakApproximability_of_openClosed` | LP26 Thm 1.1 applied to a square of the repository's model; no instance is constructed |

### 2.2 Affine comparisons (Stacks 06Z0)

| name (file) | assumes | consumers | GL26 / LP26 |
|---|---|---|---|
| `AffineDerivedGammaInput A` (`AffineQCoh.lean`) | `RΓ : D((Spec A).Modules) ⥤ D(A)` with `tilde ⊣ RΓ` (Stacks 079W), unit a quasi-isomorphism, counit a quasi-isomorphism on objects with quasi-coherent cohomology (the two calculations of 06Z0, from 08D4 and 01XB), and exactness of `tilde` (01HV) | 21 declarations: the equivalences of `AffineQCoh.lean` (`affineRingDqcEquivalence`, `affineQCohDqcEquivalence`, …, `affineCohomologyComparisonOfInput`) and the transport of the affine Neeman package to `D_qc(Spec A)` in `SchemeNeemanTransport.lean` and `SchemeWeakApproxStatement.lean` (`regularModule_neemanWeakApproximability`, …) | none.  The field `tildeExact` is proved (`affineDerivedGammaInputOfTildeExact`); `RΓ` and its two cohomology calculations are open.  In AxiomMath's model 06Z0 is `derivedGlobalSectionsQuasicoherent_isEquivalence` |
| `AffineCohomologyComparison A` (`AffineDictionary.lean`) | an equivalence of categories `D(QCoh(Spec A)) ≌ D_QCoh((Spec A).Modules)` (Stacks 06Z0) | `affineDerivedCohomologyEquivalence` | none.  It follows from `AffineDerivedGammaInput A` (`affineCohomologyComparisonOfInput`) |

### 2.3 Affine recollement and open immersions

| name (file) | assumes | consumers | GL26 / LP26 |
|---|---|---|---|
| `AffineRecollementInput A f` (`AffineRecollement.lean`) | for `j : Spec A_f → Spec A`: the right adjoint `j^×` of `Rj_*`, the right adjoint `RΓ_Z` of the supported inclusion and its right adjoint `i^*`, with invertible counit, kernel description, `i^* j^× ≅ 0` and the two gluing triangles | only its own namespace: `jUpperFullyFaithful`, `jStarRestrictionIsoZero`, `toRecollement` and three `rfl` lemmas | GL26 Lemma A.4 (`lem:spacey_recollement`) for a principal affine open, in the module model; proved over algebraic spaces with no input |
| `OpenImmersion.DerivedOpenImmersionInterface j` (`OpenImmersion.lean`) | for an open immersion `j` of schemes: an unbounded right derived functor `Rj_*` (triangulated, with its universal property), `j_! ⊣ Lj^*`, `Lj^* ⊣ Rj_*` and `Lj^* Rj_* ≅ 𝟭` | the structure `ConcreteOpenClosedRecollement` and `ConcreteOpenClosedRecollement.toOpenClosedRecollement` | GL26 Lemma A.4 in the repository's model; proved over algebraic spaces |

### 2.4 Perfect complexes in the repository's scheme model

`IsPerfect` here is the repository's notion on `SchemeD X`; over algebraic spaces the tree uses
AxiomMath's `IsPerfect`, for which these facts are AxiomMath theorems.

| name (file) | assumes | consumers | GL26 / LP26 |
|---|---|---|---|
| `VectorBundleCalculus` (`Perfect.lean`) | finite locally free modules are stable under open restriction, finite biproducts, extensions and retracts (Stacks 01C6) | `IsBoundedVectorBundleComplex.restrict`, `IsPerfectComplex.of_boundedVectorBundleComplex`, `IsPerfect.of_boundedVectorBundleComplex`, `IsPerfect.single`, `affineThickGenerated_le_perfect` | none |
| `PerfectThicknessInterface X` (`Perfect.lean`) | perfect objects of `SchemeD X` satisfy 2-of-3 in distinguished triangles (08CR) and are closed under retracts (08CS) | `PerfectThicknessInterface.triangulated`, `PerfectThicknessInterface.stableUnderRetracts`, `affineThickGenerated_le_perfect` | none |
| `PerfectToDQCohInterface X` (`Perfect.lean`) | a strictly full `DQCoh ⊆ SchemeD X` containing every perfect complex (01LA, 0BCJ) | `perfect_le_dqcoh` | none |
| `AffinePerfectCharacterization A` (`Perfect.lean`) | the perfect objects of `SchemeD (Spec A)` are the thick envelope of the shifts of `𝒪` (07LT, 06Z0) | `perfect_isTriangulated_of_affine`, `perfect_stableUnderRetracts_of_affine`, `isCompactAb_of_isPerfect_affine` | none |
| `Stacks07LTCompactModelInput A` (`PerfectRingStacks.lean`) | every compact object of `D(A-Mod)` has a bounded complex of finitely generated projective modules as a model (Stacks 07LT, model form) | `compactToPerfectInput_of_stacks07LT`, `affineCompactHomZeroAtTop_of_stacks07LT` | none.  It follows from retract closure of the bounded finite-projective class (Stacks 066S), an explicit hypothesis of `Stacks07LT.M4.stacks07LTCompactModelInput_of_stableUnderRetracts_unconditional`.  The thick-envelope form, compact ⇒ `Perf A`, is proved (§4) |

### 2.5 The Fourier–Mukai cube on `D(𝒪)`

`FMCube.lean` renders GL26 Setup 2.20 (`setup:fm_cube_pullback`) for a `TensorPullPushData P`.

| name (file) | assumes | consumers | GL26 / LP26 |
|---|---|---|---|
| `FMCube.FlatBaseChangeLeft`, `FMCube.FlatBaseChangeRight` (`FMCube.lean`) | the base change map `θ` of GL26 Lemma-Definition 7.13 is invertible on all of `P.obj` for the face `sq₁`, resp. `sq₂` (Stacks 08IR) | `isIso_beta`, `betaIso`, **[A]** `nonempty_betaIso` (Left); `isIso_alpha`, `alphaIso`, **[A]** `nonempty_alphaIso` (Right); **[A]** `mateEquiv_alphaIso_hom_eq_betaIso_hom` (both) | abstract forms of GL26 Lemmas 6.11 and 10.1.  Over algebraic spaces flat base change holds on `D_qc`, not on all of `D(𝒪)`, so these `Prop`s are not instantiated: `Spaces/BaseChange/Cube.lean` uses their `D_qc` forms, which are proved (`SpacesVerified.isIso_alpha_app_of_isFlat_unconditional`, `SpacesVerified.isIso_beta_app_of_qcqs`) |
| `FMCube.ProjectionFormula` (`FMCube.lean`) | the projection map `R t'_* E ⊗ K ⟶ R t'_*(E ⊗ L t'^* K)` is invertible for every `K` (Stacks 08IN) | `isIso_beta`, `betaIso`, **[A]** `nonempty_betaIso`, **[A]** `mateEquiv_alphaIso_hom_eq_betaIso_hom` | as above (GL26 Lemma 10.1) |

## 3. Stacks tags as named `Prop`s, proved in `Spaces`

| name (file) | assumes | consumers | proved by |
|---|---|---|---|
| `StacksInterface.Tag09SN D` (`FourierMukai/Prelim/Stacks09SN.lean`) | Stacks 09SN: in a category with coproducts and a set of compact objects detecting zero, every object is a homotopy colimit of cells built from sums of their shifts | **[A]** `isLocalizingGenerator_of_tag09SN`, **[A]** `isLocalizingGenerator_of_isPaperGenerator_of_tag09SN`, **[A]** `isPaperGenerator_iff_localizingClosure_eq_top` (tagged GL26 Lemma 2.4, `"Stacks 09SN as a hypothesis"`), **[A]** `singlyCompactlyGenerated_iff`, **[A]** `isEquivalence_iff_compactRestriction_isEquivalence_of_tag09SN` (tagged GL26 Lemma 2.5, zero-detection form), **[A]** `singlyCompactlyGenerated_smallRingObject` | **[P]** `Spaces.Stacks.tag09SN`, from AxiomMath's `exists_isHomotopyColimit_of_compactlyGenerated`.  GL26 Lemma 2.4 as printed is `Spaces.Stacks.isPaperGenerator_iff_localizingClosure_eq_top_of_isCompactAb`, with no hypothesis |
| `OpenClosedCompletionW3.Tag09SRPaper C` (`OpenClosedCompletion.lean`) | Stacks 09SR for a triangulated `C`: with small coproducts, a compact zero-detecting object classically generates the compact objects | `Neeman32Inputs.smallPerf_of_isCompactAb`, **[A]** `smallAffine_neeman_3_2_i`, `smallCompactHomZeroAtTop_of_tag09SR`, `NeemanM1.isCompactAb_iff_smallPerf_of_tag09SR`, `AffineNeemanEndpointM3.small_compact_iff_smallPerf`, **[A]** `small_affine_regularGenerator_package`, `exists_changeGenerator_of_tag09SR`, **[A]** `tStructureEquivalent_of_inPreferredClass`, `exists_paperData_at_generated`, **[A]** `OpenClosedFrame.exists_paperData`; a field of `SupportedCategoryInput` | **[P]** `Spaces.Stacks.tag09SRPaper`, from AxiomMath's `isWeakTriangulatedGenerator_iff_triangEnvelope_eq_isCompactObject_and_isCompactlyGenerated` through `Spaces/Stacks/Bridges.lean` |

## 4. Named hypotheses that are proved

Each is inhabited for every ring (or every abelian category) with no hypothesis, so a
declaration taking it is a reduction, not a conditional result.

| name (file) | assumes | proved by |
|---|---|---|
| `AffineSpaltensteinInput A` (`AffineCoproducts.lean`) | K-projective replacement data for unbounded complexes of `A`-modules (Spaltenstein); the parameter `H` of the small-Hom model `SmallAffineD A H` | `Spaltenstein.affineSpaltensteinInput` |
| `Spaltenstein.TheoremCInput C`, `Spaltenstein.SequentialColimitQuasiIsoInput C` (`SpaltensteinReplacement.lean`, `SpaltensteinColimit.lean`) | Spaltenstein's Theorem C: canonical truncation filtrations, their colimit comparison, and exactness of sequential colimits on quasi-isomorphisms | `Spaltenstein.theoremCInput`, `Spaltenstein.sequentialColimitQuasiIsoInput` (any abelian `C`) |
| `Stacks07LT.FiniteFreeImprovementInput A` (`CompactToPerfect.lean`) | the finite-below degree of a bounded free factorization of a compact object can be raised by one (Stacks 07LT) | `Stacks07LT.M4.finiteFreeImprovementInputM4` |
| `Stacks07LT.BoundedFreeInductionInput A` (`CompactToPerfect.lean`) | a bounded free factorization of each compact object, with the improvement step | `Stacks07LT.M2.boundedFreeInductionInput_of_boundedAbove` applied to `Stacks07LT.M4.exists_isLE_unconditional` and `finiteFreeImprovementInputM4` |
| `Stacks07LT.Stacks07LTBoundedFactorizationInput A` (`CompactToPerfect.lean`) | every compact object is a retract of one with a bounded finite-projective model | `Stacks07LT.M4.stacks07LTBoundedFactorizationInput_unconditional` |
| `Stacks07LT.M2.BoundedAboveFreeResolutionInput A` (`CompactToPerfectBoundedFree.lean`) | free resolutions of bounded-above complexes keeping the bound (Stacks 05T7(1)) | `Stacks07LT.M2.boundedAboveFreeResolutionInput` |
| `CompactToPerfectInput A` (`PerfectRingStacks.lean`) | compact objects of `D(A-Mod)` lie in `Perf A`, the thick envelope of `A[0]` | **[A]** `Stacks07LT.M4.compactToPerfectInput_unconditional` |
| `PerfectToCompactInput A` (`PerfectRingStacks.lean`) | objects of `Perf A` are compact | `perfectToCompactInput_of_ringObject A (RegularCompact.ringObject_isCompactAb A)` |
| `FiniteKoszulM1.KoszulPowerCoprodInput A fs` (`IdealNeemanM1.lean`) | Neeman, Construction 7.3: the Koszul object with exponents `ns` lies in the coproduct closure of the one with exponents one | **[A]** `FiniteKoszulM1.koszulPowerCoprodInput` |
| `StacksInterface.IdealSupportedCoproductInput A I` (`IdealNeemanM1.lean`) | `D_{V(I)}(A-Mod)` is closed under coproducts | **[A]** `KoszulInputs.idealSupportedCoproductInput`, for `I` finitely generated |
| `StacksInterface.IdealSupportedCompactnessInput A I` (`IdealNeemanM1.lean`) | the inclusion `D_{V(I)}(A-Mod) → D(A-Mod)` preserves coproducts | **[A]** `KoszulInputs.idealSupportedCompactnessInput`, for `I` finitely generated |
| `StacksInterface.KoszulDetectionInput A fs` (`IdealNeemanM1.lean`) | the Koszul object of `fs` detects zero in `D_{V(fs)}(A-Mod)` through its shifts | **[A]** `StacksInterface.koszulDetectionInput` |
| `AffineExtensionSurjectivityInput` (`QCohSerreExtension.lean`) | on `Spec R`, global sections are surjective on a short exact sequence with quasi-coherent outer terms (Stacks 01IE) | `AffineExtension.affineExtensionSurjectivityInput` |
| `QuasicoherentExtensionInput X` (`QCohSerre.lean`) | quasi-coherent modules on `X` are closed under extensions (Stacks 01LA(6)) | `quasicoherentExtensionInput` applied to `affineExtensionSurjectivityInput` |

## 5. Not hypotheses

Matched by the name search but not taken in place of a proof:
* setup and interface data that a theorem instantiates: `PullPushData`, `TensorPullPushData`
  (instantiated over algebraic spaces in `Spaces/BaseChange/PullPush.lean` and
  `Spaces/BaseChange/Cube.lean`), `FMCube`, `OpenClosedFrame`, `PaperSchemeOpenClosedDerived`,
  `PaperSetupMainMinimal`, `SmallAffineDerivedCoproducts`, and the induction principles
  `OpenCoverInductionData`, `SupportedOpenCoverInductionData`,
  `CompactSupportedOpenCoverInductionData`;
* data that is constructed: `KProjectiveReplacementData`, `CanonicalTruncationData`,
  `DerivedFreeCoproductData`;
* properties: `CompactHomZeroAtTop`, `AffineCompactHomZeroAtTop`,
  `ClosedSupportNeemanM4.PrincipalSupportedH0Cover` (proved for principal supports,
  `PrincipalH0CoverM1.principalSupportedH0Cover`), `NeemanSupportedWeakApproximability`,
  `InPreferredClass`.
