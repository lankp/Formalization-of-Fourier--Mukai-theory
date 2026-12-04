/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Affine.WeakApprox
import Spaces.AppendixA.CompactTStructure
import Spaces.AppendixA.GluingStandard
import Spaces.AppendixA.NonVacuity
import Spaces.AppendixA.PreferredQcqs
import Spaces.AxiomMathInputs
import Spaces.NonVacuity
import Spaces.Statements
import Spaces.Supported.CompactGeneration
import Spaces.Supported.Preferred
import Spaces.BaseChange.Cube
import Spaces.BaseChange.Lemma102
import Spaces.BaseChange.ThetaSquare
import Spaces.BoxGeneration.NonVacuity
import Spaces.Conservative.NonVacuity
import Spaces.Dbcoh.Converse
import Spaces.Dbcoh.Corollary14
import Spaces.Dbcoh.Theorem15
import Spaces.Locus.NonVacuity
import Spaces.Locus.Lemma127
import Spaces.Equivalences.NonVacuity
import Spaces.Openness.NonVacuity
import Spaces.Dbcoh.NonVacuity
import Spaces.Duality.NonVacuity
import Spaces.InternalHom.NonVacuity
import Spaces.InternalHom.TensorHomNatural
import Spaces.PerfectLocality.NonVacuity
import Spaces.QuasiPerfect.NonVacuity
import Spaces.RelPerfect.NonVacuity
import Spaces.Kernels.NonVacuity
import Spaces.Perfectness.NonVacuity
import Spaces.Properness.NonVacuity
import Spaces.Properness.Converse
import Spaces.Properness.Theorem13
import Spaces.Mates.BaseChangeMorphisms
import Spaces.Mates.Delta
import Spaces.Mates.DeltaQc
import Spaces.Mates.EssentiallyDense
import Spaces.Mates.CommShiftTwoRestriction
import Spaces.Mates.DeltaMonoidal
import Spaces.Mates.MonoidalClosed
import Spaces.Mates.MonoidalPseudofunctor
import Spaces.Mates.MonoidalPull
import Spaces.Mates.NonVacuity
import Spaces.Mates.TorCharts
import Spaces.Mates.ThetaPasting
import Spaces.Mates.TorConverse
import Spaces.Mates.RestrictTheta
import Spaces.Mates.ThetaBaseChange
import Spaces.LP26.Coherence
import Spaces.LP26.Corollary12
import Spaces.LP26.Lemma59
import Spaces.LP26.NonVacuity
import Spaces.LP26.OpenPushforwardQc
import Spaces.LP26.PerfVanishing
import Spaces.LP26.Proposition58
import Spaces.LP26.Recollement
import Spaces.LP26.StandardTStructure
import Spaces.LP26.StandardWA
import Spaces.Points.ClosedPoints
import Spaces.Points.DerivedNakayama
import Spaces.Elliptic.Central
import Spaces.Elliptic.Coherence
import Spaces.Elliptic.ConeKernel
import Spaces.Elliptic.CounitComparison
import Spaces.Elliptic.EllipticFibre
import Spaces.Elliptic.DescentPremises
import Spaces.Elliptic.EndPullback
import Spaces.Elliptic.EndUnit
import Spaces.Elliptic.EvaluationOfAdjunction
import Spaces.Elliptic.ExtUnit
import Spaces.Elliptic.ExtUnitLinear
import Spaces.Elliptic.FibreField
import Spaces.Elliptic.FibreGlobalFunctions
import Spaces.Elliptic.FibreGorenstein
import Spaces.Elliptic.FibreScheme
import Spaces.Elliptic.FibreTwist
import Spaces.Elliptic.KernelTriangle
import Spaces.Elliptic.IdealSheaf
import Spaces.Elliptic.FieldPoint
import Spaces.Elliptic.IdealSheafResults
import Spaces.Elliptic.Lemma111
import Spaces.Elliptic.NonVacuity
import Spaces.Elliptic.Proposition114
import Spaces.Elliptic.RepresentativeExtension
import Spaces.Elliptic.SphericalFibre
import Spaces.Elliptic.Statement
import Spaces.Elliptic.StructureTransform
import Spaces.Elliptic.Theorem17
import Spaces.Elliptic.TwistRestriction
import Spaces.Points.NonVacuity
import Spaces.QuasiPerfectRest.NonVacuity
import Spaces.Reflexive.NonVacuity
import Spaces.BaseChangeAdjoints.NonVacuity
import Spaces.BaseChangeAdjoints.Proposition93
import Spaces.BaseChangeAdjoints.Proposition93AsStated
import Spaces.BaseChangeAdjoints.InternalHomBaseChange
import Spaces.BaseChangeAdjoints.MonoidalMate
import Spaces.BaseChangeAdjoints.MonoidalBaseChange
import Spaces.BaseChangeAdjoints.Lemma92
import Spaces.BaseChangeAdjoints.PullbackGenerator
import Spaces.Coherence.NonVacuity
import Spaces.BaseChangeAdjoints.Transform
import Spaces.DescentAscent.Proposition1012
import Spaces.DescentAscent.SetupCube
import Spaces.DescentAscent.Theorem1013
import Spaces.DescentAscent.Proposition1011Two
import Spaces.QuasiPerfectRest.Proposition512
import Spaces.QuasiPerfectRest.Proposition516
import Spaces.QuasiPerfectRest.Prop512NonVacuity
import Spaces.Stacks.UniverseNonVacuity
import Spaces.Kernels.Induced
import Spaces.Kernels.InducedQc

/-!
# Axiom audit of the algebraic-space layer

`#print axioms` for the definitions and non-vacuity theorems of `Spaces/`.  It lives in the
`Spaces` library, not in `FourierMukai/Audit.lean`, because importing `Spaces` there would
make the default build compile AxiomMath.  Every line must print a subset of `propext`,
`Classical.choice`, `Quot.sound`.  The tagged inputs of `Spaces/AxiomMathInputs.lean` are
`Prop` definitions, not axioms; a theorem that uses one takes it as a hypothesis.
-/

open RelativeFM.Spaces

-- Categories (GL26 §2.2)
#print axioms RelativeFM.Spaces.Dqc
#print axioms RelativeFM.Spaces.Dbqc
#print axioms RelativeFM.Spaces.DminusCoh
#print axioms RelativeFM.Spaces.DbCoh
#print axioms RelativeFM.Spaces.Perf
#print axioms RelativeFM.Spaces.supp
#print axioms RelativeFM.Spaces.DqcSupported
#print axioms RelativeFM.Spaces.cohomologySupportedOn_iff_supp_subset
-- Functors
#print axioms RelativeFM.Spaces.pull
#print axioms RelativeFM.Spaces.push
#print axioms RelativeFM.Spaces.pullPushAdj
#print axioms RelativeFM.Spaces.tensor
-- Definitions 4.1 and 5.1
#print axioms RelativeFM.Spaces.IsRelativelyPerfect
#print axioms RelativeFM.Spaces.IsQuasiPerfect
-- Integral transforms (GL26 §2.3)
#print axioms RelativeFM.Spaces.transform
#print axioms RelativeFM.Spaces.transformOver
#print axioms RelativeFM.Spaces.isZero_transform_of_isZero
#print axioms RelativeFM.Spaces.isZero_transformOver_of_isZero
-- Tagged inputs and their consumers
#print axioms RelativeFM.Spaces.Tag06UQInput
#print axioms RelativeFM.Spaces.Tag08F4Input
#print axioms RelativeFM.Spaces.Tag08F5Input
#print axioms RelativeFM.Spaces.Tag08FAInput
#print axioms RelativeFM.Spaces.Dqc_isTriangulated
#print axioms RelativeFM.Spaces.pullQc
#print axioms RelativeFM.Spaces.tensorQc
#print axioms RelativeFM.Spaces.pushQc
-- Non-vacuity
#print axioms RelativeFM.Spaces.baseSpace
#print axioms RelativeFM.Spaces.Dqc_of_isZero
#print axioms RelativeFM.Spaces.Dbqc_of_isZero
#print axioms RelativeFM.Spaces.DminusQc_of_isZero
#print axioms RelativeFM.Spaces.DminusCoh_of_isZero
#print axioms RelativeFM.Spaces.Perf_of_isZero
#print axioms RelativeFM.Spaces.IsPseudoCoherent_of_isZero
#print axioms RelativeFM.Spaces.DbCoh_of_isZero
#print axioms RelativeFM.Spaces.DqcSupported_univ_of_isZero
#print axioms RelativeFM.Spaces.isRelativelyPerfect_of_isZero
#print axioms RelativeFM.Spaces.isQuasiPerfect_of_isZero
#print axioms RelativeFM.Spaces.isCoherentOnSite_of_isZero
-- GL26 headline statements over spaces: notions
#print axioms RelativeFM.Spaces.Statements.FullyFaithfulOn
#print axioms RelativeFM.Spaces.Statements.IsEquivalenceOn
#print axioms RelativeFM.Spaces.Statements.FFOrEquivOn
#print axioms RelativeFM.Spaces.Statements.IsNoetherianSpace
#print axioms RelativeFM.Spaces.Statements.IsProperHom
#print axioms RelativeFM.Spaces.Statements.IsFlatHom
#print axioms RelativeFM.Spaces.Statements.IsFiniteTypeHom
#print axioms RelativeFM.Spaces.Statements.IsQuasiAffineHom
#print axioms RelativeFM.Spaces.Statements.Pts
#print axioms RelativeFM.Spaces.Statements.ptsTopology
#print axioms RelativeFM.Spaces.Statements.ptsMap
#print axioms RelativeFM.Spaces.Statements.Representative
#print axioms RelativeFM.Spaces.Statements.Representative.hom
#print axioms RelativeFM.Spaces.Statements.IsClosedPt
#print axioms RelativeFM.Spaces.Statements.cubeMap
#print axioms RelativeFM.Spaces.Statements.baseChangeKernel
#print axioms RelativeFM.Spaces.Statements.fibreTransform
#print axioms RelativeFM.Spaces.Statements.fmLocus
#print axioms RelativeFM.Spaces.Statements.FMLocus
#print axioms RelativeFM.Spaces.Statements.fmLocusOfIsProper
#print axioms RelativeFM.Spaces.Statements.FMLocusOfIsProper
-- the statements (Props; targets, not proved)
#print axioms RelativeFM.Spaces.Statements.FMLociIsOpenAndBaseChangeStatement
#print axioms RelativeFM.Spaces.Statements.FMLocusIsOpenAndBaseChangeStatement
#print axioms RelativeFM.Spaces.Statements.FMLociBaseChangeStatement
#print axioms RelativeFM.Spaces.Statements.IsRelativelyPerfectTFAEStatement
#print axioms RelativeFM.Spaces.Statements.DescentAscentClosedFibresTFAEStatement
#print axioms RelativeFM.Spaces.Statements.DescentAscentTFAEStatement
#print axioms RelativeFM.Spaces.Statements.IsRelPerfOverBaseChangeKernelStatement
#print axioms RelativeFM.Spaces.Statements.FibreRepresentativeIndependenceStatement
#print axioms RelativeFM.Spaces.Statements.FMLociIsOpenStatement
-- tagged inputs used only for non-vacuity
#print axioms RelativeFM.Spaces.Statements.Tag06LTInput
#print axioms RelativeFM.Spaces.Statements.IsQuasiCompactOfIsIsoInput
#print axioms RelativeFM.Spaces.Statements.UniversallyClosedOfIsIsoInput
#print axioms RelativeFM.Spaces.Statements.IsFlatIdInput
#print axioms RelativeFM.Spaces.Statements.AffineQuasiSeparatedInput
-- non-vacuity
#print axioms RelativeFM.Spaces.Statements.IsEquivalenceOn.fullyFaithfulOn
#print axioms RelativeFM.Spaces.Statements.isEquivalenceOn_id
#print axioms RelativeFM.Spaces.Statements.fullyFaithfulOn_id
#print axioms RelativeFM.Spaces.Statements.fFOrEquivOn_id
#print axioms RelativeFM.Spaces.Statements.Representative.exists_represents
#print axioms RelativeFM.Spaces.Statements.isQuasiAffineHom_id
#print axioms RelativeFM.Spaces.Statements.zero_kernel_hypotheses
#print axioms RelativeFM.Spaces.Statements.FMLocus_subset_fmLocus
#print axioms RelativeFM.Spaces.Statements.isProperHom_id
#print axioms RelativeFM.Spaces.Statements.isFlatHom_id
#print axioms RelativeFM.Spaces.Statements.isNoetherianSpace_baseSpace
#print axioms RelativeFM.Spaces.Statements.setup_hypotheses_satisfiable
-- LP26 Corollary 1.2, affine base case (Spaces/Affine/)
#print axioms RelativeFM.Spaces.Affine.associated
#print axioms RelativeFM.Spaces.Affine.zeroLocusPoints
#print axioms RelativeFM.Spaces.Affine.Tag06Z0ExactInput
#print axioms RelativeFM.Spaces.Affine.Tag06Z0QcohInput
#print axioms RelativeFM.Spaces.Affine.Tag06Z0Input
#print axioms RelativeFM.Spaces.Affine.Tag07TYInput
#print axioms RelativeFM.Spaces.Affine.Tag021RInput
#print axioms RelativeFM.Spaces.Affine.mem_supportOfSheaf_associated_iff
#print axioms RelativeFM.Spaces.Affine.cohomologySupportedOn_iff
#print axioms RelativeFM.Spaces.Affine.dqcSupported_eq_map
#print axioms RelativeFM.Spaces.Affine.isTriangulated_dqcSupported
#print axioms RelativeFM.Spaces.Affine.supportedComparison
#print axioms RelativeFM.Spaces.Affine.isEquivalence_supportedComparison
#print axioms RelativeFM.Spaces.Affine.satisfiesPaperWA_dqcSupported
#print axioms RelativeFM.Spaces.Affine.exists_satisfiesPaperWA_dqcSupported
#print axioms RelativeFM.Spaces.Affine.exists_satisfiesPaperWA_dqcSupported_int
-- GL26 Lemma A.9 (`lem:preferred_eq_class`), compact generation of `D_{qc,Z}(X)`
-- (`Spaces/Supported/`); tagged inputs in `Spaces/Supported/Inputs.lean`
#print axioms RelativeFM.Spaces.Supported.Tag08F3Input
#print axioms RelativeFM.Spaces.Supported.SupportTriangulatedInput
#print axioms RelativeFM.Spaces.Supported.SupportedDirectSumsInput
#print axioms RelativeFM.Spaces.Supported.Tag0AECInput
#print axioms RelativeFM.Spaces.Supported.Tag0AEDInput
#print axioms RelativeFM.Spaces.Supported.Tag0GFDInput
#print axioms RelativeFM.Spaces.Supported.AffineQuasiSeparatedInput
#print axioms RelativeFM.Spaces.Supported.ContainsTerminalInput
#print axioms RelativeFM.Spaces.Supported.isClosedUnderIsomorphisms_cohomologySupportedOn'
#print axioms RelativeFM.Spaces.Supported.dqcSupported_iff_exists
#print axioms RelativeFM.Spaces.Supported.perf_iff
#print axioms RelativeFM.Spaces.Supported.isTriangulated_qcohDerived
#print axioms RelativeFM.Spaces.Supported.isTriangulated_support
#print axioms RelativeFM.Spaces.Supported.hasCoproducts
#print axioms RelativeFM.Spaces.Supported.isPaperGenerator_of_detects
#print axioms RelativeFM.Spaces.Supported.exists_perfect_compact_generator
#print axioms RelativeFM.Spaces.Supported.isCompactObject_iff_isPerfect
#print axioms RelativeFM.Spaces.Supported.isCompactObject_iff_perf
#print axioms RelativeFM.Spaces.Supported.triangEnvelope_singleton_eq_isCompactObject
#print axioms RelativeFM.Spaces.Supported.dqcZ_compactlyGenerated
#print axioms RelativeFM.Spaces.Supported.nonVacuity_affine_univ
#print axioms RelativeFM.Spaces.Supported.nonVacuity_base
#print axioms RelativeFM.Spaces.Supported.isAffine_terminal
#print axioms RelativeFM.Spaces.Supported.dqcZ_compactlyGenerated_nonVacuity
-- GL26 Lemma A.9, preferred-class clause (`Spaces/Supported/NeemanAbstract.lean`,
-- `StandardTStructure.lean`, `Preferred.lean`)
#print axioms RelativeFM.Spaces.Supported.Tag0GFIInput
#print axioms RelativeFM.Spaces.Supported.PerfectBoundedAboveInput
#print axioms RelativeFM.Spaces.Supported.genCoaisle
#print axioms RelativeFM.Spaces.Supported.DetectsBelowUniformly
#print axioms RelativeFM.Spaces.Supported.eq_zero_of_shift
#print axioms RelativeFM.Spaces.Supported.isGE_of_retract
#print axioms RelativeFM.Spaces.Supported.tStructureEquivalent_of_detectsBelowUniformly
#print axioms RelativeFM.Spaces.Supported.bndFrom
#print axioms RelativeFM.Spaces.Supported.triangEnvelope_le_bndFrom
#print axioms RelativeFM.Spaces.Supported.detectsBelowUniformly_of_mem_triangEnvelope
#print axioms RelativeFM.Spaces.Supported.detectsBelowUniformly_of_detectsBelow
#print axioms RelativeFM.Spaces.Supported.compactTStructure_hypotheses
#print axioms RelativeFM.Spaces.Supported.isIso_homologyMap_mor₁
#print axioms RelativeFM.Spaces.Supported.isIso_homologyMap_mor₂
#print axioms RelativeFM.Spaces.Supported.homologyProp_obj₁_of_triangle
#print axioms RelativeFM.Spaces.Supported.homologyProp_obj₃_of_triangle
#print axioms RelativeFM.Spaces.Supported.supportIn
#print axioms RelativeFM.Spaces.Supported.supportIn_of_isZero
#print axioms RelativeFM.Spaces.Supported.qcoh_of_isZero
#print axioms RelativeFM.Spaces.Supported.hasInducedTStructure_qcohDerived
#print axioms RelativeFM.Spaces.Supported.stdQc
#print axioms RelativeFM.Spaces.Supported.hasInducedTStructure_qcSupportedOn
#print axioms RelativeFM.Spaces.Supported.stdT
#print axioms RelativeFM.Spaces.Supported.stdT_isLE_iff
#print axioms RelativeFM.Spaces.Supported.stdT_isGE_iff
#print axioms RelativeFM.Spaces.Supported.SupportedDetectsBelowStatement
#print axioms RelativeFM.Spaces.Supported.detectsBelowUniformly_of_statement
#print axioms RelativeFM.Spaces.Supported.tStructureEquivalent_of_statement
#print axioms RelativeFM.Spaces.Supported.isEquivalence_ι_univ
#print axioms RelativeFM.Spaces.Supported.supportedDetectsBelowStatement_univ
#print axioms RelativeFM.Spaces.Supported.tStructureEquivalent_stdT_univ
#print axioms RelativeFM.Spaces.Supported.detectsBelowUniformly_stdT_univ
#print axioms RelativeFM.Spaces.Supported.nonVacuity_detectsBelowUniformly_affine
#print axioms RelativeFM.Spaces.Supported.nonVacuity_instances
-- The supported Stacks 0GFI and GL26 Lemma A.9's preferred-class clause for general supports
-- (`Spaces/Supported/DetectingInputs.lean`, `Detecting.lean`, `Preferred.lean`)
#print axioms RelativeFM.Spaces.Supported.koszulSp
#print axioms RelativeFM.Spaces.Supported.VanishesWhereUnitSp
#print axioms RelativeFM.Spaces.Supported.unitLocusSieveSp
#print axioms RelativeFM.Spaces.Supported.KoszulTorsionInput
#print axioms RelativeFM.Spaces.Supported.KoszulDetectionInput
#print axioms RelativeFM.Spaces.Supported.KoszulQcohInput
#print axioms RelativeFM.Spaces.Supported.KoszulCompactInput
#print axioms RelativeFM.Spaces.Supported.UnitLocusInput
#print axioms RelativeFM.Spaces.Supported.KoszulRestrictInput
#print axioms RelativeFM.Spaces.Supported.VanishesWhereUnitInput
#print axioms RelativeFM.Spaces.Supported.EdsOpenQcInput
#print axioms RelativeFM.Spaces.Supported.EdsOpenQsInput
#print axioms RelativeFM.Spaces.Supported.OpenCounitInput
#print axioms RelativeFM.Spaces.Supported.PushforwardQcohInput
#print axioms RelativeFM.Spaces.Supported.PerfectQcohInput
#print axioms RelativeFM.Spaces.Supported.RangeOpenInput
#print axioms RelativeFM.Spaces.Supported.PreimageQcInput
#print axioms RelativeFM.Spaces.Supported.ShriekSupportInput
#print axioms RelativeFM.Spaces.Supported.ShriekPerfectInput
#print axioms RelativeFM.Spaces.Supported.ShriekRestrictOpenInput
#print axioms RelativeFM.Spaces.Supported.Tag09IVInput
#print axioms RelativeFM.Spaces.Supported.SupportPullbackInput
#print axioms RelativeFM.Spaces.Supported.modules_eq_ringedToposModules
#print axioms RelativeFM.Spaces.Supported.exists_distTriang_koszulSp_cons
#print axioms RelativeFM.Spaces.Supported.suppDetectsBelow_of_isAffineSpace
#print axioms RelativeFM.Spaces.Supported.koszulSp_peel
#print axioms RelativeFM.Spaces.Supported.suppDetectsBelow_of_eds
#print axioms RelativeFM.Spaces.Supported.suppDetectsBelow
#print axioms RelativeFM.Spaces.Supported.supportedDetectsBelowStatement_of_suppDetectsBelow
#print axioms RelativeFM.Spaces.Supported.supportedDetectsBelowStatement
#print axioms RelativeFM.Spaces.Supported.tStructureEquivalent_stdT
#print axioms RelativeFM.Spaces.Supported.detectsBelowUniformly_stdT
#print axioms RelativeFM.Spaces.Supported.nonVacuity_detectsBelowUniformly
#print axioms RelativeFM.Spaces.Supported.nonVacuity_detectsBelowUniformly_affine_general
-- Base change over algebraic spaces (`Spaces/BaseChange/`)
#print axioms RelativeFM.Spaces.BaseChange.PullPseudofunctor.toPullPushData
#print axioms RelativeFM.Spaces.BaseChange.canonical_iso_comp_id
#print axioms RelativeFM.Spaces.BaseChange.pullPushData
#print axioms RelativeFM.Spaces.BaseChange.CompIsoAgreeInput
#print axioms RelativeFM.Spaces.BaseChange.FlatBaseChangeInput
#print axioms RelativeFM.Spaces.BaseChange.Tag08INInput
#print axioms RelativeFM.Spaces.BaseChange.tensorPullPushData
#print axioms RelativeFM.Spaces.BaseChange.theta_app_eq_baseChangeMap
#print axioms RelativeFM.Spaces.BaseChange.flatBaseChangeRightQc_of_isFlat
#print axioms RelativeFM.Spaces.BaseChange.projMap_app_eq
#print axioms RelativeFM.Spaces.BaseChange.projectionFormulaQc_of
#print axioms RelativeFM.Spaces.BaseChange.isIso_alpha_app_of_flatBaseChangeRightQc
#print axioms RelativeFM.Spaces.BaseChange.isIso_alpha_app_of_isFlat
#print axioms RelativeFM.Spaces.BaseChange.isIso_beta_app_of_projectionFormulaQc
#print axioms RelativeFM.Spaces.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc
#print axioms RelativeFM.Spaces.BaseChange.mateEquiv_alpha_eq_beta_tensorPullPushData
#print axioms RelativeFM.Spaces.BaseChange.isIso_alpha_app_id
#print axioms RelativeFM.Spaces.BaseChange.isIso_beta_app_id
-- LP26 §5 over algebraic spaces (`Spaces/LP26/`)
#print axioms RelativeFM.Spaces.LP26.qcohDerived_shift
#print axioms RelativeFM.Spaces.LP26.exists_window_hom_eq_zero
#print axioms RelativeFM.Spaces.LP26.exists_hom_obj_shift_eq_zero_of_isCompactObject
#print axioms RelativeFM.Spaces.LP26.eq_zero_of_ambient
#print axioms RelativeFM.Spaces.LP26.exists_hom_shift_eq_zero_of_isCompactObject
#print axioms RelativeWeakApprox.Recollement.isCompactObject_jShriek_obj
#print axioms RelativeFM.Spaces.LP26.isCompactObject_dqcZ_congr
#print axioms RelativeFM.Spaces.LP26.isCompactObject_obj_of_isCompactObject_dqcZ_of_openImmersion
#print axioms RelativeFM.Spaces.LP26.isCompactObject_obj_of_isCompactObject_dqcZ
#print axioms RelativeFM.Spaces.LP26.preservesColimitsOfShape_jStar_and_isCompactObject_jShriek_obj
#print axioms RelativeFM.Spaces.LP26.exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ
#print axioms RelativeFM.Spaces.LP26.exists_hom_shift_eq_zero_of_isCompactObject_dqcZ
#print axioms RelativeFM.Spaces.LP26.isQuasiCompact_of_isIso'
#print axioms RelativeFM.Spaces.LP26.isQuasiSeparated_of_mono'
#print axioms RelativeFM.Spaces.LP26.isQuasiSeparated_of_isOpenImmersion
#print axioms RelativeFM.Spaces.LP26.exists_nonneg_forall_isLE_push_obj
#print axioms RelativeFM.Spaces.LP26.push_dqcSupported
#print axioms RelativeFM.Spaces.LP26.push_of_isOpenImmersion
#print axioms RelativeFM.Spaces.LP26.push_of_isOpenImmersion_supported
#print axioms RelativeFM.Spaces.LP26.preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion
#print axioms RelativeFM.Spaces.LP26.exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity
#print axioms RelativeFM.Spaces.LP26.exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity
#print axioms RelativeFM.Spaces.LP26.isTriangulated_qcohDerived_and_cohomologySupportedOn
#print axioms RelativeFM.Spaces.LP26.isOpenImmersion_id
#print axioms RelativeFM.Spaces.LP26.push_of_isOpenImmersion_nonVacuity
#print axioms RelativeFM.Spaces.LP26.hasInducedTStructure_inverseImage
#print axioms RelativeFM.Spaces.LP26.forall_homology_truncLE_truncGE
#print axioms RelativeFM.Spaces.LP26.isQuasicoherentOnSite_of_isZero
#print axioms RelativeFM.Spaces.LP26.supportOfSheaf_subset_of_isZero
#print axioms RelativeFM.Spaces.LP26.supportOfSheaf_subset_of_iso
#print axioms RelativeFM.Spaces.LP26.hasInducedTStructure_qcohDerived
#print axioms RelativeFM.Spaces.LP26.standardTStructureQc
#print axioms RelativeFM.Spaces.LP26.hasInducedTStructure_qcSupportedOn
#print axioms RelativeFM.Spaces.LP26.standardTStructure
#print axioms RelativeFM.Spaces.LP26.standardTStructure_isLE_iff
#print axioms RelativeFM.Spaces.LP26.standardTStructure_isGE_iff
#print axioms RelativeFM.Spaces.LP26.standardTStructure_le_iff
#print axioms RelativeFM.Spaces.LP26.standardTStructure_ge_iff
-- LP26 Lemma 5.9 over algebraic spaces (`Spaces/LP26/Lemma59.lean`)
#print axioms RelativeFM.Spaces.LP26.minusC
#print axioms RelativeFM.Spaces.LP26.boundedC
#print axioms RelativeFM.Spaces.LP26.isZero_homology_obj₃_of_epi_of_mono
#print axioms RelativeFM.Spaces.LP26.isPseudoCoherentComplexFrom_of_le
#print axioms RelativeFM.Spaces.LP26.isPseudoCoherentFrom_of_le
#print axioms RelativeFM.Spaces.LP26.isQuasiCompact_ι_compl
#print axioms RelativeFM.Spaces.LP26.standardMinusC_of_isCompactObject
#print axioms RelativeFM.Spaces.LP26.standardMinusC_iff_isPseudoCoherent
#print axioms RelativeFM.Spaces.LP26.standardTStructure_plus_iff
#print axioms RelativeFM.Spaces.LP26.standardTStructure_minus_iff
#print axioms RelativeFM.Spaces.LP26.standardMinusC_iff_of_isNoetherian
#print axioms RelativeFM.Spaces.LP26.standardBoundedC_iff_of_isNoetherian
#print axioms RelativeFM.Spaces.LP26.exists_standardMinusC_iff_derivedCategoryBMinus_coh
#print axioms RelativeFM.Spaces.LP26.exists_standardBoundedC_iff_derivedCategoryBBounded_coh
#print axioms RelativeFM.Spaces.LP26.standardMinusC_iff_isPseudoCoherent_nonVacuity
#print axioms RelativeFM.Spaces.LP26.standardMinusC_iff_of_isNoetherian_nonVacuity
-- LP26 Theorem 1.1 and compactness for a coproduct universe `w` independent of the Hom
-- universe (`Spaces/Stacks/{Bridges,Corollaries,UniverseNonVacuity}.lean`)
#print axioms RelativeFM.Spaces.Stacks.isCompactObject_iff_sumUniverse_isCompactAb
#print axioms RelativeFM.Spaces.Stacks.isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq_univ
#print axioms RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ
#print axioms RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement
#print axioms
  RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero
#print axioms
  RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero_D
#print axioms RelativeFM.Spaces.Stacks.isCompactAb_zero_D
#print axioms RelativeFM.Spaces.Stacks.lemma_A_9_sumUniverse
#print axioms RelativeFM.Spaces.Stacks.lemma_A_9_sumUniverse_affine
-- GL26 Lemmas A.4 and A.6 over algebraic spaces (`Spaces/LP26/Recollement.lean`)
#print axioms RelativeFM.Spaces.LP26.RecollementOfAdjoints.exists_distinguished
#print axioms RelativeFM.Spaces.LP26.RecollementOfAdjoints.exists_natural_connecting
#print axioms RelativeFM.Spaces.LP26.RecollementOfAdjoints.Data.toRecollement
#print axioms RelativeFM.Spaces.LP26.pushFullyFaithful
#print axioms RelativeFM.Spaces.LP26.exists_inclZ_of_isZero_pullZ
#print axioms RelativeFM.Spaces.LP26.exists_recollement_dqcZ_of_isOpenImmersion
#print axioms RelativeFM.Spaces.LP26.exists_recollement_dqcZ_of_isOpenImmersion_nonVacuity
#print axioms RelativeFM.Spaces.LP26.isLE_isGE_rightAdjoint_of_equivalence
#print axioms RelativeFM.Spaces.LP26.isIso_edsAdj_unit_counit_and_preserves_isLE_isGE
#print axioms RelativeFM.Spaces.LP26.isIso_edsAdj_unit_counit_and_tExact
#print axioms RelativeFM.Spaces.LP26.isBounded_pullZ_iff_and_isBounded_pushZ_edsEtaleMap
#print axioms RelativeFM.Spaces.LP26.isIso_edsAdj_unit_counit_and_tExact_nonVacuity
-- LP26 Definition 5.3 and Proposition 5.8 (W.A.) over algebraic spaces
#print axioms RelativeFM.Spaces.LP26.SatisfiesWA
#print axioms RelativeFM.Spaces.LP26.SatisfiesStandardWA
#print axioms RelativeFM.Spaces.LP26.satisfiesWA_of_satisfiesStandardWA
#print axioms RelativeFM.Spaces.LP26.standardTStructure_le_iStar_of_le
#print axioms RelativeFM.Spaces.LP26.standardTStructure_le_iLower_of_le
#print axioms RelativeFM.Spaces.LP26.standardTStructure_le_jShriek_iff
#print axioms RelativeFM.Spaces.LP26.satisfiesWA_of_isElementaryDistinguishedSquare
#print axioms RelativeFM.Spaces.LP26.satisfiesPaperWA_of_forall_isZero
#print axioms RelativeFM.Spaces.LP26.satisfiesWA_of_isEmpty
#print axioms RelativeFM.Spaces.LP26.satisfiesWA_of_isElementaryDistinguishedSquare_nonVacuity
-- LP26 Corollary 1.2 over algebraic spaces (`Spaces/LP26/Corollary12.lean`)
#print axioms RelativeFM.Spaces.LP26.UniverseDescent.small_nonzero
#print axioms RelativeFM.Spaces.LP26.UniverseDescent.isCompactAb_of_max
#print axioms RelativeFM.Spaces.LP26.UniverseDescent.coprod_le
#print axioms RelativeFM.Spaces.LP26.UniverseDescent.satisfiesPaperWA_of_max
#print axioms RelativeFM.Spaces.LP26.satisfiesPaperWA_dqcZ_of_dqcSupported
#print axioms RelativeFM.Spaces.LP26.satisfiesPaperWA_dqcZ_of_paperM2
#print axioms RelativeFM.Spaces.LP26.exists_fg_eq_zeroLocusPoints
#print axioms RelativeFM.Spaces.LP26.satisfiesWA_space
#print axioms RelativeFM.Spaces.LP26.isOpenImmersion_of_isIso'
#print axioms RelativeFM.Spaces.LP26.satisfiesWA_of_iso
#print axioms RelativeFM.Spaces.LP26.satisfiesWA_of_qcqs
#print axioms RelativeFM.Spaces.LP26.satisfiesPaperWA_dqc_of_qcqs
#print axioms RelativeFM.Spaces.LP26.satisfiesWA_of_qcqs_nonVacuity
#print axioms RelativeFM.Spaces.LP26.exists_site_intObject_isAffine_nonempty

-- LP26 Proposition 5.8 and Corollary 1.2, standard W.A. (`Spaces/LP26/StandardWA.lean`)
#print axioms RelativeFM.Spaces.LP26.GluedPreferred.tStructureEquivalent_of_paperData
#print axioms RelativeFM.Spaces.LP26.GluedPreferred.exists_paperData_of_gluedBounds
#print axioms RelativeFM.Spaces.LP26.GluedPreferred.exists_paperData_of_gluedBounds_univ
#print axioms RelativeFM.Spaces.LP26.GluedPreferred.exists_paperData_eq_of_forall_isZero
#print axioms RelativeFM.Spaces.LP26.satisfiesStandardWA_of_isEmpty
#print axioms RelativeFM.Spaces.LP26.satisfiesStandardWA_of_isElementaryDistinguishedSquare
#print axioms
  RelativeFM.Spaces.LP26.satisfiesStandardWA_of_isElementaryDistinguishedSquare_nonVacuity
#print axioms RelativeFM.Spaces.LP26.exists_affineData_standard
#print axioms RelativeFM.Spaces.LP26.isLE_derivedAssociated_iff
#print axioms RelativeFM.Spaces.LP26.satisfiesStandardWA_space
#print axioms RelativeFM.Spaces.LP26.satisfiesStandardWA_of_iso
#print axioms RelativeFM.Spaces.LP26.satisfiesStandardWA_of_qcqs
#print axioms RelativeFM.Spaces.LP26.satisfiesStandardWA_of_qcqs_nonVacuity

-- LP26 Corollary 1.2, coherence for Noetherian `X` (`Spaces/LP26/Coherence.lean`)
#print axioms RelativeFM.Spaces.LP26.minusC_eq_of_tStructureEquivalent
#print axioms RelativeFM.Spaces.LP26.boundedC_eq_of_tStructureEquivalent
#print axioms RelativeFM.Spaces.LP26.tStructureEquivalent_of_inPreferredClass
#print axioms RelativeFM.Spaces.LP26.inPreferredClass_of_paperData_univ
#print axioms RelativeFM.Spaces.LP26.isCoherent_of_restricts
#print axioms RelativeFM.Spaces.LP26.coherent_homology_truncLE_truncGE
#print axioms RelativeFM.Spaces.LP26.standardMinusC_trunc
#print axioms RelativeFM.Spaces.LP26.inPreferredClass_standardTStructure
#print axioms RelativeFM.Spaces.LP26.minusC_boundedC_eq_standard
#print axioms RelativeFM.Spaces.LP26.minusC_iff_isPseudoCoherent_of_inPreferredClass
#print axioms RelativeFM.Spaces.LP26.minusC_boundedC_iff_coherent_of_inPreferredClass
#print axioms RelativeFM.Spaces.LP26.isCoherent_dqcZ_of_isNoetherianSpace
#print axioms RelativeFM.Spaces.LP26.isCoherent_dqcZ_of_isNoetherianSpace_nonVacuity

-- GL26 Lemmas 2.14, 2.15, 2.18, 3.2 (`Spaces/Conservative/`)
#print axioms RelativeFM.Spaces.Conservative.homologyPullIsoOfIsFlat
#print axioms RelativeFM.Spaces.Conservative.isZero_of_isZero_modulePullback
#print axioms RelativeFM.Spaces.Conservative.isZero_of_isZero_pull_of_isFlat_of_isSurjective
#print axioms RelativeFM.Spaces.Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective
#print axioms RelativeFM.Spaces.Conservative.tfae_isZero_pull
#print axioms
  RelativeFM.Spaces.Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective
#print axioms RelativeFM.Spaces.Conservative.isQuasiAffineHom_of_comp_of_diagonal
#print axioms RelativeFM.Spaces.Conservative.isZero_of_isZero_push_of_factorization
#print axioms RelativeFM.Spaces.Conservative.QuasiAffinePushConservativeStatement
#print axioms RelativeFM.Spaces.Conservative.nonVacuity_faithfullyFlat
#print axioms RelativeFM.Spaces.Conservative.nonVacuity_tfae_isZero_pull
#print axioms RelativeFM.Spaces.Conservative.isQuasiAffineHom_of_isIso
#print axioms RelativeFM.Spaces.Conservative.nonVacuity_isQuasiAffineHom_of_comp_of_diagonal
#print axioms RelativeFM.Spaces.Conservative.nonVacuity_isZero_of_isZero_push_of_factorization
-- GL26 Lemmas 2.8, 2.9 (independence of the representative), 2.19 (`Spaces/Points/`)
#print axioms RelativeFM.Spaces.Points.pts_fieldSpace_eq
#print axioms RelativeFM.Spaces.Points.hom_ofHom
#print axioms RelativeFM.Spaces.Points.range_ptsMap
#print axioms RelativeFM.Spaces.Points.ptsMap_fieldSpace_surjective
#print axioms RelativeFM.Spaces.Points.ofHom_represents_of_mem_range
#print axioms RelativeFM.Spaces.Points.isQuasiAffineHom_diagonal_overIntegers
#print axioms RelativeFM.Spaces.Points.isQuasiAffineHom_toIntegersSpace_of_isQuasiAffine
#print axioms RelativeFM.Spaces.Conservative.quasiAffineComp
#print axioms RelativeFM.Spaces.Points.isQuasiAffineHom_of_isQuasiAffine
#print axioms RelativeFM.Spaces.Points.hom_eq_siteMap_comp
#print axioms RelativeFM.Spaces.Points.isFlatHom_siteMap
#print axioms RelativeFM.Spaces.Points.isSurjective_siteMap
#print axioms RelativeFM.Spaces.Points.isZero_pull_iff_of_dominates
#print axioms RelativeFM.Spaces.Points.isZero_pull_iff_of_point_eq
#print axioms RelativeFM.Spaces.Points.derivedFibreSupport_eq
#print axioms RelativeFM.Spaces.Points.ofHom_represents_of_mem_range_nonVacuity
#print axioms RelativeFM.Spaces.Points.isQuasiAffineHom_of_isQuasiAffine_nonVacuity
#print axioms RelativeFM.Spaces.Points.isZero_pull_iff_of_point_eq_nonVacuity
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_homology_extendScalars_iff
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_iff_forall_isZero_homology
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.fgHomology_obj₃
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_of_isZero_tensor_iteratedSmulCone
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.devissage_pow
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.devissage_bounded
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.iteratedSmulCone_bounds
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_of_isZero_extendScalars_residueField
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_extendScalars_residueField_iff
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.not_isZero_extendScalars_single_self
-- GL26 §2.4, duality for spaces (`Spaces/Duality/`)
#print axioms RelativeFM.Spaces.Duality.Tag0E55Input
#print axioms RelativeFM.Spaces.Duality.Tag04NXInput
#print axioms RelativeFM.Spaces.Duality.IsNoethSepFpHom
#print axioms RelativeFM.Spaces.Duality.Compactification
#print axioms RelativeFM.Spaces.Duality.upperTimes
#print axioms RelativeFM.Spaces.Duality.upperTimesAdj
#print axioms RelativeFM.Spaces.Duality.upperTimesCompIso
#print axioms RelativeFM.Spaces.Duality.upperShriek
#print axioms RelativeFM.Spaces.Duality.hom_push_eq_zero
#print axioms RelativeFM.Spaces.Duality.bijective_comp_unit
#print axioms RelativeFM.Spaces.Duality.pushPullAdj
#print axioms RelativeFM.Spaces.Duality.upperTimesIsoPullQc
#print axioms RelativeFM.Spaces.Duality.upperTimesIsoUpperShriek
#print axioms RelativeFM.Spaces.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom
#print axioms RelativeFM.Spaces.Duality.isNoethSepFpHom_id
#print axioms RelativeFM.Spaces.Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable
-- GL26 §2.2 internal Hom: Lemmas 2.10, 2.11, 2.16 (`Spaces/InternalHom/`; naturality of
-- 2.10 in `K` and `M`)
#print axioms RelativeFM.Spaces.coherator
#print axioms RelativeFM.Spaces.coheratorAdj
#print axioms RelativeFM.Spaces.tensorQcRightQcHomAdj
#print axioms RelativeFM.Spaces.tensorQcRightAdjointIsoQcHom
#print axioms RelativeFM.Spaces.tensorQcRightAdjointObjIsoSheafHomObjOfDqc
#print axioms RelativeFM.Spaces.tensorQcRightAdjointObjIsoSheafHomObjOfDqc_hom
#print axioms RelativeFM.Spaces.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent
#print axioms RelativeFM.Spaces.sheafHomObj_mem_Dqc_of_isPseudoCoherent
#print axioms RelativeFM.Spaces.sheafHomObj_mem_Dqc_of_perfect
#print axioms RelativeFM.Spaces.sheafHomIsoTensorDualRight
#print axioms RelativeFM.Spaces.tensorBraiding
#print axioms RelativeFM.Spaces.tensorAssoc
#print axioms RelativeFM.Spaces.tensorSheafHomIso
#print axioms RelativeFM.Spaces.tensorSheafHomIsoApp
#print axioms RelativeFM.Spaces.tensorSheafHomIsoApp_naturality
#print axioms RelativeFM.Spaces.sheafHomIsoTensorDualLeft
#print axioms RelativeFM.Spaces.conjugateEquiv_tensorSheafHomAdj
#print axioms RelativeFM.Spaces.sheafHomIsoTensorDualRight_naturality
#print axioms RelativeFM.Spaces.bidualIso_naturality
#print axioms RelativeFM.Spaces.sheafHomIsoTensorDualLeft_naturality
#print axioms RelativeFM.Spaces.tensorSheafHomIso_hom_naturality_M
#print axioms RelativeFM.Spaces.tensorSheafHomIso_hom_naturality_K
#print axioms RelativeFM.Spaces.tensorSheafHomIsoApp_naturality_M
#print axioms RelativeFM.Spaces.tensorSheafHomIsoApp_naturality_K
#print axioms RelativeFM.Spaces.qcHomPullbackMap
#print axioms RelativeFM.Spaces.qcHomPullbackMap_comp_counit
#print axioms RelativeFM.Spaces.isIso_qcHomPullbackMap_of_isIso
#print axioms RelativeFM.Spaces.isIso_qcHomPullbackMap_of_perf
#print axioms RelativeFM.Spaces.isIso_qcHomPullbackMap_coheratorAdj_of_perf
#print axioms RelativeFM.Spaces.isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso
#print axioms RelativeFM.Spaces.exists_coherator_affine
#print axioms RelativeFM.Spaces.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent_nonVacuity
#print axioms RelativeFM.Spaces.tensorSheafHomIso_nonVacuity
#print axioms RelativeFM.Spaces.isIso_qcHomPullbackMap_coheratorAdj_of_perf_nonVacuity
#print axioms RelativeFM.Spaces.isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso_nonVacuity
-- GL26 §5 quasi-perfect objects: Lemmas 5.3 (1), (2), 5.9 (`Spaces/QuasiPerfect/`)
#print axioms RelativeFM.Spaces.QuasiPerfect.Tag09JBInput
#print axioms RelativeFM.Spaces.QuasiPerfect.Tag0GFHInput
#print axioms RelativeFM.Spaces.QuasiPerfect.Tag0GFIInput
#print axioms RelativeFM.Spaces.QuasiPerfect.QcohTruncLEInput
#print axioms RelativeFM.Spaces.QuasiPerfect.StructureSheafQcohInput
#print axioms RelativeFM.Spaces.QuasiPerfect.perf_tensorObj
#print axioms RelativeFM.Spaces.QuasiPerfect.pullQcPushQcAdj
#print axioms RelativeFM.Spaces.QuasiPerfect.projectionFormulaMap_naturality
#print axioms RelativeFM.Spaces.QuasiPerfect.projNatTrans
#print axioms RelativeFM.Spaces.QuasiPerfect.projIsoQc
#print axioms RelativeFM.Spaces.QuasiPerfect.pushQcQcHomUpperTimesIsoOfAdj
#print axioms RelativeFM.Spaces.QuasiPerfect.pushQcQcHomUpperTimesIso
#print axioms RelativeFM.Spaces.QuasiPerfect.pushQcQcHomUpperTimesIsoApp
#print axioms RelativeFM.Spaces.QuasiPerfect.isQuasiPerfect_tensorObj_of_perf
#print axioms RelativeFM.Spaces.QuasiPerfect.upperTimes_isGE
#print axioms RelativeFM.Spaces.QuasiPerfect.homEquivShift
#print axioms RelativeFM.Spaces.QuasiPerfect.dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE
#print axioms RelativeFM.Spaces.QuasiPerfect.structureSheafQc
#print axioms RelativeFM.Spaces.QuasiPerfect.dbqc_sheafHomObj_upperTimes_structureSheafQc
#print axioms RelativeFM.Spaces.QuasiPerfect.isQcqsHom_id
#print axioms RelativeFM.Spaces.QuasiPerfect.pushQcQcHomUpperTimesIso_nonVacuity
#print axioms
  RelativeFM.Spaces.QuasiPerfect.isQuasiPerfect_tensorObj_and_dbqc_sheafHomObj_nonVacuity
-- GL26 §2.3 functoriality on kernels: Lemmas 2.25, 2.26 (`Spaces/Kernels/`)
#print axioms RelativeFM.Spaces.Kernels.tensorLeftUnitor
#print axioms RelativeFM.Spaces.Kernels.Dqc_structureObj
#print axioms RelativeFM.Spaces.Kernels.projNatRight
#print axioms RelativeFM.Spaces.Kernels.isPullback_triple
#print axioms RelativeFM.Spaces.Kernels.isQuasiCompact_diagonal
#print axioms RelativeFM.Spaces.Kernels.isQuasiSeparated_diagonal
#print axioms RelativeFM.Spaces.Kernels.diagTrans
#print axioms RelativeFM.Spaces.Kernels.isIso_diagTrans_app
#print axioms RelativeFM.Spaces.Kernels.diagKernelTransformIso
#print axioms RelativeFM.Spaces.Kernels.diagKernelTransformIsoQc
#print axioms RelativeFM.Spaces.Kernels.nonempty_transformOver_diagKernel_iso_of_isProper
#print axioms RelativeFM.Spaces.Kernels.convolution
#print axioms RelativeFM.Spaces.Kernels.isIso_theta_app
#print axioms RelativeFM.Spaces.Kernels.convRight
#print axioms RelativeFM.Spaces.Kernels.isIso_convRight_app
#print axioms RelativeFM.Spaces.Kernels.nonempty_transformOver_comp_iso_convolution_of_isProper
#print axioms RelativeFM.Spaces.Kernels.nonempty_transformOver_diagKernel_iso_nonVacuity
#print axioms RelativeFM.Spaces.Kernels.nonempty_transformOver_comp_iso_convolution_nonVacuity
-- GL26 Lemma 5.4 (`lem:neeman2023cor5_10`), box products of compact generators
-- (`Spaces/BoxGeneration/`)
#print axioms RelativeFM.Spaces.BoxGeneration.EtaleBaseChangeInput
#print axioms RelativeFM.Spaces.BoxGeneration.IsCompactGeneratorQc
#print axioms RelativeFM.Spaces.BoxGeneration.boxObj
#print axioms RelativeFM.Spaces.BoxGeneration.perf_boxObj
#print axioms RelativeFM.Spaces.BoxGeneration.isQcqs_fst
#print axioms RelativeFM.Spaces.BoxGeneration.pullback_isQcqs
#print axioms RelativeFM.Spaces.BoxGeneration.perf_boxObj_and_isCompactObject
#print axioms RelativeFM.Spaces.BoxGeneration.pullUnitIso
#print axioms RelativeFM.Spaces.BoxGeneration.leftUnitIso
#print axioms RelativeFM.Spaces.BoxGeneration.subsingleton_hom_of_isZero_push_sheafHom
#print axioms RelativeFM.Spaces.BoxGeneration.homEquivPushSheafHom
#print axioms RelativeFM.Spaces.BoxGeneration.homEquivPushShift
#print axioms RelativeFM.Spaces.BoxGeneration.isPullback_coverMap
#print axioms RelativeFM.Spaces.BoxGeneration.subsingleton_hom_coverMap
#print axioms RelativeFM.Spaces.BoxGeneration.isZero_of_orthogonal_box
#print axioms RelativeFM.Spaces.BoxGeneration.BoxObjIsCompactGeneratorQcStatement
#print axioms RelativeFM.Spaces.BoxGeneration.isCompactGeneratorQc_boxObj_of_conservative
#print axioms RelativeFM.Spaces.BoxGeneration.isCompactGeneratorQc_boxObj_of_isAffineHom
#print axioms RelativeFM.Spaces.BoxGeneration.isCompactGeneratorQc_boxObj_of_factorization
#print axioms RelativeFM.Spaces.BoxGeneration.conservative_of_isZero_of_orthogonal_box
#print axioms RelativeFM.Spaces.BoxGeneration.isZero_of_orthogonal_box_unit_iff
#print axioms RelativeFM.Spaces.BoxGeneration.exists_isCompactGeneratorQc
#print axioms RelativeFM.Spaces.BoxGeneration.isCompactGeneratorQc_boxObj_nonVacuity
#print axioms
  RelativeFM.Spaces.BoxGeneration.isCompactGeneratorQc_boxObj_of_factorization_nonVacuity
#print axioms RelativeFM.Spaces.BoxGeneration.isZero_of_orthogonal_box_unit_iff_nonVacuity
-- GL26 §3 (`sec:perfectness`): Lemmas 3.1 (`lem:23`), 3.3 (`lem:34`), Proposition 3.12
-- (`prop:perfectness`), the implications proved (`Spaces/Perfectness/`)
#print axioms RelativeFM.Spaces.Perfectness.AffinePushforwardLEInput
#print axioms RelativeFM.Spaces.Perfectness.PushforwardGEInput
#print axioms RelativeFM.Spaces.Perfectness.Tag068VInput
#print axioms RelativeFM.Spaces.Perfectness.PerfectTensorGEInput
#print axioms RelativeFM.Spaces.Perfectness.PerfectTensorLEInput
#print axioms RelativeFM.Spaces.Perfectness.isAffineHom_representative
#print axioms RelativeFM.Spaces.Perfectness.dbqc_push_of_isAffineHom
#print axioms RelativeFM.Spaces.Perfectness.isLE_of_isLE_push
#print axioms RelativeFM.Spaces.Perfectness.isGE_of_isGE_push
#print axioms RelativeFM.Spaces.Perfectness.dbqc_of_dbqc_push
#print axioms RelativeFM.Spaces.Perfectness.dbqc_push_representative
#print axioms RelativeFM.Spaces.Perfectness.dbqc_push_representative_unitD
#print axioms RelativeFM.Spaces.Perfectness.projectionIso
#print axioms RelativeFM.Spaces.Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push
#print axioms RelativeFM.Spaces.Perfectness.HasFiniteFlatDimension
#print axioms RelativeFM.Spaces.Perfectness.FibreUniformlyBoundedBelow
#print axioms RelativeFM.Spaces.Perfectness.hasFiniteFlatDimension_of_perf
#print axioms RelativeFM.Spaces.Perfectness.tensorPointBounded_of_hasFiniteFlatDimension
#print axioms RelativeFM.Spaces.Perfectness.fibreBounded_of_tensorPointBounded
#print axioms RelativeFM.Spaces.Perfectness.fibreBoundedSome_of_fibreBounded
#print axioms RelativeFM.Spaces.Perfectness.fibreBoundedClosed_of_fibreBounded
#print axioms RelativeFM.Spaces.Perfectness.fibreBoundedSomeClosed_of_fibreBoundedSome
#print axioms RelativeFM.Spaces.Perfectness.fibreBoundedSomeClosed_of_fibreBoundedClosed
#print axioms RelativeFM.Spaces.Perfectness.homBounded_of_perf
#print axioms RelativeFM.Spaces.Perfectness.homPointBounded_of_homBounded
#print axioms RelativeFM.Spaces.Perfectness.fibreUniformlyBoundedBelow_of_perf
#print axioms RelativeFM.Spaces.Perfectness.perf_of_fibreUniformlyBoundedBelow
#print axioms RelativeFM.Spaces.Perfectness.isPerfect_iff_fibreUniformlyBoundedBelow
#print axioms RelativeFM.Spaces.Perfectness.homBounded_of_fibreUniformlyBoundedBelow
#print axioms RelativeFM.Spaces.Perfectness.baseRepresentative
#print axioms RelativeFM.Spaces.Perfectness.baseSpace_qcqs
#print axioms RelativeFM.Spaces.Perfectness.hasFiniteFlatDimension_of_isZero
#print axioms RelativeFM.Spaces.Perfectness.conditions_of_isZero
#print axioms RelativeFM.Spaces.Perfectness.dbqc_push_representative_nonVacuity
#print axioms
  RelativeFM.Spaces.Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push_nonVacuity
-- GL26 Lemmas 3.5, 3.7, 3.8 (`Spaces/PerfectLocality/`)
#print axioms RelativeFM.Spaces.PerfectLocality.exists_isEtalePresentation
#print axioms RelativeFM.Spaces.PerfectLocality.perf_of_perf_pull_of_isEtale_of_isSurjective
#print axioms RelativeFM.Spaces.PerfectLocality.perf_iff_exists_isEtalePresentation_perf_pull
#print axioms RelativeFM.Spaces.PerfectLocality.perf_iff_forall_isEtalePresentation_perf_pull
#print axioms RelativeFM.Spaces.PerfectLocality.isPseudoCoherent_pull_of_tag08H4
#print axioms RelativeFM.Spaces.PerfectLocality.perf_pull_of_tag08H6
#print axioms RelativeFM.Spaces.PerfectLocality.isPseudoCoherent_of_isPseudoCoherent_pull
#print axioms
  RelativeFM.Spaces.PerfectLocality.isPseudoCoherent_of_isPseudoCoherent_pull_of_isNoetherianSpace
#print axioms RelativeFM.Spaces.PerfectLocality.isPseudoCoherent_iff_isPseudoCoherent_pull
#print axioms RelativeFM.Spaces.PerfectLocality.hom_eq_of_dominates
#print axioms RelativeFM.Spaces.PerfectLocality.isFlat_domHom
#print axioms RelativeFM.Spaces.PerfectLocality.isSurjective_domHom
#print axioms RelativeFM.Spaces.PerfectLocality.isBounded_pull_iff_of_isFlat_of_isSurjective
#print axioms RelativeFM.Spaces.PerfectLocality.isBounded_pull_iff_of_dominates
#print axioms RelativeFM.Spaces.PerfectLocality.dbCoh_pull_iff_isBounded
#print axioms RelativeFM.Spaces.PerfectLocality.exists_dbCoh_pull_iff_forall_dbCoh_pull
#print axioms
  RelativeFM.Spaces.PerfectLocality.nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull
#print axioms
  RelativeFM.Spaces.PerfectLocality.nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull
#print axioms RelativeFM.Spaces.PerfectLocality.nonVacuity_exists_dbCoh_pull_iff_forall_dbCoh_pull
#print axioms RelativeFM.Spaces.RelPerfect.AffinePushIsLEInput
#print axioms RelativeFM.Spaces.RelPerfect.Tag08GBFourInput
#print axioms RelativeFM.Spaces.RelPerfect.AffineSeparatedInput
#print axioms RelativeFM.Spaces.RelPerfect.isLE_of_isLE_obj
#print axioms RelativeFM.Spaces.RelPerfect.isGE_of_isGE_obj
#print axioms RelativeFM.Spaces.Perfectness.dbqc_iff
#print axioms RelativeFM.Spaces.Perfectness.dbqc_of_iso
#print axioms RelativeFM.Spaces.RelPerfect.isGE_push
#print axioms RelativeFM.Spaces.RelPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated
#print axioms RelativeFM.Spaces.RelPerfect.dbqc_push_of_isQcqsHom
#print axioms RelativeFM.Spaces.RelPerfect.dbqc_pull_of_isFlat
#print axioms RelativeFM.Spaces.RelPerfect.dbqc_of_dbqc_pull
#print axioms RelativeFM.Spaces.RelPerfect.pullTensorIso
#print axioms RelativeFM.Spaces.RelPerfect.pullSquareIso
#print axioms RelativeFM.Spaces.RelPerfect.pullTensorSquareIso
#print axioms RelativeFM.Spaces.Perfectness.dbqc_unitD
#print axioms RelativeFM.Spaces.RelPerfect.dbqc_of_isRelativelyPerfect
#print axioms RelativeFM.Spaces.RelPerfect.PushReflectsBounded
#print axioms RelativeFM.Spaces.RelPerfect.QuasiAffinePushReflectsBoundedStatement
#print axioms RelativeFM.Spaces.RelPerfect.pushM
#print axioms RelativeFM.Spaces.RelPerfect.pushUnit
#print axioms RelativeFM.Spaces.RelPerfect.pushUnit_isRightDerivedFunctor
#print axioms RelativeFM.Spaces.RelPerfect.isLE_push_of_isAffineHom
#print axioms RelativeFM.Spaces.RelPerfect.pushReflectsBounded_of_isAffineHom
#print axioms RelativeFM.Spaces.RelPerfect.pushReflectsBounded_of_isOpenImmersion
#print axioms RelativeFM.Spaces.RelPerfect.pushReflectsBounded_comp_of_factorization
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_of_iso
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_pull_comp
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_of_pull
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_of_pull_of_isPullback
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_pull_of_baseChangeIso
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_pull_of_pushReflectsBounded
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_pull_of_factorization
#print axioms RelativeFM.Spaces.RelPerfect.IsQcqsScheme
#print axioms RelativeFM.Spaces.RelPerfect.isQcqsScheme_of_isAffine
#print axioms RelativeFM.Spaces.RelPerfect.FlatLocallyRelativelyPerfect
#print axioms RelativeFM.Spaces.RelPerfect.EtaleLocallyRelativelyPerfect
#print axioms RelativeFM.Spaces.RelPerfect.etaleLocally_of_flatLocally
#print axioms RelativeFM.Spaces.RelPerfect.exists_affine_etale_chart
#print axioms RelativeFM.Spaces.RelPerfect.isQuasiCompactSpace_yonedaSpace
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_of_etaleLocally
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_of_flatLocally
#print axioms RelativeFM.Spaces.RelPerfect.etaleLocally_of_isRelativelyPerfect
#print axioms
  RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_pushReflectsBounded
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom
#print axioms
  RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_affine_charts
#print axioms
  RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated
#print axioms RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_id_unitD
#print axioms RelativeFM.Spaces.RelPerfect.id_properties
#print axioms RelativeFM.Spaces.RelPerfect.nonVacuity_section_4
#print axioms RelativeFM.Spaces.Properness.Tag08IKInput
#print axioms RelativeFM.Spaces.Properness.Tag08GKInput
#print axioms RelativeFM.Spaces.Properness.ProperFiniteTypeSupportInput
#print axioms RelativeFM.Spaces.Properness.CoherentFiniteTypeInput
#print axioms RelativeFM.Spaces.Properness.PerfectTensorPseudoCoherentInput
#print axioms RelativeFM.Spaces.Properness.isPseudoCoherent_of_iso
#print axioms RelativeFM.Spaces.Properness.DbCohC
#print axioms RelativeFM.Spaces.Properness.derivedCategoryBBounded_isCoherent_iff
#print axioms RelativeFM.Spaces.Properness.dbCoh_push_of_isProper
#print axioms RelativeFM.Spaces.Properness.PerfOfTensorPointBoundedStatement
#print axioms RelativeFM.Spaces.Properness.IsQuasiPerfectOfIsRelativelyPerfectStatement
#print axioms RelativeFM.Spaces.Properness.dbCoh_push_tensorObj_and_tensorPointBounded
#print axioms
  RelativeFM.Spaces.Properness.isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded
#print axioms RelativeFM.Spaces.Properness.isQuasiPerfect_of_isRelativelyPerfect
#print axioms RelativeFM.Spaces.Properness.highHomVanishing
#print axioms RelativeFM.Spaces.Properness.triangEnvelope_le_highHomVanishing
#print axioms RelativeFM.Spaces.Properness.homShift_eq_zero_of_isGE
#print axioms RelativeFM.Spaces.Properness.exists_isGE_iff_hom_shift_eq_zero
#print axioms RelativeFM.Spaces.Properness.homShiftNeg_eq_zero_of_isLE
#print axioms RelativeFM.Spaces.Properness.exists_isLE_iff_hom_shift_neg_eq_zero
#print axioms RelativeFM.Spaces.Properness.dqc_of_dminusCoh
#print axioms RelativeFM.Spaces.Properness.isPseudoCoherent_of_dminusCoh
#print axioms RelativeFM.Spaces.Properness.dminusCoh_of_isPseudoCoherent
#print axioms RelativeFM.Spaces.Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement
open RelativeFM.Spaces.Properness in
#print axioms isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_of_perfOfTensorPointBounded
#print axioms RelativeFM.Spaces.Properness.isRelativelyPerfect_of_isQuasiPerfect
#print axioms RelativeFM.Spaces.Properness.isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh
#print axioms RelativeFM.Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh
#print axioms RelativeFM.Spaces.Properness.ClosedPointResidueStatement
#print axioms
  RelativeFM.Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent
#print axioms RelativeFM.Spaces.Properness.dbCoh_tensorObj_pull_of_isRelativelyPerfect
#print axioms RelativeFM.Spaces.Properness.isQuasiPerfect_of_dbCoh_tensor
#print axioms RelativeFM.Spaces.Properness.isRelativelyPerfect_tfae_of_closedPointResidue
#print axioms RelativeFM.Spaces.Properness.isQuasiPerfect_of_isRelativelyPerfect_nonVacuity
#print axioms RelativeFM.Spaces.Properness.exists_isGE_iff_hom_shift_eq_zero_nonVacuity
#print axioms RelativeFM.Spaces.Properness.exists_isGE_iff_hom_shift_eq_zero_nonVacuity_affine
-- GL26 §6, second half: Lemmas 6.10, 6.12, 6.13, Proposition 6.8
#print axioms RelativeFM.Spaces.Dbcoh.ProperNoetherianInput
#print axioms RelativeFM.Spaces.Dbcoh.TensorIsLEInput
#print axioms RelativeFM.Spaces.Dbcoh.IsTorIndependentSquare
#print axioms RelativeFM.Spaces.Dbcoh.cubeMap_fst
#print axioms RelativeFM.Spaces.Dbcoh.cubeMap_snd
#print axioms RelativeFM.Spaces.Dbcoh.isPullback_cubeMap_fst
#print axioms RelativeFM.Spaces.Dbcoh.isPullback_cubeMap_snd
#print axioms RelativeFM.Spaces.Dbcoh.isTorIndependentSquare_cube_faces_of_isFlatHom
#print axioms RelativeFM.Spaces.Dbcoh.isProperHom_fst
#print axioms RelativeFM.Spaces.Dbcoh.isProperHom_snd
#print axioms RelativeFM.Spaces.Dbcoh.isNoetherianSpace_of_isProperHom
#print axioms RelativeFM.Spaces.Dbcoh.isClosedMap_ptsMap_of_isProperHom
#print axioms RelativeFM.Spaces.Dbcoh.dbCoh_iff_of_isNoetherian
#print axioms RelativeFM.Spaces.Dbcoh.isPseudoCoherent_tensorObj
#print axioms RelativeFM.Spaces.Dbcoh.dbCoh_push_of_isProper
#print axioms RelativeFM.Spaces.Dbcoh.DbCohSupported
#print axioms RelativeFM.Spaces.Dbcoh.dbCohSupported_push_of_isProper
#print axioms RelativeFM.Spaces.Dbcoh.IsRelativelyPerfectFstIffPreservesDbCohStatement
#print axioms RelativeFM.Spaces.Dbcoh.dbCoh_tensorObj_pull
#print axioms RelativeFM.Spaces.Dbcoh.transformOver_preserves_dbCoh_of_isRelativelyPerfect
#print axioms RelativeFM.Spaces.Dbcoh.ptsMap_comp_apply
#print axioms RelativeFM.Spaces.Dbcoh.ptsMap_hom_eq
#print axioms RelativeFM.Spaces.Dbcoh.isZero_baseChangeKernel
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOver_and_isZero_fibreTransform_of_notMem
#print axioms RelativeFM.Spaces.Dbcoh.ExistsIsGEIffHomShiftEqZeroStatement
#print axioms RelativeFM.Spaces.Dbcoh.forall_shift_hom_eq_zero_iff
#print axioms RelativeFM.Spaces.Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero
#print axioms RelativeFM.Spaces.Dbcoh.sheafHomUnitIsoDual
#print axioms RelativeFM.Spaces.Dbcoh.dualPullIso
#print axioms RelativeFM.Spaces.Dbcoh.sheafHomPullIso
#print axioms RelativeFM.Spaces.Dbcoh.boxHomEquiv
#print axioms RelativeFM.Spaces.Dbcoh.isRelativelyPerfect_of_transformOver_preserves_dbCoh
#print axioms RelativeFM.Spaces.Dbcoh.isRelativelyPerfect_iff_transformOver_preserves_dbCoh
#print axioms RelativeFM.Spaces.Dbcoh.supp_eq_empty_of_isZero
#print axioms RelativeFM.Spaces.Dbcoh.dbCohSupported_of_isZero
#print axioms RelativeFM.Spaces.Dbcoh.nonVacuity_isTorIndependentSquare_cube_faces_of_isFlatHom
#print axioms
  RelativeFM.Spaces.Dbcoh.nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh
#print axioms RelativeFM.Spaces.Dbcoh.nonVacuity_dbCohSupported_push_of_isProper
#print axioms RelativeFM.Spaces.Dbcoh.nonVacuity_isRelPerfOver_and_isZero_fibreTransform_of_notMem
#print axioms RelativeFM.Spaces.Dbcoh.nonVacuity_transformOver_preserves_dbCoh_of_isZero
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverFst_of_faithfullyFlat_baseChangeKernel
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverSnd_of_faithfullyFlat_baseChangeKernel
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOver_of_faithfullyFlat_baseChangeKernel
#print axioms RelativeFM.Spaces.Dbcoh.PerfOfFibreBoundedSomeClosedStatement
#print axioms RelativeFM.Spaces.Dbcoh.exists_representative_over
#print axioms RelativeFM.Spaces.Dbcoh.isNoetherianSpace_space
#print axioms RelativeFM.Spaces.Dbcoh.dbqc_of_perf
#print axioms RelativeFM.Spaces.Dbcoh.perf_pull_push_tensorObj
#print axioms RelativeFM.Spaces.Dbcoh.isRelativelyPerfect_of_closedFibres
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverFst_of_closedFibres
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverSnd_of_closedFibres
#print axioms RelativeFM.Spaces.Dbcoh.nonVacuity_faithfullyFlat
#print axioms RelativeFM.Spaces.Dbcoh.nonVacuity_isRelPerfOver_of_baseChangeKernel
#print axioms RelativeFM.Spaces.Dbcoh.isRelativelyPerfect_pull_of_torIndependent
#print axioms RelativeFM.Spaces.Dbcoh.isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverFst_baseChangeKernel
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverSnd_baseChangeKernel
#print axioms RelativeFM.Spaces.Dbcoh.fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae
#print axioms RelativeFM.Spaces.Dbcoh.nonVacuity_fibreTransform_preserves_dbCoh_and_perf
#print axioms RelativeFM.Spaces.Dbcoh.RelativelyPerfectIffPreservesStatement
#print axioms RelativeFM.Spaces.Dbcoh.transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect
#print axioms RelativeFM.Spaces.Dbcoh.isRelativelyPerfect_snd_iff_transformOver_preserves_perf
open RelativeFM.Spaces.Dbcoh in
#print axioms isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae
-- GL26 Corollary 6.18, Theorem 1.5 (`Dbcoh/Corollary618.lean`, `Dbcoh/Theorem15.lean`)
#print axioms RelativeFM.Spaces.Dbcoh.isNoetherianSpace_yonedaSpace_of_isEtale
#print axioms RelativeFM.Spaces.Dbcoh.pullbackMapOfComp
#print axioms RelativeFM.Spaces.Dbcoh.isPullback_pullbackMapOfComp
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverFst_baseChangeKernel_of_cover
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverSnd_baseChangeKernel_of_cover
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverFst_baseChangeKernel_tfae
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOverSnd_baseChangeKernel_tfae
#print axioms RelativeFM.Spaces.Dbcoh.isRelPerfOver_baseChangeKernel_tfae
-- GL26 Proposition 12.8 (`Spaces/Locus/`), with its helpers in §5 and §6
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isQuasiPerfect_of_compactGenerator
#print axioms RelativeFM.Spaces.Dbcoh.dbCoh_push_tensorObj
#print axioms RelativeFM.Spaces.Locus.openSubspace
#print axioms RelativeFM.Spaces.Locus.openSubspaceι
#print axioms RelativeFM.Spaces.Locus.isOpenImmersion_openSubspaceι
#print axioms RelativeFM.Spaces.Locus.isFlatHom_openSubspaceι
#print axioms RelativeFM.Spaces.Locus.range_ptsMap_openSubspaceι
#print axioms RelativeFM.Spaces.Locus.range_le_openSubspaceOfPoints
#print axioms RelativeFM.Spaces.Locus.openSubspaceLift
#print axioms RelativeFM.Spaces.Locus.openSubspaceLift_ι
#print axioms RelativeFM.Spaces.Locus.isQuasiCompactSpace_openSubspace
#print axioms RelativeFM.Spaces.Locus.isAbsolutelyQuasiSeparated_openSubspace
#print axioms RelativeFM.Spaces.Locus.isNoetherianSpace_openSubspace
#print axioms RelativeFM.Spaces.Locus.isOpenEmbedding_ptsMap_openSubspaceι
#print axioms RelativeFM.Spaces.Locus.isCompactGeneratorQc_pull
#print axioms RelativeFM.Spaces.Locus.relPerfLocusFst
#print axioms RelativeFM.Spaces.Locus.relPerfLocusSnd
#print axioms RelativeFM.Spaces.Locus.PerfectLocusIsOpenStatement
#print axioms RelativeFM.Spaces.Locus.perfectFibreLocus
#print axioms RelativeFM.Spaces.Locus.ptsMap_ptsMap_fst
#print axioms RelativeFM.Spaces.Locus.mem_perfectFibreLocus_of_isRelativelyPerfect
#print axioms RelativeFM.Spaces.Locus.isRelativelyPerfect_of_forall_mem_perfectFibreLocus
#print axioms RelativeFM.Spaces.Locus.isRelativelyPerfect_baseChange_iff
#print axioms RelativeFM.Spaces.Locus.isRelPerfOverFst_baseChangeKernel_iff
#print axioms RelativeFM.Spaces.Locus.isRelPerfOverSnd_baseChangeKernel_iff
#print axioms RelativeFM.Spaces.Locus.locus_eq_compl
#print axioms RelativeFM.Spaces.Locus.isOpen_relPerfLocusFst
#print axioms RelativeFM.Spaces.Locus.isOpen_relPerfLocusSnd
#print axioms RelativeFM.Spaces.Locus.relPerfLocusFst_eq_forall
#print axioms RelativeFM.Spaces.Locus.relPerfLocusSnd_eq_forall
#print axioms RelativeFM.Spaces.Locus.isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd
#print axioms RelativeFM.Spaces.Locus.isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd_nonVacuity
#print axioms RelativeFM.Spaces.Locus.perfectFibreLocus_of_isZero
#print axioms RelativeFM.Spaces.Locus.nonVacuity_openSubspace
-- GL26 §12 (`Spaces/Openness/`): transport along isomorphisms, iterated base change, Lemma 12.2,
-- Corollaries 12.4, 12.5
#print axioms RelativeFM.Spaces.Openness.fullyFaithfulOn_conj
#print axioms RelativeFM.Spaces.Openness.isEquivalenceOn_conj
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_conj
#print axioms RelativeFM.Spaces.Openness.pullEquivalence
#print axioms RelativeFM.Spaces.Openness.pushIsoPull
#print axioms RelativeFM.Spaces.Openness.pullInvPullIso
#print axioms RelativeFM.Spaces.Openness.pullPullInvIso
#print axioms RelativeFM.Spaces.Openness.isFlatHom_of_iso
#print axioms RelativeFM.Spaces.Openness.isSurjective_of_iso
#print axioms RelativeFM.Spaces.Openness.dqc_pull_iso_iff
#print axioms RelativeFM.Spaces.Openness.dbCoh_pull_iso
#print axioms RelativeFM.Spaces.Openness.pullTensorFlipIso
#print axioms RelativeFM.Spaces.Openness.spanTransformIso
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_spanTransform_of_iso
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_spanTransform_iff
#print axioms RelativeFM.Spaces.Openness.cubeIso
#print axioms RelativeFM.Spaces.Openness.cubeIso_hom_fst
#print axioms RelativeFM.Spaces.Openness.cubeIso_hom_snd
#print axioms RelativeFM.Spaces.Openness.cubeMap_comp
#print axioms RelativeFM.Spaces.Openness.baseChangeKernelCompIso
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_fibreTransform_comp_iff
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_dqc_fibreTransform_comp_iff
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_dbCoh_fibreTransform_comp_iff
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_fibreTransform_congr
#print axioms RelativeFM.Spaces.Openness.isRelPerfOver_baseChangeKernel_congr
#print axioms RelativeFM.Spaces.Openness.isRelativelyPerfect_pull_of_isoSquare
#print axioms RelativeFM.Spaces.Openness.isRelPerfOverFst_baseChangeKernel_comp
#print axioms RelativeFM.Spaces.Openness.isRelPerfOverSnd_baseChangeKernel_comp
#print axioms RelativeFM.Spaces.Points.exists_common_representative
#print axioms RelativeFM.Spaces.Points.isQuasiAffineHom_fieldMap
#print axioms RelativeFM.Spaces.Points.isFlatHom_fieldMap
#print axioms RelativeFM.Spaces.Points.isSurjective_fieldMap
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_fibreTransform_of_point_eq
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq_fullyFaithful
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq_of_descent
#print axioms RelativeFM.Spaces.Openness.point_ofHom_comp
#print axioms RelativeFM.Spaces.Openness.mem_locus_baseChangeKernel_iff
#print axioms RelativeFM.Spaces.Openness.fmLocus_baseChangeKernel_subset
#print axioms RelativeFM.Spaces.Openness.FMLocus_baseChangeKernel_subset
open RelativeFM.Spaces.Openness in
#print axioms preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence
#print axioms RelativeFM.Spaces.Openness.ffLocus
#print axioms RelativeFM.Spaces.Openness.ffLocus_false
#print axioms RelativeFM.Spaces.Openness.ffLocus_true
#print axioms RelativeFM.Spaces.Openness.fibreTransform_dqc_of_dbCoh
#print axioms RelativeFM.Spaces.Openness.fibreTransform_dbCoh_of_dqc
#print axioms RelativeFM.Spaces.Openness.ffLocus_eq_univ_iff
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_dbCoh_baseChange_and_surjective_descent
-- Remark 2.7, the case of D_qc
#print axioms RelativeFM.Spaces.Openness.ProperPushforwardMinusCohInput
#print axioms RelativeFM.Spaces.Openness.isPseudoCoherent_push_of_isProper
#print axioms RelativeFM.Spaces.Openness.isRelPerfOver_of_isEquivalenceOn_dqc
-- Theorem 12.9, Theorem 1.2
#print axioms RelativeFM.Spaces.Statements.IsRelPerfOverOfIsEquivalenceOnStatement
#print axioms RelativeFM.Spaces.Openness.exists_representative_openSubspace
#print axioms RelativeFM.Spaces.Openness.isRelPerf_fibre_of_isEquivalenceOn
#print axioms RelativeFM.Spaces.Openness.isFlatHom_cubeMap
#print axioms RelativeFM.Spaces.Openness.exists_isOpen_isRelPerf_baseChangeKernel
#print axioms
  RelativeFM.Spaces.Openness.isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq
#print axioms RelativeFM.Spaces.Openness.isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase
#print axioms
  RelativeFM.Spaces.Openness.isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq
-- Theorem 12.3: the loci as complements of images of supports
#print axioms RelativeFM.Spaces.Openness.isZero_of_supp_eq_empty
#print axioms RelativeFM.Spaces.Openness.isClosed_supp_of_dbCoh
#print axioms RelativeFM.Spaces.Openness.isZero_pull_fst_iff
#print axioms RelativeFM.Spaces.Openness.isClosed_image_derivedFibreSupport
#print axioms RelativeFM.Spaces.Openness.loci_eq_compl_of_cones
#print axioms RelativeFM.Spaces.Openness.fibre_iff_isIso_pull_unit
#print axioms RelativeFM.Spaces.Openness.isOpen_FMLocus_and_isOpen_fmLocus
#print axioms
  RelativeFM.Spaces.Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange
#print axioms
  RelativeFM.Spaces.Openness.isOpen_FMLocus_and_preimage_FMLocus_eq_of_relativeDualBaseChange
#print axioms
  RelativeFM.Spaces.Openness.isOpen_FMLocus_fmLocus_and_preimage_eq_of_relativeDualBaseChange
-- Corollary 12.5 (1), Fourier–Mukai partners
#print axioms RelativeFM.Spaces.Openness.AreFourierMukaiPartners
#print axioms RelativeFM.Spaces.Openness.areFourierMukaiPartners_baseChange
#print axioms RelativeFM.Spaces.Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity
#print axioms RelativeFM.Spaces.Openness.descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity
-- GL26 Appendix A (Lemmas A.1, A.2, A.3, A.7, A.8)
#print axioms RelativeFM.Spaces.AppendixA.coprod_shiftTail_of_retract
#print axioms RelativeFM.Spaces.AppendixA.glued_tStructure_of_recollement_core
#print axioms RelativeFM.Spaces.AppendixA.glued_tStructure_of_recollement
#print axioms RelativeFM.Spaces.AppendixA.glued_tStructure_of_recollement_nonVacuity_zero
#print axioms RelativeFM.Spaces.AppendixA.glued_tStructure_of_recollement_nonVacuity_affine
#print axioms RelativeFM.Spaces.AppendixA.pull_mem_dqc_supportedOn_preimage
#print axioms RelativeFM.Spaces.AppendixA.push_mem_dqc_supportedOn
-- GL26 Lemma A.8, the categorical steps of the manuscript's proof
-- (`Spaces/AppendixA/GluingStandard.lean`):
#print axioms RelativeFM.Spaces.AppendixA.le_jStar_of_le
#print axioms RelativeFM.Spaces.AppendixA.le_gluedLe_of_le
#print axioms RelativeFM.Spaces.AppendixA.gluedLe_le_le
#print axioms RelativeFM.Spaces.AppendixA.tStructureEquivalent_of_gluedLe
#print axioms RelativeFM.Spaces.AppendixA.isCompactAb_shift
#print axioms RelativeFM.Spaces.AppendixA.shiftTail_eq_of_iso
#print axioms RelativeFM.Spaces.AppendixA.iStarBiprodShiftIso
#print axioms RelativeFM.Spaces.AppendixA.inPreferredClass_of_recollement
-- compactly generated `t`-structures for the coproduct universe of `D_qc`
-- (`Spaces/AppendixA/CompactTStructure.lean`):
#print axioms RelativeFM.Spaces.AppendixA.exists_tStructure_le_zero_eq_coprod
#print axioms RelativeFM.Spaces.AppendixA.ge_one_iff_of_le_zero_eq_coprod
#print axioms RelativeFM.Spaces.AppendixA.push_mem_dqc_supportedOn_nonVacuity
#print axioms
  RelativeFM.Spaces.AppendixA.isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative
#print axioms
  RelativeFM.Spaces.AppendixA.isCompactObject_and_isPaperGenerator_pullZ_obj_of_factorization
open RelativeFM.Spaces.AppendixA in
#print axioms isCompactObject_and_isPaperGenerator_pullZ_obj_of_factorization_nonVacuity
#print axioms RelativeFM.Spaces.AppendixA.StdInPreferredClass
#print axioms RelativeFM.Spaces.AppendixA.PEC
#print axioms RelativeFM.Spaces.AppendixA.StdInPreferredClass.inPreferredClass
#print axioms RelativeFM.Spaces.AppendixA.detectsBelowUniformly_of_tStructureEquivalent
#print axioms RelativeFM.Spaces.AppendixA.stdInPreferredClass_of_inPreferredClass
#print axioms RelativeFM.Spaces.AppendixA.stdInPreferredClass_iff_inPreferredClass
#print axioms RelativeFM.Spaces.AppendixA.PEC.stdInPreferredClass
#print axioms RelativeFM.Spaces.AppendixA.pec_of_forall_isClosed
#print axioms RelativeFM.Spaces.AppendixA.tStructureEquivalent_of_isElementaryDistinguishedSquare
#print axioms RelativeFM.Spaces.AppendixA.pec_of_isElementaryDistinguishedSquare
#print axioms RelativeFM.Spaces.AppendixA.stdInPreferredClass_of_isAffineSpace
#print axioms RelativeFM.Spaces.AppendixA.pec_of_isAffineSpace
#print axioms RelativeFM.Spaces.AppendixA.pec_of_isEmpty
#print axioms RelativeFM.Spaces.AppendixA.pec_of_iso
#print axioms RelativeFM.Spaces.AppendixA.pec_of_qcqs
#print axioms RelativeFM.Spaces.AppendixA.pec_of_isElementaryDistinguishedSquare_nonVacuity
-- GL26 Proposition 5.6, Lemmas 5.13, 5.14 (`Spaces/QuasiPerfectRest/`)
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isGE_pull_of_isFlat
#print axioms RelativeFM.Spaces.QuasiPerfectRest.exists_isGE_upperShriek_obj_uniform
#print axioms RelativeFM.Spaces.QuasiPerfectRest.exists_isGE_upperShriek_obj
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pushTensorKernel
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pushTensorKernelZ
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isZero_iff_isZero_push_tensorObj
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isZero_iff_isZero_push_tensorObj_nonVacuity
#print axioms RelativeFM.Spaces.QuasiPerfectRest.exists_isGE_upperShriek_obj_nonVacuity
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pushTensorPerf
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pushTensorPerfZ
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isStableUnderRetracts_pushTensorPerfZ
#print axioms RelativeFM.Spaces.QuasiPerfectRest.perf_transformOver_obj_of_isQuasiPerfect_snd
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isQuasiPerfect_snd_iff_perf_transformOver_obj
#print axioms
  RelativeFM.Spaces.QuasiPerfectRest.isQuasiPerfect_snd_iff_perf_transformOver_obj_nonVacuity
-- GL26 Lemma 2.13 and Lemmas 7.19, 7.20, 7.21 over algebraic spaces (`Spaces/Mates/`)
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_vert_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.beta_vert_comp
#print axioms RelativeFM.BaseChangeMates.beta_vert_comp_const
#print axioms RelativeFM.Spaces.BaseChange.PullPseudofunctor.Restriction.restrict
#print axioms RelativeFM.Spaces.BaseChange.PullPseudofunctor.Restriction.theta_app_hom
#print axioms RelativeFM.Spaces.BaseChange.PullPseudofunctor.Restriction.isIso_theta_iff
#print axioms RelativeFM.Spaces.Mates.Tag08IRInput
#print axioms RelativeFM.Spaces.Mates.TorIndependentOfFlatInput
#print axioms RelativeFM.Spaces.Mates.TorIndependentSymmInput
#print axioms RelativeFM.Spaces.Mates.isQcqsHom
#print axioms RelativeFM.Spaces.Mates.dqc
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData
#print axioms RelativeFM.Spaces.Mates.conjugateEquiv_lam_qc
#print axioms RelativeFM.Spaces.Mates.thetaLeftMate_eq_theta_qc
#print axioms RelativeFM.Spaces.Mates.upperTimesXi
#print axioms RelativeFM.Spaces.Mates.betaLeftMate_eq_beta_qc
#print axioms RelativeFM.Spaces.Mates.theta_vert_comp_qc
#print axioms RelativeFM.Spaces.Mates.upperTimesXi_vert_comp
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData_pullComp_inv_app_hom
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData_conj_comp
#print axioms RelativeFM.Spaces.Mates.upperTimesAdj
#print axioms RelativeFM.Spaces.Mates.isIso_theta_app_of_torIndep
#print axioms RelativeFM.Spaces.Mates.isIso_theta_app_of_isFlat
#print axioms RelativeFM.Spaces.Mates.isIso_theta_of_forall_app
#print axioms RelativeFM.Spaces.Mates.isIso_theta_of_isEtale
#print axioms RelativeFM.Spaces.Mates.isIso_theta_of_isFlat
#print axioms RelativeFM.Spaces.Mates.isIso_theta_iff_isIso_upperTimesXi
#print axioms RelativeFM.Spaces.Mates.isIso_theta_of_torIndep
#print axioms RelativeFM.Spaces.Mates.isIso_upperTimesXi_of_torIndep
#print axioms RelativeFM.Spaces.Mates.isPullback_and_torIndep_vert_comp
#print axioms RelativeFM.Spaces.Mates.beta_vert_comp_qc
#print axioms RelativeFM.Spaces.Mates.TorIndepOfIsIsoThetaStatement
#print axioms RelativeFM.Spaces.Mates.isPullback_and_torIndep_and_beta_vert_comp
#print axioms RelativeFM.Spaces.Mates.nonempty_sp
#print axioms RelativeFM.Spaces.Mates.isIso_theta_of_isEtale_id
#print axioms RelativeFM.Spaces.Mates.torIndep_and_isIso_theta_and_isIso_upperTimesXi_id
#print axioms RelativeFM.Spaces.Mates.isPullback_and_torIndep_vert_comp_id
-- GL26 Lemma 7.20 (1) ⟹ (3), pieces (`Spaces/Mates/`)
#print axioms RelativeFM.Spaces.Mates.torIndependent_of_affine
#print axioms RelativeFM.Spaces.Mates.algebra_torIndependent_of_flat
#print axioms RelativeFM.Spaces.Mates.torIndep_of_affine_chart_diagram
#print axioms RelativeFM.BaseChangeMates.PullPushData.theta_vert_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_vert_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_left_app_of_vert_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_app_congr
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_left_app_of_two_decompositions
#print axioms RelativeFM.BaseChangeMates.PullPushData.rho_horiz_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.theta_horiz_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.theta_horiz_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_horiz_comp
#print axioms RelativeFM.Spaces.Mates.EssentialDensityStatement
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_of_isIso_app_pull_of_retract
#print axioms RelativeFM.Spaces.Mates.thetaIsoAtStructure_of_isIso
#print axioms RelativeFM.Spaces.Mates.AffineLipmanStatement
#print axioms RelativeFM.Spaces.Mates.ChartsStatement
#print axioms RelativeFM.Spaces.Mates.chartData_id
#print axioms RelativeFM.Spaces.Mates.chartData_id_affine
#print axioms RelativeFM.Spaces.Mates.torIndep_of_isIso_theta_of_chartData
-- GL26 Lemma 5.10 and Stacks 08J9 (`Spaces/QuasiPerfectRest/Ballard.lean`)
#print axioms RelativeFM.Spaces.QuasiPerfectRest.sheafHomTensorIso
#print axioms RelativeFM.Spaces.QuasiPerfectRest.sheafHomTensorIsoApp
#print axioms RelativeFM.Spaces.QuasiPerfectRest.exists_isGE_of_perf
#print axioms RelativeFM.Spaces.QuasiPerfectRest.dplusQc_upperTimes_obj_of_perf
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isQuasiPerfect_sheafHomObj_upperTimes_of_perf
#print axioms RelativeFM.Spaces.QuasiPerfectRest.structureQcObj
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorQcStructureIso
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorQcMapIso
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorQcRightMapIso
#print axioms RelativeFM.Spaces.QuasiPerfectRest.qcHomUpperTimesIso
#print axioms RelativeFM.Spaces.QuasiPerfectRest.perf_structureObj
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isQuasiPerfect_of_iso
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isQuasiPerfect_qcHom_dualizing
#print axioms RelativeFM.Spaces.QuasiPerfectRest.rhomUpperDualIso
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor
#print axioms
  RelativeFM.Spaces.QuasiPerfectRest.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pushTensorQcHomAdj
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isCompactAb_iff_perf
#print axioms
  RelativeFM.Spaces.QuasiPerfectRest.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom
-- GL26 Proposition 5.12, part (II)
#print axioms RelativeFM.Spaces.QuasiPerfectRest.rhomUpper_isTriangulated
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_generator
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect
-- GL26 Proposition 5.16, the reduction
#print axioms RelativeFM.Spaces.QuasiPerfectRest.bidualNu
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_of_isIso_pushTensor
#print axioms RelativeFM.Spaces.QuasiPerfectRest.IsIsoPushTensorBidualNuStatement
#print axioms
  RelativeFM.Spaces.QuasiPerfectRest.isIso_bidualNu_of_isQuasiPerfect_of_isIso_pushTensor
#print axioms RelativeFM.Spaces.QuasiPerfectRest.IsIsoBidualNuStatement
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIsoBidualNuStatement_of_isIso_pushTensor
#print axioms RelativeFM.Spaces.QuasiPerfectRest.bijective_whiskerLeft_comp_of_tensorHomBijective
#print axioms RelativeFM.Spaces.QuasiPerfectRest.bijective_twistEvaluation
#print axioms RelativeFM.Spaces.QuasiPerfectRest.whiskerLeft_tensorLeftHomEquiv_twistEvaluation
#print axioms RelativeFM.Spaces.QuasiPerfectRest.bijective_pushEvaluation
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_map_whiskerLeft_of_biduality
#print axioms RelativeFM.Spaces.QuasiPerfectRest.braidQc_hom_app
#print axioms RelativeFM.Spaces.QuasiPerfectRest.bidualNu_whiskerRight_counit
#print axioms RelativeFM.Spaces.QuasiPerfectRest.prop516PushStatement
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_bidualNu_of_isQuasiPerfect
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIsoBidualNuStatement_holds
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_bidualNu_zero
open RelativeFM.Spaces.QuasiPerfectRest in
#print axioms isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity
-- GL26 Lemma 10.2 on `D_qc` over algebraic spaces (`Spaces/Mates/MateRestrict.lean`,
-- `Spaces/BaseChange/Lemma102.lean`)
#print axioms RelativeFM.Spaces.Mates.resAdj
#print axioms RelativeFM.Spaces.Mates.isIso_resTwoCell_iff
#print axioms RelativeFM.Spaces.Mates.mateEquiv_resTwoCell
#print axioms RelativeFM.Spaces.Mates.mateEquiv_resTwoCell_top
#print axioms RelativeFM.Spaces.BaseChange.PhiQc
#print axioms RelativeFM.Spaces.BaseChange.PhiTQc
#print axioms RelativeFM.Spaces.BaseChange.alphaQc
#print axioms RelativeFM.Spaces.BaseChange.betaQc
#print axioms RelativeFM.Spaces.BaseChange.mateEquiv_alphaQc_eq_betaQc
#print axioms RelativeFM.Spaces.BaseChange.isIso_alphaQc
#print axioms RelativeFM.Spaces.BaseChange.isIso_betaQc
#print axioms RelativeFM.Spaces.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq
#print axioms RelativeFM.Spaces.BaseChange.counitSquare_alphaQc_betaQc
#print axioms RelativeFM.Spaces.BaseChange.unitSquare_alphaQc_betaQc
#print axioms RelativeFM.Spaces.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat
#print axioms RelativeFM.Spaces.BaseChange.pushQcqs_constFMCube
#print axioms RelativeFM.Spaces.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq_id
-- GL26 Lemma 2.13, `Δ`: `d_{f,g}`, `c_{f,g}` commute with the shifts
-- (`Spaces/Mates/ShiftLemmas.lean`, `Spaces/Mates/Delta.lean`)
#print axioms RelativeFM.Spaces.Mates.commShift_of_whiskerLeft_essSurj
#print axioms RelativeFM.Spaces.Mates.commShift_of_isLeftDerivedFunctor
#print axioms RelativeFM.Spaces.Mates.commShift_compCounit_aux
#print axioms RelativeFM.Spaces.Mates.commShift_conjugateEquiv
#print axioms RelativeFM.Spaces.Mates.commShift_mapHomotopyCategory
#print axioms RelativeFM.Spaces.Mates.commShift_mapHomotopyCategoryId
#print axioms RelativeFM.Spaces.Mates.commShift_mapHomotopyCategoryCompIso
#print axioms RelativeFM.Spaces.Mates.Delta.commShift_compComparison
#print axioms RelativeFM.Spaces.Mates.Delta.commShift_compTwoIso
#print axioms RelativeFM.Spaces.Mates.Delta.commShift_compIso
#print axioms RelativeFM.Spaces.Mates.Delta.commShift_canon_iso
#print axioms RelativeFM.Spaces.Mates.Delta.commShift_canon_idIso
#print axioms RelativeFM.Spaces.Mates.delta_pullComp
#print axioms RelativeFM.Spaces.Mates.delta_pullId
#print axioms RelativeFM.Spaces.Mates.delta_pushComp
#print axioms RelativeFM.Spaces.Mates.delta_pushId
-- GL26 Lemma 2.13, `Δ`, on `D_qc` (`Spaces/Mates/ShiftRestrict.lean`,
-- `Spaces/Mates/DeltaQc.lean`)
#print axioms RelativeFM.Spaces.Mates.commShift_res_to_comp
#print axioms RelativeFM.Spaces.Mates.commShift_res_to_id
#print axioms RelativeFM.Spaces.Mates.commShift_res_unit
#print axioms RelativeFM.Spaces.Mates.DeltaRes.pullComp
#print axioms RelativeFM.Spaces.Mates.DeltaRes.pullId
#print axioms RelativeFM.Spaces.Mates.DeltaRes.adj
#print axioms RelativeFM.Spaces.Mates.DeltaRes.pushComp
#print axioms RelativeFM.Spaces.Mates.DeltaRes.pushId
#print axioms RelativeFM.Spaces.Mates.DeltaRes.pull_isTriangulated
#print axioms RelativeFM.Spaces.Mates.DeltaRes.push_isTriangulated
#print axioms RelativeFM.Spaces.Mates.dqcRestriction_pull_isTriangulated
#print axioms RelativeFM.Spaces.Mates.dqcRestriction_push_isTriangulated
#print axioms RelativeFM.Spaces.Mates.dqcRestriction_adj_commShift
#print axioms RelativeFM.Spaces.Mates.dqcRestriction_pullComp_hom_commShift
#print axioms RelativeFM.Spaces.Mates.dqcRestriction_pullId_hom_commShift
#print axioms RelativeFM.Spaces.Mates.dqc_pushComp_hom_commShift
#print axioms RelativeFM.Spaces.Mates.dqc_pushId_hom_commShift
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData_fields_eq
-- GL26 Lemma 2.13, monoidal: `D(𝒪_X)`, `D_qc(X)` symmetric monoidal, `Lf^*` monoidal
-- (`Spaces/Mates/Monoidal.lean`, `MonoidalRestrict.lean`, `MonoidalPull.lean`)
#print axioms RelativeFM.Spaces.Mates.PullTensorAssocInput
#print axioms RelativeFM.Spaces.Mates.PullTensorCompInput
#print axioms RelativeFM.Spaces.Mates.monoidalD
#print axioms RelativeFM.Spaces.Mates.curriedTensor_monoidalD
#print axioms RelativeFM.Spaces.Mates.tensorUnit_monoidalD
#print axioms RelativeFM.Spaces.Mates.symmetricD
#print axioms RelativeFM.Spaces.Mates.Dqc_isMonoidal
#print axioms RelativeFM.Spaces.Mates.monoidalDqc
#print axioms RelativeFM.Spaces.Mates.symmetricDqc
#print axioms RelativeFM.Spaces.Mates.tensorObj_monoidalDqc_eq_tensorQc
#print axioms RelativeFM.Spaces.Mates.tensorUnit_monoidalDqc
#print axioms RelativeFM.Spaces.Mates.tensorRight_monoidalDqc
#print axioms RelativeFM.Spaces.Mates.monoidalClosedDqc
#print axioms RelativeFM.Spaces.Mates.ihom_monoidalClosedDqc
#print axioms RelativeFM.Spaces.Mates.monoidalClosedDqcOfQcqs
#print axioms RelativeFM.Spaces.Mates.isMonoidal_of_whiskerRight
#print axioms RelativeFM.Spaces.Mates.adjQc
#print axioms RelativeFM.Spaces.Mates.isMonoidal_pullId_qc
#print axioms RelativeFM.Spaces.Mates.isMonoidal_pushId_qc
#print axioms RelativeFM.Spaces.Mates.isMonoidal_pushComp_qc
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData_isMonoidal
#print axioms RelativeFM.Spaces.Mates.tensorCommShift₂
#print axioms RelativeFM.Spaces.Mates.tensorCommShift₂_commShiftObj
#print axioms RelativeFM.Spaces.Mates.tensorCommShift₂_commShiftFlipObj
#print axioms RelativeFM.Spaces.Mates.tensorQcCompιIso
#print axioms RelativeFM.Spaces.Mates.tensorQcCommShift₂
#print axioms RelativeFM.Spaces.Mates.tensorQcCommShift₂_commShiftObj
#print axioms RelativeFM.Spaces.Mates.tensorQcCommShift₂_commShiftFlipObj
#print axioms RelativeFM.Spaces.Mates.closedDeltaCategory_dqc
#print axioms RelativeFM.Functor.CommShift₂.ofPostcompInt
#print axioms RelativeFM.Spaces.Mates.ιMonoidalDqc
#print axioms RelativeFM.Spaces.Mates.liftMonoidal
#print axioms RelativeFM.Spaces.Mates.liftMonoidal_μ_hom
#print axioms RelativeFM.Spaces.Mates.pullOplaxMonoidal
#print axioms RelativeFM.Spaces.Mates.pullMonoidal
#print axioms RelativeFM.Spaces.Mates.pullMonoidal_δ
#print axioms RelativeFM.Spaces.Mates.pullQcMonoidal
#print axioms RelativeFM.Spaces.Mates.pullQcMonoidal_δ_hom
-- Lank 2026c, Proposition 1.4 (GL26 Lemma 7.20 (1) ⟹ (3)): `Ls^*` essentially dense for `s`
-- separated étale (`Spaces/Mates/SplitUnit.lean`, `ClopenSplit.lean`,
-- `EssentiallyDense.lean`)
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_counit_app_of_isIso_theta_app
#print axioms RelativeFM.Spaces.Mates.isIso_map_unitPair
#print axioms RelativeFM.Spaces.Mates.isIso_map_unitPair'
#print axioms RelativeFM.Spaces.Mates.exists_section_unit_of_isIso_unitPair
#print axioms RelativeFM.Spaces.Mates.exists_retract_of_section
#print axioms RelativeFM.Spaces.Mates.essentiallyDense₀_of_retract
#print axioms RelativeFM.Spaces.Mates.isZero_of_isEmpty_points
#print axioms RelativeFM.Spaces.Mates.isZero_of_isZero_pull_pair
#print axioms RelativeFM.Spaces.Mates.isIso_of_isIso_pull_pair
#print axioms RelativeFM.Spaces.Mates.isIso_counit_app_of_mono
#print axioms RelativeFM.Spaces.Mates.isZero_pull_push_of_disjoint
#print axioms RelativeFM.Spaces.Mates.isIso_unitPair_of_clopen_pair
#print axioms RelativeFM.Spaces.Mates.exists_section_unit_of_clopen_pair
#print axioms RelativeFM.Spaces.Mates.nonempty_iso_biprod_of_isIso
#print axioms RelativeFM.Spaces.Mates.SepEtale.exists_complement
#print axioms RelativeFM.Spaces.Mates.SepEtale.exists_retract_pull_push
#print axioms RelativeFM.Spaces.Mates.SepEtale.exists_iso_biprod_pull_push
#print axioms RelativeFM.Spaces.Mates.essentialDensity
#print axioms RelativeFM.Spaces.Mates.essentiallyDense₀_pull
#print axioms RelativeFM.Spaces.Mates.isEtale_isSeparated_id

-- GL26 §8, derived reflexivity
#print axioms RelativeFM.Spaces.Reflexive.reflexMap_comp_doubleDualIsoOfIso
#print axioms RelativeFM.Spaces.Reflexive.isDerivedReflexive_iff_of_iso
#print axioms RelativeFM.Spaces.Reflexive.IsDerivedReflexive.nonempty_iso
#print axioms RelativeFM.Spaces.Reflexive.derivedTensorBraiding_hom
#print axioms RelativeFM.Spaces.Reflexive.transpose_sheafHomPullbackMap
#print axioms RelativeFM.Spaces.Reflexive.pull_map_reflexMap_comp
#print axioms RelativeFM.Spaces.Reflexive.isIso_pull_map_reflexMap_iff
#print axioms RelativeFM.Spaces.Reflexive.IsDerivedReflexive.pull
#print axioms RelativeFM.Spaces.Reflexive.isDerivedReflexive_of_pull
#print axioms RelativeFM.Spaces.Reflexive.tfae_isDerivedReflexive_pull
#print axioms RelativeFM.Spaces.Reflexive.tfae_isDerivedReflexive_nonempty_iso_pull
#print axioms RelativeFM.Spaces.Reflexive.bidualNu_eq_qcReflexMap
#print axioms RelativeFM.Spaces.Reflexive.qcReflexMap_comp
#print axioms RelativeFM.Spaces.Reflexive.isIso_qcReflexMap_iff
#print axioms RelativeFM.Spaces.Reflexive.dplusCoh_of_iso
#print axioms RelativeFM.Spaces.Reflexive.structureQcObj_mem_dplusCoh
#print axioms RelativeFM.Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek
#print axioms RelativeFM.Spaces.Reflexive.isDerivedReflexive_zero
#print axioms RelativeFM.Spaces.Reflexive.tfae_isDerivedReflexive_pull_hypotheses_satisfiable
open RelativeFM.Spaces.Reflexive in
#print axioms isIso_reflexMap_and_isDerivedReflexive_upperShriek_hypotheses_satisfiable
-- Perfect objects are dualizable (Stacks 0FPV); `Lf^*` symmetric monoidal (GL26 Lemma 2.13);
-- GL26 Proposition 5.12 for perfect `B`
#print axioms RelativeFM.Spaces.Mates.derivedTensorBraiding
#print axioms RelativeFM.Spaces.Mates.PullTensorBraidingInput
#print axioms RelativeFM.Spaces.Mates.TensorHomDiagonalPerfectInput
#print axioms RelativeFM.Spaces.Mates.liftBraided
#print axioms RelativeFM.Spaces.Mates.braiding_symmetricD
#print axioms RelativeFM.Spaces.Mates.pullBraided
#print axioms RelativeFM.Spaces.Mates.pullQcBraided
#print axioms RelativeFM.Spaces.Mates.pullQcBraided_toMonoidal
#print axioms RelativeFM.Spaces.Mates.exactPairingD
#print axioms RelativeFM.Spaces.Mates.exactPairingD_evaluation
#print axioms RelativeFM.Spaces.Mates.dualQc
#print axioms RelativeFM.Spaces.Mates.exactPairingDqc
#print axioms RelativeFM.Spaces.QuasiPerfectRest.projectionMapRight
#print axioms RelativeFM.Spaces.QuasiPerfectRest.projectionMapRight_naturality_left
#print axioms RelativeFM.Spaces.QuasiPerfectRest.projectionFormulaMap_eq
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_projectionFormulaMap
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparison
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparison_naturality
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonNatTrans
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_tensorComparison
#print axioms RelativeFM.Spaces.QuasiPerfectRest.homEquiv_symm_tensorComparison
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pullQcPushQcAdj_homEquiv_hom
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pullQcPushQcAdj_counit_app_hom
#print axioms RelativeFM.Spaces.QuasiPerfectRest.projectionMapRight_hom
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_projectionMapRight
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonQc
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonQcNatTrans
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonQcNatTrans_app
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_tensorComparisonQc_of_perf
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonQcIsoOfPerf
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_tensorComparisonQc_of_perf_nonVacuity
-- GL26 Lemma 9.1 (`Spaces/BaseChangeAdjoints/`)
#print axioms RelativeFM.BaseChangeMates.PullPushData.beta_vert_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_beta_vert_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_map_beta_app_of_vert_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_beta_app_congr
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_beta_app_of_cube
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_beta_app_of_vert_comp_of_reflects
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.upperTimesBeta
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.EtaleChartBaseChange
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.AffineBaseChange
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isQcqs_pullback
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.pullbackSp
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.pullbackSp.isPullback
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_of_isIso_pull_map
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_upperTimesBeta_app_of_etaleChartBaseChange
#print axioms
  RelativeFM.Spaces.BaseChangeAdjoints.isIso_upperTimesBeta_app_of_etaleChartBaseChange_of_iso
#print axioms RelativeFM.BaseChangeMates.PullPushData.pushEquivalence
#print axioms RelativeFM.BaseChangeMates.PullPushData.isEquivalence_push
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_beta_of_isIso
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_of_isPullback_of_isIso
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.etaleChartBaseChange_of_isIso
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.affineBaseChange_of_isIso
#print axioms
  RelativeFM.Spaces.BaseChangeAdjoints.isIso_upperTimesBeta_app_of_etaleChartBaseChange_nonVacuity
-- GL26 Lemma 9.2, the morphism `θ_E` (`Spaces/BaseChangeAdjoints/RelativeDual.lean`)
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.pullStructureQcIso
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.betaStructure
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.relativeDualBaseChange
-- GL26 Proposition 9.3, Lemma 9.5, Proposition 9.6, factorized
-- (`BaseChangeAdjoints/Transform.lean`)
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.transform
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.transformAdj
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.transformAdjOfIso
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.transformLeftAdjOfIso
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.transformLeftAdjOfPushTensorAdj
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.transformLeftAdj
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.baseChangeTransformAdjOfIsIso
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.baseChangeTransformLeftAdjOfPushTensorAdj
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.baseChangeTransformLeftAdjOfIsIso
-- GL26 Corollary 9.4 (statement, `BaseChangeAdjoints/Corollary94.lean`)
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.RightAdjointPreservesDbCohStatement
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.RightAdjointKernelBoundedPseudoCoherentStatement
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.dbCoh_le_dqc
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isQcqsHom_fst
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isQcqsHom_snd
#print axioms
  RelativeFM.Spaces.BaseChangeAdjoints.rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel

-- GL26 Lemma 10.9 (`DescentAscent/Generation.lean`, `DescentAscent/Lemma109.lean`)
#print axioms RelativeFM.Spaces.DescentAscent.fullyFaithfulOn_iff_of_iso
#print axioms RelativeFM.Spaces.DescentAscent.isEquivalenceOn_iff_of_iso
#print axioms RelativeFM.Spaces.DescentAscent.isIso_of_bijective_postcomp
#print axioms RelativeFM.Spaces.DescentAscent.isIso_unit_app_of_fullyFaithfulOn
#print axioms RelativeFM.Spaces.DescentAscent.isIso_unit_of_generator
#print axioms RelativeFM.Spaces.DescentAscent.isIso_counit_of_generator
#print axioms RelativeFM.Spaces.DescentAscent.preservesCoproducts_of_compact
#print axioms RelativeFM.Spaces.DescentAscent.fullyFaithful_tfae
#print axioms RelativeFM.Spaces.DescentAscent.isEquivalence_tfae
#print axioms RelativeFM.Spaces.DescentAscent.FFOrEquivOnDqcDbCohPerfTFAEStatement
#print axioms RelativeFM.Spaces.DescentAscent.perf_le_dbCoh
#print axioms RelativeFM.Spaces.DescentAscent.sumCompactObjects_eq
#print axioms RelativeFM.Spaces.DescentAscent.isCompactAb_and_isPaperGenerator
#print axioms RelativeFM.Spaces.DescentAscent.exists_compactGenerator
#print axioms RelativeFM.Spaces.DescentAscent.transformDqcIso
#print axioms RelativeFM.Spaces.DescentAscent.transform_isCompactAb
#print axioms RelativeFM.Spaces.DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_generator
#print axioms RelativeFM.Spaces.DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_core
#print axioms RelativeFM.Spaces.DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_fullyFaithful
#print axioms RelativeFM.Spaces.DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_of_rightAdjoint_dbCoh
#print axioms RelativeFM.Spaces.DescentAscent.isIso_of_bijective_postcomp_of_detects
#print axioms RelativeFM.Spaces.DescentAscent.isEquivalence_of_isEquivalenceOn
-- GL26 Propositions 10.5 and 10.12 (`DescentAscent/Ascent.lean`,
-- `DescentAscent/Proposition1012.lean`)
#print axioms RelativeFM.Spaces.DescentAscent.app_comp_map_eq
#print axioms RelativeFM.Spaces.DescentAscent.bijective_map_of_mates
#print axioms RelativeFM.Spaces.DescentAscent.isIso_mateEquiv_symm_of_isIso
#print axioms RelativeFM.Spaces.DescentAscent.essImage_isStableUnderShift
#print axioms RelativeFM.Spaces.DescentAscent.isZero_of_forall_essImage
#print axioms RelativeFM.Spaces.DescentAscent.fullyFaithful_of_mates
#print axioms RelativeFM.Spaces.DescentAscent.isEquivalence_of_mates
#print axioms RelativeFM.Spaces.DescentAscent.setupCube
#print axioms RelativeFM.Spaces.DescentAscent.swapCube
#print axioms RelativeFM.Spaces.DescentAscent.isIso_mateEquiv_symm_alphaQc
#print axioms RelativeFM.Spaces.DescentAscent.pushQcqs_setupCube
#print axioms RelativeFM.Spaces.DescentAscent.pushQcqs_swapCube_setupCube
#print axioms RelativeFM.Spaces.DescentAscent.isFlat_setupCube_f'₁
#print axioms RelativeFM.Spaces.DescentAscent.isFlat_setupCube_f'₂
#print axioms RelativeFM.Spaces.DescentAscent.isQuasiCompact_setupCube_t'
#print axioms RelativeFM.Spaces.DescentAscent.isQuasiSeparated_setupCube_t'
#print axioms RelativeFM.Spaces.DescentAscent.isIso_alphaQc_betaQc_and_mateEquiv_eq_of_setup
#print axioms RelativeFM.Spaces.DescentAscent.isIso_leftMate_alphaQc_rightAdjointKernel
#print axioms RelativeFM.Spaces.DescentAscent.AscentDbCohQuasiAffineStatement
#print axioms RelativeFM.Spaces.DescentAscent.ascent_dqc
#print axioms RelativeFM.Spaces.DescentAscent.ascent_dbCoh_quasiAffine_core
#print axioms RelativeFM.Spaces.DescentAscent.ascent_dbCoh_quasiAffine_fullyFaithful
#print axioms RelativeFM.Spaces.DescentAscent.ascent_dbCoh_quasiAffine_of_rightAdjoint_dbCoh
#print axioms RelativeFM.Spaces.DescentAscent.phiQcIso
#print axioms RelativeFM.Spaces.DescentAscent.phiTQcIso
#print axioms RelativeFM.Spaces.DescentAscent.swapPhiQcIso
#print axioms RelativeFM.Spaces.DescentAscent.swapPhiTQcIso
#print axioms RelativeFM.Spaces.DescentAscent.isIso_map_unit_iff_of_mates
#print axioms RelativeFM.Spaces.DescentAscent.isIso_map_counit_iff_of_mates
#print axioms RelativeFM.Spaces.DescentAscent.isIso_map_unit_ofNatIso_iff
#print axioms RelativeFM.Spaces.DescentAscent.isIso_unit_ofNatIso_iff
#print axioms RelativeFM.Spaces.DescentAscent.isIso_map_counit_ofNatIso_iff
#print axioms RelativeFM.Spaces.DescentAscent.isIso_counit_ofNatIso_iff
#print axioms RelativeFM.Spaces.DescentAscent.descentKernel
#print axioms RelativeFM.Spaces.DescentAscent.descentAdj
#print axioms RelativeFM.Spaces.DescentAscent.descentAdj'
#print axioms RelativeFM.Spaces.DescentAscent.fibreTransformDqcIso
#print axioms RelativeFM.Spaces.DescentAscent.eq_ff_descent
#print axioms RelativeFM.Spaces.DescentAscent.DescentDbCohQuasiAffineFaithfullyFlatStatement
#print axioms RelativeFM.Spaces.DescentAscent.descent_dqc
#print axioms RelativeFM.Spaces.DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat_core
#print axioms RelativeFM.Spaces.DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat_fullyFaithful
#print axioms
  RelativeFM.Spaces.DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat_of_rightAdjoint_dbCoh
#print axioms RelativeFM.Spaces.DescentAscent.fFOrEquivOn_dbCoh_iff_forall_quasiAffine_fullyFaithful
#print axioms
  RelativeFM.Spaces.DescentAscent.fFOrEquivOn_dbCoh_iff_forall_quasiAffine_of_rightAdjoint_dbCoh
#print axioms RelativeFM.Spaces.DescentAscent.fullyFaithfulOn_of_isIso_unit_app
#print axioms RelativeFM.Spaces.DescentAscent.isIso_of_isIso_pull_closedPt
#print axioms RelativeFM.Spaces.DescentAscent.DescentDbCohClosedFibresStatement
#print axioms RelativeFM.Spaces.DescentAscent.descent_dbCoh_closedFibres_core
#print axioms RelativeFM.Spaces.DescentAscent.descent_dbCoh_closedFibres
#print axioms RelativeFM.Spaces.DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_representative
#print axioms RelativeFM.Spaces.DescentAscent.tfae_descentAscent_of_rightAdjoint_dbCoh
#print axioms RelativeFM.Spaces.DescentAscent.tfae_descentAscent_closedFibres_of_rightAdjoint_dbCoh

-- Closed points and field-valued points (`Spaces/Points/ClosedPoints.lean`)
#print axioms RelativeFM.Spaces.Points.exists_isClosedPt_of_isClosed
#print axioms RelativeFM.Spaces.Points.ClosedPointFiniteTypeStatement
#print axioms RelativeFM.Spaces.Points.isQuasiAffineHom_of_isAffineHom
#print axioms RelativeFM.Spaces.Points.Representative.isQuasiAffineHom_hom

-- Stacks 07UB for `D^+_coh`, `D^b_coh` (piece P1 of GL26 Lemma 5.15; `Spaces/Coherence/`)
#print axioms RelativeFM.Spaces.Coherence.CoherentPullbackInput
#print axioms RelativeFM.Spaces.Coherence.CoherentEtaleChartInput
#print axioms RelativeFM.Spaces.Coherence.isZero_homology_pull_of_isFlat
#print axioms RelativeFM.Spaces.Coherence.coh_homology_pull_of_isFlat
#print axioms RelativeFM.Spaces.Coherence.dplusCoh_pull_of_isFlat
#print axioms RelativeFM.Spaces.Coherence.dbCohH_pull_of_isFlat
#print axioms RelativeFM.Spaces.Coherence.isZero_homology_of_pull_chart
#print axioms RelativeFM.Spaces.Coherence.coh_homology_of_pull_chart
#print axioms RelativeFM.Spaces.Coherence.dplusCoh_of_pull_chart
#print axioms RelativeFM.Spaces.Coherence.dbCohH_of_pull_chart
#print axioms RelativeFM.Spaces.Coherence.dbCohH_of_isZero
#print axioms RelativeFM.Spaces.Coherence.dplusCoh_of_isZero
#print axioms RelativeFM.Spaces.Coherence.hasEtaleLocalProperty_baseSpace

-- GL26 §9: Lemma 9.2 statement, Propositions 9.3, 9.6 from it
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isNoethSepFpHom_of_isProperHom
open RelativeFM.Spaces.BaseChangeAdjoints in
#print axioms rightAdjointKernelBoundedPseudoCoherentStatement_of_upperShriekCoherent
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.dbCoh_qcHom_upperTimes_structure
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.nonempty_adjunction_of_isos
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.exists_adjunction_rightAdjointKernel
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.rightAdjointKernel_baseChange
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.exists_adjunction_leftAdjointKernel
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.leftAdjointKernel_baseChange
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.rightAdjointPreservesDbCoh_of_upperShriekCoherent
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.baseChangeTransformAdjOfRelativeDualBaseChange
#print axioms
  RelativeFM.Spaces.BaseChangeAdjoints.baseChangeTransformLeftAdjOfRelativeDualBaseChange
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_relativeDualBaseChange_nonVacuity
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_of_whiskerRight_comp_eq
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.map_rightAdjointLaxMonoidal_μ_comp_counit
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.map_rightAdjointLaxMonoidal_ε_comp_counit
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_mateEquiv
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_conjugateEquiv
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.app_unit_comp_η_of_δ
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_of_δ
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.pushPairing_eq_μ
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.bijective_whiskerRight_comp_iso
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.bijective_whiskerRight_whiskerLeft_comp
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_map_of_evaluation
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.map_contraction_comp
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.twistEvaluation_map
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_map_whiskerRight_of_isIso_map
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.mateEquiv_inv_trace
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_map_of_mates
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_moduleCompIso_hom
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.pullComp_hom_eq
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_pullComp_hom
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_pullComp_qc
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_eqToHom_pullQc
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_lam_qc
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_theta_qc
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.pullMonoidal_μ
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.homEquiv_symm_qcHomPullbackMap
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.homEquiv_symm_relativeDualBaseChange
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.adj_eq_pullQcPushQcAdj
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_projectionFormulaMap_dqcPullPushData
#print axioms
  RelativeFM.Spaces.BaseChangeAdjoints.isIso_pushQc_map_whiskerRight_relativeDualBaseChange
#print axioms
  RelativeFM.Spaces.BaseChangeAdjoints.isIso_relativeDualBaseChange_of_pullbackCompactGenerator
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.PullbackCompactGeneratorStatement
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isCompactGeneratorQc_pullQc
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.bijective_map_evaluation
#print axioms RelativeFM.Spaces.Elliptic.structureUnit_baseChange
#print axioms RelativeFM.Spaces.Elliptic.nonempty_pull_structureCone_iso
#print axioms RelativeFM.Spaces.Elliptic.diagIdealTriangle_distinguished
#print axioms RelativeFM.Spaces.Elliptic.isPullback_diagonal_cubeMap
#print axioms RelativeFM.Spaces.Elliptic.torIndependent_diagonal_cubeMap
#print axioms RelativeFM.Spaces.Elliptic.nonempty_baseChangeKernel_diagCone_iso
#print axioms RelativeFM.Spaces.Elliptic.nonempty_baseChangeKernel_diagIdeal_iso
#print axioms RelativeFM.Spaces.Dbcoh.dbqc_obj₃
#print axioms RelativeFM.Spaces.Elliptic.isAffineHom_diagonal
#print axioms RelativeFM.Spaces.Elliptic.dqc_diagCone
#print axioms RelativeFM.Spaces.Elliptic.isRelativelyPerfect_diagCone
#print axioms RelativeFM.Spaces.Elliptic.isRelativelyPerfect_fst_snd_diagCone
#print axioms RelativeFM.Spaces.Elliptic.IsEllipticFibration
#print axioms RelativeFM.Spaces.Statements.EllipticFibrationAutoequivalenceStatement
#print axioms RelativeFM.Spaces.Elliptic.isEmpty_points_of_isEmpty
#print axioms RelativeFM.Spaces.Elliptic.isEllipticFibration_id_of_isEmpty
#print axioms RelativeFM.Spaces.Elliptic.nonempty_baseChangeKernel_diagIdeal_iso_nonVacuity
#print axioms RelativeFM.Spaces.Elliptic.nonempty_shift_obj₃_iso_single_kernel
#print axioms RelativeFM.Spaces.Elliptic.isClosedImmersion_diagonal
#print axioms RelativeFM.Spaces.Elliptic.isProperHom_diagonal
#print axioms RelativeFM.Spaces.Elliptic.dbCoh_structureObj
#print axioms RelativeFM.Spaces.Dbcoh.dbCoh_obj₃
#print axioms RelativeFM.Spaces.Dbcoh.dbqc_shift
#print axioms RelativeFM.Spaces.Dbcoh.dbCoh_shift
#print axioms RelativeFM.Spaces.Dbcoh.isTriangulated_dbCoh
#print axioms RelativeFM.Spaces.Elliptic.dbCoh_diagCone
#print axioms RelativeFM.Spaces.Elliptic.dbCoh_diagIdeal
#print axioms RelativeFM.Spaces.Elliptic.geometricallyConnected_of_geometricallyIrreducible
#print axioms RelativeFM.Spaces.Elliptic.IsGenusOneCurve.isIso_globalSections
#print axioms RelativeFM.Spaces.Elliptic.IsGenusOneCurve.isIntegral
#print axioms RelativeFM.Spaces.Elliptic.isProper_of_isPullback
#print axioms RelativeFM.Spaces.Elliptic.IsGenusOneCurve.of_isPullback
#print axioms RelativeFM.Spaces.Elliptic.isGorensteinLocalRing_stalk_baseChange
#print axioms RelativeFM.Spaces.Elliptic.isProper_yoneda_map_iff
#print axioms RelativeFM.Spaces.Elliptic.isProper_of_fibre
#print axioms RelativeFM.Spaces.Elliptic.IsEllipticFibration.exists_fibre
#print axioms RelativeFM.Spaces.Elliptic.homStructureObjAddEquiv
#print axioms RelativeFM.Spaces.Elliptic.isGorenstein_of_fibre
#print axioms RelativeFM.Spaces.Elliptic.endUnitSection_comp
#print axioms RelativeFM.Spaces.Elliptic.isIso_endUnit_of_ne_zero
#print axioms RelativeFM.Spaces.Elliptic.not_isZero_unit
#print axioms RelativeFM.Spaces.Elliptic.isIso_of_ne_zero
#print axioms RelativeFM.Spaces.Elliptic.not_isZero_structureObj
#print axioms RelativeFM.Spaces.Elliptic.endUnitSection_smulHom
#print axioms RelativeFM.Spaces.Elliptic.mapDerivedCategory_id_app_single
#print axioms RelativeFM.Spaces.Elliptic.centralNatTrans_app_structureObj
#print axioms RelativeFM.Spaces.Elliptic.comp_eq_comp_shift
#print axioms RelativeFM.Spaces.Elliptic.exists_eq_comp_shift_of_exists_eq_comp
#print axioms RelativeFM.Spaces.Elliptic.globalFunctionsIsField_of_isIso
#print axioms RelativeFM.Spaces.Elliptic.exists_eq_transpose_comp
#print axioms RelativeFM.Spaces.Elliptic.eq_id_of_transpose_comp
#print axioms RelativeFM.Spaces.Elliptic.exists_iso_map_comp_eq
#print axioms RelativeFM.Spaces.Elliptic.epi_structureMap
#print axioms RelativeFM.Spaces.Elliptic.exists_structureUnit_eq
#print axioms RelativeFM.Spaces.Elliptic.nonempty_shift_structureCone_iso
#print axioms RelativeFM.Spaces.Elliptic.nonempty_diagIdeal_iso
#print axioms RelativeFM.Spaces.Elliptic.isRelativelyPerfect_of_iso
#print axioms RelativeFM.Spaces.Elliptic.isRelativelyPerfect_fst_snd_idealSheaf
#print axioms RelativeFM.Spaces.Elliptic.nonempty_baseChangeKernel_idealSheaf_iso
#print axioms RelativeFM.Spaces.Elliptic.isEquivalenceOn_transformOver_idealSheaf_of_diagIdeal
#print axioms RelativeFM.Spaces.Elliptic.conj_map_eq
#print axioms RelativeFM.Spaces.Elliptic.map_comp_hom_eq
#print axioms RelativeFM.Spaces.Elliptic.conj_eq_of_comp_transpose
#print axioms RelativeFM.Spaces.Elliptic.conj_pull_single_map
#print axioms RelativeFM.Spaces.Elliptic.structureEndPullbackStatement_of
#print axioms RelativeFM.Spaces.Elliptic.homExtIsoClass_naturality
#print axioms RelativeFM.Spaces.Elliptic.homStructureObjAddEquiv_naturality
#print axioms RelativeFM.Spaces.Elliptic.rightDerivedCompIso_inv_map_smul_id
#print axioms RelativeFM.Spaces.Elliptic.structureExtOneAddEquiv_smulHom_comp
#print axioms RelativeFM.Spaces.Locus.isTorIndependentSquare_representativeCube
#print axioms RelativeFM.Spaces.Locus.isTorIndependentSquare_residueCube
#print axioms RelativeFM.Spaces.Locus.residueRepresentative
#print axioms RelativeFM.Spaces.Locus.residueRepresentative_represents
#print axioms RelativeFM.Spaces.Locus.mono_fieldMorphism_residueRepresentative
#print axioms RelativeFM.Spaces.Elliptic.isRelativelyPerfect_shift
#print axioms RelativeFM.Spaces.Elliptic.IsEllipticFibration.descentAscent_hypotheses_diagIdeal
#print axioms RelativeFM.Spaces.Elliptic.Representative.extend_point
#print axioms RelativeFM.Spaces.Elliptic.Representative.extend_represents
#print axioms RelativeFM.Spaces.Elliptic.Representative.algClosure_point
#print axioms RelativeFM.Spaces.Elliptic.DerivedSplitting.isSumOfShifts_of_isGE_of_isLE
#print axioms RelativeFM.Spaces.Elliptic.DerivedSplitting.exists_isColimit_cofan_shift
#print axioms RelativeFM.Spaces.Elliptic.homStructureObj_shift_eq_zero
#print axioms RelativeFM.Spaces.Elliptic.exists_isColimit_cofan_of_dbCoh
#print axioms RelativeFM.Spaces.Elliptic.fieldPointCoherentFree_of_isZero
#print axioms RelativeFM.Spaces.Elliptic.fieldPointExt_of
#print axioms RelativeFM.Spaces.Elliptic.fieldPointSplit_of
-- GL26 Remark 2.6 (`Spaces/Equivalences/`), and its statement
#print axioms RelativeFM.Spaces.Statements.IsEquivalenceOnTFAEStatement
#print axioms RelativeFM.Spaces.Equivalences.isEquivalenceOn_inf
#print axioms RelativeFM.Spaces.Equivalences.forall_shift_hom_eq_zero_iff
#print axioms RelativeFM.Spaces.Equivalences.forall_shift_hom_eq_zero_iff_of_fullyFaithful
#print axioms RelativeFM.Spaces.Equivalences.homBoundedBelow
#print axioms RelativeFM.Spaces.Equivalences.homologicallyFinite
#print axioms RelativeFM.Spaces.Equivalences.homBoundedBelow_iff
#print axioms RelativeFM.Spaces.Equivalences.homologicallyFinite_iff
#print axioms RelativeFM.Spaces.Equivalences.isEquivalenceOn_homBoundedBelow
#print axioms RelativeFM.Spaces.Equivalences.isEquivalenceOn_homologicallyFinite
#print axioms RelativeFM.Spaces.Equivalences.isEquivalenceOn_perf_of_isEquivalence
#print axioms RelativeFM.Spaces.Equivalences.isLeftAdjoint_of_preservesCoproducts
#print axioms RelativeFM.Spaces.Equivalences.isEquivalence_of_isEquivalenceOn_perf_of_adjunction
#print axioms RelativeFM.Spaces.Equivalences.isEquivalence_of_isEquivalenceOn_perf
#print axioms RelativeFM.Spaces.Equivalences.dminusCoh_of_iso
#print axioms RelativeFM.Spaces.Equivalences.dminusCoh_shift
#print axioms RelativeFM.Spaces.Equivalences.dbCoh_iff_dminusCoh_and_isGE
#print axioms RelativeFM.Spaces.Equivalences.homBoundedBelow_dminusCoh_iff
#print axioms RelativeFM.Spaces.Equivalences.isEquivalenceOn_dbCoh_of_dminusCoh
#print axioms RelativeFM.Spaces.Equivalences.genAisle
#print axioms RelativeFM.Spaces.Equivalences.approximable
#print axioms RelativeFM.Spaces.Equivalences.genAisle_of_isLE
#print axioms RelativeFM.Spaces.Equivalences.isLE_of_genAisle
#print axioms RelativeFM.Spaces.Equivalences.approximable_iff_minusC
#print axioms RelativeFM.Spaces.Equivalences.genCoaisle_map_iff
#print axioms RelativeFM.Spaces.Equivalences.genAisle_map_iff
#print axioms RelativeFM.Spaces.Equivalences.approximable_map_iff
#print axioms RelativeFM.Spaces.Equivalences.approximable_iff_isPseudoCoherent_univ
#print axioms RelativeFM.Spaces.Equivalences.approximable_iff_isPseudoCoherent
#print axioms RelativeFM.Spaces.Equivalences.isCompactObject_map_iff
#print axioms RelativeFM.Spaces.Equivalences.isCompactGeneratorQc_map
#print axioms RelativeFM.Spaces.Equivalences.dminusCoh_iff_isPseudoCoherent
#print axioms RelativeFM.Spaces.Equivalences.isEquivalenceOn_dminusCoh_of_isEquivalence
#print axioms RelativeFM.Spaces.Equivalences.FieldDualStatement
#print axioms RelativeFM.Spaces.Equivalences.homologicallyFinite_of_perf
#print axioms RelativeFM.Spaces.Equivalences.perf_of_homologicallyFinite
#print axioms RelativeFM.Spaces.Equivalences.isEquivalenceOn_perf_of_dbCoh
#print axioms RelativeFM.Spaces.Equivalences.isEquivalenceOn_tfae
#print axioms RelativeFM.Spaces.Equivalences.isRelPerfOver_of_isEquivalenceOn
#print axioms RelativeFM.Spaces.Equivalences.homBoundedBelow_of_isZero
#print axioms RelativeFM.Spaces.Equivalences.homologicallyFinite_of_isZero
#print axioms RelativeFM.Spaces.Equivalences.genAisle_of_isZero
#print axioms RelativeFM.Spaces.Equivalences.approximable_of_mem
#print axioms RelativeFM.Spaces.Equivalences.nonVacuity_fieldDual
#print axioms RelativeFM.Spaces.Equivalences.nonVacuity_isEquivalenceOn_tfae

-- GL26 Definition C.3 (`Spaces/Kernels/Induced.lean`)
#print axioms RelativeFM.Spaces.Kernels.spanTransformMap
#print axioms RelativeFM.Spaces.Kernels.transformOverMap
#print axioms RelativeFM.Spaces.Kernels.transformOverMap_comp
#print axioms RelativeFM.Spaces.Kernels.IsInducedByKernelMorphism
#print axioms RelativeFM.Spaces.Kernels.spanTransform_commShift
#print axioms RelativeFM.Spaces.Kernels.transformOver_commShift
#print axioms RelativeFM.Spaces.Kernels.spanTransformMap_commShift
#print axioms RelativeFM.Spaces.Kernels.transformOverMap_commShift
#print axioms RelativeFM.Spaces.Kernels.transformOverQc_commShift
#print axioms RelativeFM.Spaces.Kernels.transformOverMapQc
#print axioms RelativeFM.Spaces.Kernels.transformOverMapQc_app_hom
#print axioms RelativeFM.Spaces.Kernels.commShift_transformOverMapQc
#print axioms RelativeFM.Spaces.Elliptic.baseChange_comp_diagEval
#print axioms RelativeFM.Spaces.Elliptic.exists_counit_lift
#print axioms RelativeFM.Spaces.Elliptic.adjunctionEvaluationData
#print axioms RelativeFM.Spaces.Elliptic.existsUnique_desc_of_isColimit
#print axioms RelativeFM.Spaces.Elliptic.finite_of_adjunction
#print axioms RelativeFM.Spaces.Elliptic.bounded_of_adjunction
#print axioms RelativeFM.Spaces.Elliptic.pull_structureUnit_counit
#print axioms RelativeFM.Spaces.Elliptic.structureUnit_projectionFormulaMap
#print axioms RelativeFM.Spaces.Elliptic.structureEval_eq
#print axioms RelativeFM.Spaces.Elliptic.homEquiv_symm_structureBaseChange
#print axioms RelativeFM.Spaces.Elliptic.exists_structureCounitLift
#print axioms RelativeFM.Spaces.Elliptic.kernelFunctorMap_commShift
#print axioms RelativeFM.Spaces.Elliptic.spanTransformShiftIso
#print axioms RelativeFM.Spaces.Elliptic.spanTransform_distinguished
#print axioms RelativeFM.Spaces.Elliptic.res_distinguished
#print axioms RelativeFM.Spaces.Elliptic.isEquivalence_resFunctor_of_twist
#print axioms RelativeFM.Spaces.Elliptic.map_pullPushDbAdj_counit_app
#print axioms RelativeFM.Spaces.Elliptic.hom_structureShiftDb_eq_zero
#print axioms RelativeFM.Spaces.Elliptic.exists_indHom_structureShiftDb
#print axioms RelativeFM.Spaces.Elliptic.exists_isColimit_pushDb
#print axioms RelativeFM.Spaces.Elliptic.isSphericalFamily_structureShiftDb
#print axioms RelativeFM.Spaces.Elliptic.isEquivalence_resFunctor_diagCone
#print axioms RelativeFM.Spaces.Elliptic.isLeftAdjoint_resFunctor_transformOver
#print axioms RelativeFM.Spaces.Elliptic.isEquivalenceOn_transformOver_shift
#print axioms RelativeFM.Spaces.Elliptic.isEquivalenceOn_transformOver_of_iso
#print axioms RelativeFM.Spaces.Elliptic.isEquivalenceOn_transform_diagCone_of
#print axioms RelativeFM.Spaces.Elliptic.isEquivalenceOn_transform_diagCone_of_iso
#print axioms RelativeFM.Spaces.Elliptic.sphericalFibreTwist_of
open RelativeFM.Spaces.Elliptic in
#print axioms isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre
#print axioms RelativeFM.Spaces.Elliptic.isSphericalFibre_schemeSpaceMap
#print axioms RelativeFM.Spaces.Elliptic.ellipticFibreStatement_of

-- GL26 Lemma-Definition 7.13: θ_□ is AxiomMath's base change map (Stacks 07A7), on D(𝒪) and on D_qc
#print axioms RelativeFM.Spaces.BaseChange.twoSquare_eq_smallEtaleDerivedBaseChangeSquare
#print axioms RelativeFM.Spaces.BaseChange.baseChangeMap_eq_smallEtaleDerivedModuleBaseChangeMap
#print axioms RelativeFM.Spaces.BaseChange.theta_eq_twoSquare
#print axioms RelativeFM.Spaces.BaseChange.theta_eq_smallEtaleDerivedBaseChangeSquare
#print axioms RelativeFM.Spaces.BaseChange.theta_app_eq_smallEtaleDerivedModuleBaseChangeMap
#print axioms RelativeFM.Spaces.BaseChange.PullPseudofunctor.Restriction.thetaLift
#print axioms RelativeFM.Spaces.BaseChange.PullPseudofunctor.Restriction.thetaLift_app_hom
#print axioms RelativeFM.Spaces.BaseChange.PullPseudofunctor.Restriction.theta_eq_thetaLift
#print axioms RelativeFM.Spaces.BaseChange.PullPseudofunctor.Restriction.theta_eq_of_app
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData_theta_eq_thetaLift
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData_theta_app_hom
#print axioms RelativeFM.Spaces.Mates.dqcBaseChange
#print axioms RelativeFM.Spaces.Mates.dqcBaseChange_app_hom
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData_theta_eq_dqcBaseChange
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData_theta_eq_dqcBaseChange_of_isPullback
#print axioms RelativeFM.Spaces.Mates.dqcPullPushData_theta_app_hom_eq_baseChangeMap
-- GL26 Proposition 5.12, naturality in `G`
#print axioms RelativeFM.Spaces.QuasiPerfectRest.internalHomStrength_naturality_right
#print axioms RelativeFM.Spaces.QuasiPerfectRest.comparison_naturality_right
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparison_naturality_left
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonQc_naturality_left
