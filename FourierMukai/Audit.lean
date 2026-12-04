/-
Copyright (c) 2026 Relative Fourier--Mukai formalization project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai
import WeakApprox.Theorem11PaperNonVacuity
import WeakApprox.SmallModel
import WeakApprox.SumUniversePreferred

/-!
# Axiom audit

Run `lean FourierMukai/Audit.lean` to print the axioms of the headline declarations.
None depends on `sorryAx`: the tree has no `sorry`.
-/

open RelativeFM

-- Proved (no `sorryAx` expected):
#print axioms RelativeFM.Trinatural.isIso_app_shift
#print axioms RelativeFM.Trinatural.isIso_app_zero
#print axioms RelativeFM.Trinatural.isIso_app_of_distinguished
#print axioms RelativeFM.Trinatural.isoLocus_isTriangulated
#print axioms RelativeFM.Trinatural.isoLocus_isClosedUnderIsomorphisms
-- Audit: the Type-valued `IsCompact` is uninhabited (`Prelim/CompactnessAudit.lean`):
#print axioms RelativeFM.not_isCompact_of_hasZeroObject
-- Non-vacuity of the additive compactness used by Lemmas 2.4 and 2.5:
#print axioms RelativeFM.isCompactAb_zero
#print axioms RelativeFM.smallRingObject_isCompactAb_and_isPaperGenerator
#print axioms RelativeFM.singlyCompactlyGenerated_smallRingObject
-- Stacks 09SN consequence (`Prelim/Stacks09SN.lean`):
#print axioms RelativeFM.StacksInterface.isZero_of_rightOrthogonal_ofObj_punit_iff
#print axioms RelativeFM.StacksInterface.isLocalizingGenerator_of_tag09SN
-- Lemma 2.4 (`lem:localizing_iff_cpt_gen`), `Prelim/Lemma24.lean`:
#print axioms RelativeFM.ObjectProperty.isLocalizingGenerator_iff_localizingClosure_eq_top
#print axioms RelativeFM.isPaperGenerator_of_isLocalizingGenerator
#print axioms RelativeFM.isLocalizingGenerator_of_isPaperGenerator_of_tag09SN
#print axioms RelativeFM.isPaperGenerator_iff_localizingClosure_eq_top
#print axioms RelativeFM.singlyCompactlyGenerated_iff
#print axioms RelativeFM.isEquivalence_iff_compactRestriction_isEquivalence_of_tag09SN
-- Neeman 1996, Theorem 5.1 (both directions), `Prelim/Neeman51.lean` (used by GL26 Lemma 5.11):
#print axioms RelativeFM.ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero
#print axioms RelativeFM.sumUniverse_isCompactAb_shift
#print axioms RelativeFM.Adjunction.bijective_postcomp_sigmaComparison
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_of_detects
#print axioms RelativeFM.Adjunction.left_adjoint_additive_of_pretriangulated
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_of_isCompactAb
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_iff
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_iff_of_singlyCompactlyGenerated
#print axioms RelativeFM.Trinatural.id
#print axioms RelativeFM.Trinatural.comp
#print axioms RelativeFM.isIso_app_of_retract
#print axioms RelativeFM.Trinatural.isoLocus_isStableUnderRetracts
#print axioms RelativeFM.Trinatural.isIso_of_isClassicalGenerator
#print axioms RelativeFM.isIso_app_coproduct
#print axioms RelativeFM.Trinatural.isIso_app_coprod
#print axioms RelativeFM.mate_eq_mateEquiv
#print axioms RelativeFM.isIso_mate_iff
#print axioms RelativeFM.Adjunction.twist
#print axioms RelativeFM.Bicategorical.twist
#print axioms RelativeFM.unitsComparisonIso_spec
#print axioms RelativeFM.Adjunction.existsUnique_twist_eq
#print axioms RelativeFM.representablyFullyFaithful_iff
#print axioms RelativeFM.adjunction_isEquivalence_tfae
-- GL26 Definition 7.7 and Lemma 7.8, the double categories of adjunctions and the mate
-- isomorphism (`Prelim/MatesDouble.lean`):
#print axioms RelativeFM.lAdj
#print axioms RelativeFM.rAdj
#print axioms RelativeFM.lAdjIsoRAdj
#print axioms RelativeFM.mateEquiv_sqHComp
#print axioms RelativeFM.mateEquiv_sqVComp
#print axioms RelativeFM.lAdjIsoRAdjCat
-- GL26 §7.2, Lemmas 7.12, 7.13, 7.15, 7.17 (`Prelim/BaseChangeMates.lean`):
#print axioms RelativeFM.BaseChangeMates.PullPushData.conjugateEquiv_lam
#print axioms RelativeFM.BaseChangeMates.PullPushData.thetaLeftMate_eq_theta
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_of_isIso_xi
#print axioms RelativeFM.BaseChangeMates.PullPushData.betaLeftMate_eq_beta
#print axioms RelativeFM.BaseChangeMates.PullPushData.rho_vert_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.theta_vert_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.xi_vert_comp
#print axioms RelativeFM.BaseChangeMates.constPullPushData
#print axioms RelativeFM.BaseChangeMates.constPullPushData_isIso_theta
-- GL26 Lemmas 6.11, 10.1, 10.2 in the cube of Setup 2.20 (`Scheme/FMCube.lean`):
#print axioms RelativeFM.FMCube.nonempty_alphaIso
#print axioms RelativeFM.FMCube.nonempty_betaIso
#print axioms RelativeFM.FMCube.mateEquiv_alpha_eq_beta
#print axioms RelativeFM.FMCube.mateEquiv_symm_beta_eq_alpha
#print axioms RelativeFM.FMCube.mateEquiv_alphaIso_hom_eq_betaIso_hom
#print axioms RelativeFM.FMCube.constFMCube_flatBaseChangeLeft
#print axioms RelativeFM.FMCube.constFMCube_flatBaseChangeRight
#print axioms RelativeFM.FMCube.constFMCube_projectionFormula
#print axioms RelativeFM.mates_hom_square
#print axioms RelativeFM.mates_hom_square_eq_mate
#print axioms RelativeFM.mate_eq_tfae
#print axioms RelativeFM.unit_isMate
#print axioms RelativeFM.counit_isMate
#print axioms RelativeFM.mateEquiv_trans_mateEquiv
#print axioms RelativeFM.conjugateEquiv_comp_of_eq
#print axioms RelativeFM.Trinatural.isIso_iff_of_precomp_essentiallyDense₀
#print axioms RelativeFM.Trinatural.isIso_iff_of_precomp_isEssentiallyDense
#print axioms RelativeFM.isEssentiallyDense_iff_essentiallyDense₀
#print axioms RelativeFM.isEssentiallyDense_id
#print axioms RelativeFM.isEquivalence_iff_compactRestriction_isEquivalence
#print axioms RelativeFM.Adjunction.isCompactAb_leftAdjoint_obj
#print axioms RelativeFM.Trinatural.ofNatTrans
#print axioms RelativeFM.Trans.areMates_tfae_isTransAdjunction
#print axioms RelativeFM.Trans.instBicategory
#print axioms RelativeFM.Trans.instStrict
#print axioms RelativeFM.Trans.forget
#print axioms RelativeFM.Trans.forget_map₂_injective
#print axioms RelativeFM.Trans.TwoCellData.eq_ofBicategory
#print axioms RelativeFM.Trans.TwoCellData.ofBicategory_isOverCat
#print axioms RelativeFM.Trans.IsTransnatural.hcomp
#print axioms RelativeFM.Trans.isTransAdjunction_iff
#print axioms RelativeFM.Trans.areMates_tfae
#print axioms RelativeFM.Trans.isAdjunctionInTrans_id
#print axioms RelativeFM.Trans.nonempty_transadjunction_transequivalence_id
#print axioms RelativeFM.Trans.isAdjunctionInTrans_ofId
#print axioms RelativeFM.Trans.existsUnique_isTransAdjunction
#print axioms RelativeFM.Trans.isLeftAdjoint_iff_exists_isTransAdjunction
#print axioms RelativeFM.Trans.isEquivalence_iff_exists_isTransnatural
-- GL26 Definitions B.8, B.9, the 2-category `Triang` (`Prelim/TriangTwoCategory.lean`):
#print axioms RelativeFM.Triang.instBicategory
#print axioms RelativeFM.Triang.forget
#print axioms RelativeFM.Triang.forget_faithful
#print axioms RelativeFM.Triang.adjunctionOfCommShift
#print axioms RelativeFM.Triang.Adjunction.toCat
#print axioms RelativeFM.Triang.isAdjunctionInTriang_iff
#print axioms RelativeFM.Triang.nonempty_triangCat
#print axioms RelativeFM.Triang.nonempty_adjunction
-- GL26 Lemma C.1 in a bicategory and in `Triang` (`Prelim/AdjunctionUnitsBicategory.lean`):
#print axioms RelativeFM.Bicategorical.unitsComparison_eq_conjugateEquiv
#print axioms RelativeFM.Bicategorical.unit_eq_iff
#print axioms RelativeFM.Bicategorical.counit_eq_iff
#print axioms RelativeFM.Bicategorical.unit_comp_whiskerLeft_unitsComparison
#print axioms RelativeFM.Bicategorical.unitsComparison_whiskerRight_comp_counit
#print axioms RelativeFM.Bicategorical.unitsComparisonIso_spec
#print axioms RelativeFM.Triang.twist_and_unitsComparisonIso_spec
#print axioms RelativeFM.Triang.unitsComparison_τ
#print axioms RelativeFM.Adjunction.twist_commShift
#print axioms RelativeFM.Adjunction.unitsComparison_commShift
-- GL26 Lemmas 7.4, 7.6, 7.9 in a bicategory and in `Triang` (`Prelim/MatesBicategory.lean`):
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_iff_unitSquare
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_iff_counitSquare
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_tfae
#print axioms RelativeFM.Bicategorical.mateEquiv_trans_mateEquiv
#print axioms RelativeFM.Bicategorical.conjugateEquiv_comp_of_eq
#print axioms RelativeFM.Triang.mateEquiv_τ
#print axioms RelativeFM.Triang.conjugateEquiv_τ
#print axioms RelativeFM.Triang.mateEquiv_eq_tfae
#print axioms RelativeFM.Triang.mateEquiv_trans_mateEquiv
#print axioms RelativeFM.Triang.conjugateEquiv_comp_of_eq
-- GL26 Lemma-Definition 7.10 in a bicategory and in `Triang`
-- (`Prelim/AdjointEquivalenceBicategory.lean`):
#print axioms RelativeFM.Bicategorical.postcompAdjunction
#print axioms RelativeFM.Bicategorical.representablyFullyFaithful_left_iff_isIso_unit
#print axioms RelativeFM.Bicategorical.representablyFullyFaithful_right_iff_isIso_counit
#print axioms RelativeFM.Bicategorical.leftComparison_eq_conjugateEquiv_symm
#print axioms RelativeFM.Bicategorical.unit_comp_leftComparison_whiskerRight
#print axioms RelativeFM.Bicategorical.whiskerLeft_leftComparison_comp_counit
#print axioms RelativeFM.Bicategorical.adjunction_isEquivalence_tfae
#print axioms RelativeFM.Triang.adjunction_isEquivalence_tfae
-- GL26 Lemma 7.2(1), Remark 7.5(1) (`Prelim/MatesBicategory.lean`) and Lemma 7.11
-- (`Prelim/AdjointEquivalenceBicategory.lean`, `Prelim/MatesCalculus.lean`):
#print axioms RelativeFM.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_homEquiv₁_homEquiv₂
#print axioms RelativeFM.Bicategorical.mateEquiv_id_eq_unit
#print axioms RelativeFM.Bicategorical.mateEquiv_counit_eq_id
#print axioms RelativeFM.Bicategorical.isIso_conjugateEquiv_iff
#print axioms RelativeFM.Bicategorical.conjugateEquiv_inv_eq_inv
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_symm
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_iff
#print axioms RelativeFM.Bicategorical.IsEquivalence.exists_leftAdjoint
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
#print axioms RelativeFM.isIso_conjugateEquiv_iff
#print axioms RelativeFM.conjugateEquiv_inv_eq_inv
#print axioms RelativeFM.isIso_mate_iff_of_isEquivalence
-- GL26 Lemma B.4 from Lemma 7.4, Lemma B.10(1) uniqueness (`Prelim/AppendixB.lean`):
#print axioms RelativeFM.Trans.counitTransnatural_iff_counitSquare
#print axioms RelativeFM.Trans.unitTransnatural_iff_unitSquare
#print axioms RelativeFM.Trans.homSquare_iff_homLadder
#print axioms RelativeFM.unitTransnatural_commShiftIso
#print axioms RelativeFM.existsUnique_unitTransnatural
-- GL26 Lemma B.5(1), Lemma B.10(1) for left adjoints (`Prelim/AppendixB.lean`); the remark after
-- Lemma C.1, the action of `Aut(F)` (`Prelim/AdjunctionUnits.lean`):
#print axioms RelativeFM.Trans.existsUnique_isTransAdjunction_left
#print axioms RelativeFM.Trans.isRightAdjoint_iff_exists_isTransAdjunction
#print axioms RelativeFM.isTriangulated_leftAdjoint_and_isTrinatural
#print axioms RelativeFM.existsUnique_counitTransnatural
#print axioms RelativeFM.Adjunction.twistLeft
#print axioms RelativeFM.Adjunction.twistLeft_trans
#print axioms RelativeFM.Adjunction.existsUnique_twistLeft_eq
#print axioms RelativeFM.Adjunction.twist_twistLeft
#print axioms RelativeFM.Bicategorical.twistLeft
#print axioms RelativeFM.Bicategorical.twist_twistLeft
#print axioms RelativeFM.Bicategorical.conjugateAutMulEquiv
-- GL26 Definition B.8: `Triang` is strict and a 2-subcategory of `Trans`
-- (`Prelim/TriangTwoCategory.lean`):
#print axioms RelativeFM.Triang.instStrict
#print axioms RelativeFM.Triang.toTrans
#print axioms RelativeFM.Triang.toTrans_map₂_bijective
-- GL26 Definition B.1(1), Lemma B.2 with autoequivalences (`Prelim/TransTwoCategory.lean`):
#print axioms RelativeFM.Trans.CatWithTranslation.instBicategory
#print axioms RelativeFM.Trans.CatWithTranslation.instStrict
#print axioms RelativeFM.Trans.CatWithTranslation.forget
#print axioms RelativeFM.Trans.CatWithTranslation.forget_map₂_injective
#print axioms RelativeFM.Trans.CatWithTranslation.twoCellData_eq_ofBicategory
#print axioms RelativeFM.Trans.CatWithTranslation.adjunctionMk
#print axioms RelativeFM.Trans.CatWithTranslation.adjunctionHom
#print axioms RelativeFM.Trans.CatWithTranslation.isAdjunctionInTrans_iff
#print axioms RelativeFM.Trans.CatWithTranslation.areMates_tfae
#print axioms RelativeFM.Trans.CatWithTranslation.existsUnique_isAdjunctionInTrans
#print axioms RelativeFM.Trans.CatWithTranslation.nonempty_transadjunction_transequivalence_id
#print axioms RelativeFM.isTrinatural_iff
#print axioms RelativeFM.isTrinaturalTriangulated_iff
#print axioms RelativeFM.isTrinatural_tfae
#print axioms RelativeFM.natTransCommShift_of_one
#print axioms RelativeFM.isTriangulated_rightAdjoint_and_isTrinatural
#print axioms RelativeFM.commShift_eq_rightAdjointCommShift_of_isTrinatural_unit
#print axioms RelativeFM.commShiftIso_inv_eq_mate_of_isTrinatural_unit
#print axioms RelativeFM.isEquivalence_iff_exists_isTrinatural

#print axioms RelativeFM.RegularCompact.ringObject_isCompactAb

-- Open/closed glue without per-package completion (`Scheme/OpenClosedCompletion.lean`)
#print axioms RelativeFM.OpenClosedCompletionW3.exists_changeGenerator
#print axioms RelativeFM.OpenClosedCompletionW3.tStructureEquivalent_of_inPreferredClass
#print axioms RelativeFM.OpenClosedCompletionW3.OpenClosedFrame.exists_paperData
#print axioms RelativeFM.OpenClosedCompletionW3.compact_open_closed_glue_of_frameInput
#print axioms RelativeFM.OpenClosedCompletionW3.neemanSupported_of_qcqs_of_frameInput
#print axioms RelativeFM.KoszulInputs.scalarConeData_isSupported
#print axioms RelativeFM.KoszulInputs.scalarConeData_le_zero
#print axioms RelativeFM.KoszulInputs.idealSupportedCoproductInput
#print axioms RelativeFM.KoszulInputs.idealSupportedCompactnessInput
#print axioms RelativeFM.Neeman32Inputs.smallAffine_neeman_3_2_i
#print axioms RelativeFM.Neeman32Inputs.affine_neeman_3_2_i
#print axioms RelativeFM.Neeman32Inputs.affine_neeman_3_2_ii
-- Endpoints proved without Neeman 3.2(i) as an input (large model: no input; small model:
-- Stacks 09SR)
#print axioms RelativeFM.affineCompactHomZeroAtTop
#print axioms RelativeFM.compact_iff_dbcoh
#print axioms RelativeFM.AffineNeemanEndpointM3.small_affine_regularGenerator_package
#print axioms RelativeFM.Stacks07LT.M4.compactToPerfectInput_unconditional
#print axioms RelativeFM.KoszulInputs.isLeftAdjoint_affineDZIdealι
#print axioms RelativeFM.KoszulConeSwap.coneSwapIso
#print axioms RelativeFM.KoszulFiniteInputs.IsScalarCone.swap
#print axioms RelativeFM.KoszulFiniteInputs.koszulList_power_coprod
#print axioms RelativeFM.KoszulFiniteInputs.koszulList_detects_zero
#print axioms RelativeFM.FiniteKoszulM1.koszulPowerCoprodInput
#print axioms RelativeFM.StacksInterface.koszulDetectionInput
#print axioms RelativeFM.IdealNeemanM1.satisfiesPaperWA_idealSupported
#print axioms RelativeFM.NeemanAffineSupport.satisfiesPaperWA_idealSupported
#print axioms RelativeFM.NeemanAffineSupport.satisfiesPaperWA_of_fg
-- LP26 Theorem 1.1 with the paper's hypotheses (`WeakApprox/Theorem11Paper.lean`):
#print axioms RelativeWeakApprox.CompactTStructureW6.compactTStructure_le_zero
#print axioms RelativeWeakApprox.WABoundsW6.le_of_forall_hom_shift_neg_eq_zero
#print axioms RelativeWeakApprox.WABoundsW6.ge_of_hom_vanishing
#print axioms RelativeWeakApprox.PaperHypothesesW6.inPreferredClass_of_paperData
#print axioms RelativeWeakApprox.PaperHypothesesW6.exists_paperSetupMainMinimal
#print axioms RelativeWeakApprox.PaperHypothesesW6.satisfiesPaperWA_iff_eventually_hom_shift_eq_zero
#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.satisfiesPaperWA_iff_zeroSub
#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.satisfiesPaperWA_iff_smallAffineD
-- Direct sums indexed by a universe `w` independent of the Hom universe
-- (`WeakApprox/SumUniverse*.lean`, `WeakApprox/SmallModel.lean`):
#print axioms RelativeWeakApprox.SumUniverse.isCompactAb_iff
#print axioms RelativeWeakApprox.SumUniverse.isCompactAb_functor_obj_iff
#print axioms RelativeWeakApprox.SumUniverse.coprod_eq
#print axioms RelativeWeakApprox.SumUniverse.envelope_eq
#print axioms RelativeWeakApprox.SumUniverse.satisfiesPaperWA_iff
#print axioms RelativeWeakApprox.SumUniverse.isClassicalGeneratorOnCompacts_iff
#print axioms RelativeWeakApprox.SumUniverse.exists_triangulatedEquivalence_of_locallySmall
#print axioms RelativeWeakApprox.SumUniverse.satisfiesPaperWA_iff_of_equivalence
#print axioms RelativeWeakApprox.SumUniverse.isPaperGenerator_functor_obj_iff
#print axioms RelativeWeakApprox.SumUniverse.Recollement.transport
#print axioms RelativeWeakApprox.SumUniverse.inPreferredClass_iff
#print axioms RelativeWeakApprox.SumUniverse.inPreferredClass_transport
#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.zeroSub_satisfiesPaperWA_univ
-- Seidel–Thomas, Proposition 2.10 (the twist along a spherical object),
-- `FourierMukai/SphericalTwist/`
#print axioms RelativeFM.SphericalTwist.moduleEndLeft
#print axioms RelativeFM.SphericalTwist.exists_dual_family
#print axioms RelativeFM.SphericalTwist.bijective_comp_of_iso
#print axioms RelativeFM.SphericalTwist.hom_shift_neg_one_eq_zero
#print axioms RelativeFM.SphericalTwist.hom_eq_zero_of_distTriang
#print axioms RelativeFM.SphericalTwist.isIso_of_spanning
#print axioms RelativeFM.SphericalTwist.isEquivalence_of_spanning
#print axioms RelativeFM.SphericalTwist.EvaluationData.exists_iso_twist
#print axioms RelativeFM.SphericalTwist.EvaluationData.isEquivalence_of_isSphericalFamily
#print axioms RelativeFM.SphericalTwist.isIso_shift_of_ne_zero
#print axioms RelativeFM.SphericalTwist.shiftHom_ne_zero
#print axioms RelativeFM.SphericalTwist.exists_comp_shiftHom
#print axioms RelativeFM.SphericalTwist.exists_shiftHom_comp
#print axioms RelativeFM.SphericalTwist.hom_shift_eq_zero
#print axioms RelativeFM.SphericalTwist.isSphericalFamily_shift
#print axioms RelativeFM.SphericalTwist.isEquivalence_twist
#print axioms RelativeFM.SphericalTwist.isEquivalence_twist_of_linear
#print axioms RelativeFM.SphericalTwist.existsUnique_desc_of_isColimit
#print axioms RelativeFM.SphericalTwist.NonVacuity.exists_finset_forall_eq_sum_comp
#print axioms RelativeFM.SphericalTwist.NonVacuity.evaluationDataZero
#print axioms RelativeFM.SphericalTwist.NonVacuity.isEquivalence_id_of_spanning
-- Stacks 09SR and 09SN are discharged from AxiomMath/Stacks in the `Spaces` library
-- (not a default target, so not imported here): the `#print axioms` lines for
-- `RelativeFM.Spaces.Stacks.{tag09SRPaper, tag09SN,
-- satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement,
-- isPaperGenerator_iff_localizingClosure_eq_top_of_isCompactAb,
-- isEquivalence_iff_compactRestriction_isEquivalence_of_isPaperGenerator,
-- smallAffine_neeman_3_2_i, ...}` are at the end of
-- `Spaces/Stacks/{Bridges,Tags,Corollaries}.lean`.
