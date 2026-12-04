/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces

/-!
# Statement check for the AxiomMath-based libraries

The pinned statements of `Spaces` (and later `SpacesVerified`): results in the papers'
hypotheses whose Stacks inputs are theorems of AxiomMath/Stacks.  Checked by
`scripts/check_statements.sh --spaces` against `results/statement-baseline-spaces.txt`;
it needs `lake build Spaces` (AxiomMath's definitions), so it is separate from the
default check.
-/

@[expose] public section
#check @RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement
#check @RelativeFM.Spaces.Stacks.isPaperGenerator_iff_localizingClosure_eq_top_of_isCompactAb
#check
  @RelativeFM.Spaces.Stacks.isEquivalence_iff_compactRestriction_isEquivalence_of_isPaperGenerator
#check @RelativeFM.Spaces.Stacks.tag09SRPaper
#check @RelativeFM.Spaces.Stacks.tag09SN
#check @RelativeFM.Spaces.Stacks.isCompactObject_iff_isCompactAb
#check @RelativeFM.Spaces.Stacks.isWeakTriangulatedGenerator_singleton_iff
#check @RelativeFM.Spaces.LP26.satisfiesWA_of_qcqs
#check @RelativeFM.Spaces.LP26.satisfiesPaperWA_dqc_of_qcqs
#check
  @RelativeFM.Spaces.BaseChangeAdjoints.isIso_relativeDualBaseChange_of_pullbackCompactGenerator
open RelativeFM.Spaces.Elliptic in
set_option pp.fullNames true in
#check @isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre
#check @RelativeFM.Spaces.BaseChangeAdjoints.exists_adjunction_rightAdjointKernel
#check @RelativeFM.Spaces.BaseChangeAdjoints.rightAdjointKernel_baseChange
#check @RelativeFM.Spaces.BaseChangeAdjoints.exists_adjunction_leftAdjointKernel
#check @RelativeFM.Spaces.BaseChangeAdjoints.leftAdjointKernel_baseChange
#print axioms RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement
#print axioms RelativeFM.Spaces.Stacks.isPaperGenerator_iff_localizingClosure_eq_top_of_isCompactAb
#print axioms
  RelativeFM.Spaces.Stacks.isEquivalence_iff_compactRestriction_isEquivalence_of_isPaperGenerator
#print axioms RelativeFM.Spaces.Stacks.tag09SRPaper
#print axioms RelativeFM.Spaces.Stacks.tag09SN
#print axioms RelativeFM.Spaces.Stacks.isCompactObject_iff_isCompactAb
#print axioms RelativeFM.Spaces.Stacks.isWeakTriangulatedGenerator_singleton_iff
#print axioms RelativeFM.Spaces.LP26.satisfiesWA_of_qcqs
#print axioms RelativeFM.Spaces.LP26.satisfiesPaperWA_dqc_of_qcqs
#print axioms
  RelativeFM.Spaces.BaseChangeAdjoints.isIso_relativeDualBaseChange_of_pullbackCompactGenerator
open RelativeFM.Spaces.Elliptic in
#print axioms isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.exists_adjunction_rightAdjointKernel
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.rightAdjointKernel_baseChange
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.exists_adjunction_leftAdjointKernel
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.leftAdjointKernel_baseChange
