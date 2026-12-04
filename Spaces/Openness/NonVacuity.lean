/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Openness.Lemma122
import Spaces.Openness.Corollary124
import Spaces.Openness.Corollary125
import Spaces.Openness.Theorem129
import Spaces.Openness.ConeSupport
import Spaces.Openness.Partners
import Spaces.Openness.Remark27
import Spaces.Openness.Theorem123
import Spaces.Openness.FromLemma92
import Spaces.Dbcoh.NonVacuity

/-!
# Non-vacuity of the statements of `Spaces/Openness/` (GL26 §12)

CLAUDE.md, verification step 5: every hypothesis-carrying notion of `Spaces/Openness/` is
satisfiable.

* **Lemma 12.2** (`fFOrEquivOn_fibreTransform_iff_of_point_eq_of_descent`,
  `fFOrEquivOn_fibreTransform_iff_of_point_eq_fullyFaithful`): Setup 2.20 is satisfiable
  (`Statements.setup_hypotheses_satisfiable`); the zero kernel lies in `D_qc`, is pseudo-coherent
  and relatively perfect over both factors
  (`fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity`); every point of `|S'|` has a
  representative (`Perfectness.exists_represents`), and two representatives of one point exist
  (`x = y`).
* **Corollary 12.4** (`preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence`):
  its hypotheses are those of Lemma 12.2 together with
  a morphism `t : T ⟶ S'` of Noetherian algebraic spaces (an identity); its premise
  `Statements.FibreRepresentativeIndependenceStatement` is Lemma 12.2.
* **Corollary 12.5** (`fFOrEquivOn_dbCoh_baseChange_and_surjective_descent`): the same hypotheses;
  `ffLocus` is `fm`/`FM`
  (`ffLocus_false`, `ffLocus_true`); a surjective `t` exists (an identity,
  `descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity`).  Its premises are Proposition 10.12,
  Theorem 10.13,
  Corollary 12.4 and (for equivalences) Corollary 9.4.
* **Theorem 12.9, Theorem 1.2**
  (`isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq`,
  `isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase`,
  `isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq`): Setup 2.20 is satisfiable and
  the zero kernel lies in `D^b_coh` and in `D^-_coh`
  (`Dbcoh.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`); the open subspace
  `Locus.openSubspace W hW` is defined for every open `W ⊆ |S'|` (e.g. `W = |S'|`).  The premises
  `Statements.FibreRepresentativeIndependenceStatement`, `Statements.FMLociIsOpenStatement`,
  `Statements.FMLociBaseChangeStatement` are GL26 Lemma 12.2, Theorem 12.3, Corollary 12.4.
* **Remark 2.7, the case of `D_qc`** (`isRelPerfOver_of_isEquivalenceOn_dqc`,
  `isPseudoCoherent_push_of_isProper`, `ProperPushforwardMinusCohInput`): proper morphisms exist
  (identities), the zero kernel lies in `D^-_coh`
  (`Dbcoh.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`), and "`Φ_K` induces an equivalence on
  `D_qc`" is satisfiable for a functor (`Statements.isEquivalenceOn_id`); no kernel inducing an
  equivalence is constructed here.  The premises `Dbcoh.RelativelyPerfectIffPreservesStatement`,
  `Dbcoh.ExistsIsGEIffHomShiftEqZeroStatement` are GL26 Corollary 1.4 and Lemma 6.1.
* **Fourier–Mukai partners** (`AreFourierMukaiPartners`, `areFourierMukaiPartners_baseChange`):
  the definition asks for a kernel in `D^b_coh` (the zero kernel is one) inducing an equivalence
  on `D_qc` (`Statements.isEquivalenceOn_id` for the notion); the hypotheses of the base change
  statement are those of Corollary 12.5.  No pair of partners is constructed here.
* **Theorem 12.3, the supports** (`loci_eq_compl_of_cones`, `isZero_pull_fst_iff`,
  `isClosed_supp_of_dbCoh`): zero objects lie in `D^b_coh(Y_i)` (`DbCoh_of_isZero`) and are
  pseudo-coherent objects of `D_qc`; `FullyFaithfulOn`, `IsEquivalenceOn` are satisfiable
  (`Statements.isEquivalenceOn_id`).  The two hypotheses of `loci_eq_compl_of_cones` on the fibre
  transforms are what the first half of GL26's proof of Theorem 12.3 establishes for the cones of
  the unit and the counit; no instance of them is constructed here.  The premise
  `Points.SuppEqDerivedFibreSupportStatement` is GL26 Lemma 2.9.
* **Theorem 12.3** (`isOpen_FMLocus_and_isOpen_fmLocus`, `fibre_iff_isIso_pull_unit`): Setup 2.20 is
  satisfiable; the
  zero kernel lies in `D_qc`, is pseudo-coherent, relatively perfect over each `Y_i`
  (`fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity`), quasi-perfect
  (`isQuasiPerfect_of_isZero`) and in `D^b_coh`
  (`DbCoh_of_isZero`); compact generators of `D_qc(Y_i)` exist
  (`BoxGeneration.exists_isCompactGeneratorQc`); a quasi-affine `t` from a Noetherian `T` exists (an
  identity, or a representative `Spec k ⟶ S'`: `Points.Representative.isQuasiAffineHom_hom`,
  `Dbcoh.isNoetherianSpace_space`).  The premises are GL26 Lemmas 2.9, 3.2, 4.4, 9.2, Propositions
  3.12, 6.2 and Corollary 9.4.
* **Lemma 12.2, Theorem 12.9, Theorem 1.2 from Lemma 9.2**
  (`fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange`,
  `isOpen_FMLocus_and_preimage_FMLocus_eq_of_relativeDualBaseChange`,
  `isOpen_FMLocus_fmLocus_and_preimage_eq_of_relativeDualBaseChange`): compositions of the results
  above;
  their hypotheses are tagged AxiomMath inputs and GL26 statements, and the conclusions are the
  statements of `Spaces/Statements/Main.lean`, whose hypotheses are satisfiable as recorded in the
  preceding items.
* **Proposition 10.11 (1)** (`DescentAscent.DescentDbCohQuasiAffineFaithfullyFlatStatement`, a
  premise): an identity
  morphism is quasi-affine, flat and surjective
  (`descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity`), so its
  hypotheses on `t` are satisfiable; the hypotheses on `K` are those of Lemma 12.2.
* `pullEquivalence`, `spanTransformIso`, `cubeIso`: isomorphisms of algebraic spaces exist
  (identities), and `cubeIso` is defined for every pair of composable morphisms.
* `fFOrEquivOn_conj`: identity functors and `𝟭 ⋙ F ⋙ 𝟭 ≅ F`.

The premises `Properness.PerfOfTensorPointBoundedStatement`,
`RelPerfect.QuasiAffinePushReflectsBoundedStatement`,
`Conservative.QuasiAffinePushConservativeStatement` are GL26 results proved in `SpacesVerified`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemma 12.2**: a zero kernel lies in `D_qc(Y₁ ×_{S'} Y₂)`, is pseudo-coherent
and is relatively perfect over `Y₁` and over `Y₂`. -/
theorem fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) :
    Dqc _ K ∧ IsPseudoCoherent _ K ∧ IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K :=
  have h := nonVacuity_fibreTransform_preserves_dbCoh_and_perf f₁ f₂ hK
  ⟨h.2.1.1.2, h.2.1.2, h.2.2.1, h.2.2.2⟩

/-- **Non-vacuity of Proposition 10.11 (1)**: an identity morphism is quasi-affine, flat and
surjective. -/
theorem descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity (hfl : IsFlatIdInput B S hS)
    (X : AlgebraicSpaces B S hS) :
    IsQuasiAffineHom (𝟙 X) ∧ IsFlatHom (𝟙 X) ∧ IsSurjective B S hS (𝟙 X : X ⟶ X).hom :=
  ⟨isQuasiAffineHom_id X, nonVacuity_faithfullyFlat hfl X⟩

end RelativeFM.Spaces.Openness
