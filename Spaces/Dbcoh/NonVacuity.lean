/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.Proposition68
import Spaces.Dbcoh.TrivialFibre
import Spaces.Dbcoh.Reflecting
import Spaces.Dbcoh.Theorem616
import Spaces.Statements.NonVacuity

/-!
# Non-vacuity of the statements of `Spaces/Dbcoh/` (GL26 §6, second half)

CLAUDE.md, verification step 5: every hypothesis-carrying notion the headline statements of
`Spaces/Dbcoh/` rely on is satisfiable.

* **Lemma 6.10** (`isTorIndependentSquare_cube_faces_of_isFlatHom`): its hypotheses are "`f₁`, `f₂`
  flat"; identities are flat (`Statements.isFlatHom_id`).
  `nonVacuity_isTorIndependentSquare_cube_faces_of_isFlatHom` exhibits the six faces of the identity
  cube as tor-independent squares, so `IsTorIndependentSquare` is inhabited.
* **Proposition 6.8** (`transformOver_preserves_dbCoh_of_isRelativelyPerfect`,
  `IsRelativelyPerfectFstIffPreservesDbCohStatement`): over an affine, locally Noetherian base
  scheme `S`, the base space is Noetherian, its identity is proper, and the zero kernel on `S ×_S S`
  is in `D_qc`, pseudo-coherent and `p₁`-perfect (`Statements.setup_hypotheses_satisfiable`);
  `D^b_coh` contains the zero object (`DbCoh_of_isZero`).
  `nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh`.  Condition (2) of the
  proposition holds for the zero kernel (`nonVacuity_transformOver_preserves_dbCoh_of_isZero`), and
  the notion of compact generator in `ExistsIsGEIffHomShiftEqZeroStatement`
  (`Spaces/Dbcoh/Converse.lean`) is satisfiable by `BoxGeneration.exists_isCompactGeneratorQc`.
* **Lemma 6.12** (`dbCohSupported_push_of_isProper`): same base and identity morphism; `Z = |S|` is
  closed and the zero object lies in `D^b_{coh,Z}` (`dbCohSupported_of_isZero`).
  `nonVacuity_dbCohSupported_push_of_isProper`.
* **Lemma 6.13** (`isRelPerfOver_and_isZero_fibreTransform_of_notMem`): for the zero kernel,
  `Supp(K) = ∅` (`supp_eq_empty_of_isZero`, from `LP26.SupportEmptyInput`), so every point `p` of
  the base and every representative of it satisfy the hypothesis.
  `nonVacuity_isRelPerfOver_and_isZero_fibreTransform_of_notMem`.  (Points of `|S'|` have
  representatives: `Statements.Representative.exists_represents`.)

* **Proposition 6.15** (`isRelPerfOver_of_faithfullyFlat_baseChangeKernel`,
  `isRelPerfOverFst_of_closedFibres`, `isRelPerfOverSnd_of_closedFibres`): Setup 2.20 is satisfiable
  (`Statements.setup_hypotheses_satisfiable`); an identity is faithfully flat
  (`nonVacuity_faithfullyFlat`); for the zero kernel `K ∈ D^b_coh` and every `t`, `L(t')^*K` is
  zero, hence relatively perfect over both factors (`nonVacuity_isRelPerfOver_of_baseChangeKernel`),
  so the hypotheses of the three parts hold for every representative `t` of every point.  The
  statement hypotheses `Properness.PerfOfTensorPointBoundedStatement`,
  `PerfOfFibreBoundedSomeClosedStatement` are proved in `SpacesVerified`;
  `Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement` is GL26 Proposition 6.2, proved in
  `Spaces/Properness/Converse.lean`.
* **Lemma 6.14** (`fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom`) and **Theorem
  6.16** (`isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`,
  `isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae`): Setup 2.20 is satisfiable with a
  quasi-affine `t` (the identity, `Statements.setup_hypotheses_satisfiable`); the zero kernel lies
  in `D^-_coh` and `D^b_coh` and is relatively perfect over both factors
  (`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`), and all six conditions of Theorem 6.16
  hold for it (`nonVacuity_isRelPerfOver_of_baseChangeKernel`, `nonVacuity_faithfullyFlat`; every
  point has a representative, and a morphism from a field to a quasi-separated space is
  quasi-affine, `Points.Representative.isQuasiAffineHom_hom`).  The statement hypothesis
  `RelPerfect.QuasiAffinePushReflectsBoundedStatement` is proved in `SpacesVerified`.
* **Corollary 1.4** (`RelativelyPerfectIffPreservesStatement`, `Spaces/Dbcoh/Corollary14.lean`): the
  base space is Noetherian and its identity proper
  (`nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh`), and the zero kernel lies in
  `D^-_coh` (`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`).
* **Corollary 6.18** (`isRelPerfOver_baseChangeKernel_of_isNoetherianSpace`,
  `Spaces/Dbcoh/Corollary618.lean`) and **Theorem 1.5** (`isRelPerfOver_baseChangeKernel_tfae`,
  `Spaces/Dbcoh/Theorem15.lean`): Setup 2.20 is satisfiable
  (`Statements.setup_hypotheses_satisfiable`), the zero kernel lies in `D^b_coh` and is relatively
  perfect over both factors (`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`), and the four
  conditions of Theorem 1.5 hold for it (`nonVacuity_isRelPerfOver_of_baseChangeKernel`,
  `nonVacuity_faithfullyFlat`).  A Noetherian algebraic space has an étale surjective chart from an
  affine scheme (`RelPerfect.exists_affine_etale_chart`), so the hypotheses of
  `isNoetherianSpace_yonedaSpace_of_isEtale` and of the two `…_of_cover` lemmas are satisfiable.

The inputs `Statements.Tag06LTInput`, `IsQuasiCompactOfIsIsoInput`,
`UniversallyClosedOfIsIsoInput`, `IsFlatIdInput`, `AffineQuasiSeparatedInput`
(`Spaces/Statements/Inputs.lean`) and `LP26.SupportEmptyInput` are used only here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The support of a zero object is empty (Stacks 04K5, `LP26.SupportEmptyInput`). -/
theorem supp_eq_empty_of_isZero (hempty : LP26.SupportEmptyInput B S hS)
    {X : AlgebraicSpaces B S hS} {E : D B S hS X} (hE : IsZero E) : supp X E = ∅ :=
  Set.iUnion_eq_empty.2 fun j => (hempty X _).2 (isZero_homology_of_isZero hE j)

/-- A zero object lies in `D^b_{coh,Z}(X)` for `Z = |X|`. -/
theorem dbCohSupported_of_isZero {X : AlgebraicSpaces B S hS} {E : D B S hS X} (hE : IsZero E) :
    DbCohSupported X Set.univ E :=
  ⟨DbCoh_of_isZero hE, Set.subset_univ _⟩

/-- **Non-vacuity of Lemma 6.10**: the six faces of the cube of identities of any algebraic
space are tor-independent squares (identities are flat). -/
theorem nonVacuity_isTorIndependentSquare_cube_faces_of_isFlatHom (htor :
    Mates.TorIndependentOfFlatInput B S hS)
    (hfl : IsFlatIdInput B S hS) (X : AlgebraicSpaces B S hS) :
    IsTorIndependentSquare (pullback.fst (𝟙 X) (𝟙 X)) (pullback.snd (𝟙 X) (𝟙 X)) (𝟙 X) (𝟙 X) ∧
      IsTorIndependentSquare (cubeMap (𝟙 X) (𝟙 X) (𝟙 X))
        (pullback.fst (pullback.snd (𝟙 X) (𝟙 X)) (pullback.snd (𝟙 X) (𝟙 X)))
        (pullback.fst (𝟙 X) (𝟙 X)) (pullback.fst (𝟙 X) (𝟙 X)) :=
  have h := isTorIndependentSquare_cube_faces_of_isFlatHom htor (isFlatHom_id B S hS hfl X)
      (isFlatHom_id B S hS hfl X) (𝟙 X)
  ⟨h.1, h.2.2.2.2.1⟩

section Base

variable (B S hS)
variable (h06LT : Tag06LTInput B S hS) (hqc : IsQuasiCompactOfIsIsoInput B S hS)
  (huc : UniversallyClosedOfIsIsoInput B S hS) (hfl : IsFlatIdInput B S hS)
  (hqs : AffineQuasiSeparatedInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))

include h06LT hqc huc hfl hqs in
/-- **Non-vacuity of Proposition 6.8**: over an affine, locally Noetherian base scheme, the base
space `S'` is Noetherian, `𝟙 S'` is proper, every zero kernel on `S' ×_{S'} S'` is in `D_qc`,
pseudo-coherent and `p₁`-perfect, and zero objects lie in `D^b_coh(S')`. -/
theorem nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh [IsAffine S]
    [IsLocallyNoetherian S] :
    IsNoetherianSpace hZ (baseSpace B S hS) ∧ IsProperHom (𝟙 (baseSpace B S hS)) ∧
      (∀ K : D B S hS (pullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))), IsZero K →
        Dqc _ K ∧ IsPseudoCoherent _ K ∧
          IsRelativelyPerfect (pullback.fst (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))) K) ∧
      ∀ A : D B S hS (baseSpace B S hS), IsZero A → DbCoh _ A :=
  have h := setup_hypotheses_satisfiable B S hS h06LT hqc huc hfl hqs hZ
  ⟨h.1, h.2.1, fun K hK => ⟨(h.2.2.2.2.2 K hK).1, (h.2.2.2.2.2 K hK).2.1,
    (h.2.2.2.2.2 K hK).2.2.2.1⟩, fun _ hA => DbCoh_of_isZero hA⟩

include h06LT hqc huc hfl hqs in
/-- **Non-vacuity of Lemma 6.12**: over an affine, locally Noetherian base scheme, `𝟙 S'` is a
proper morphism to a Noetherian space, `Z = |S'|` is closed and zero objects lie in
`D^b_{coh,Z}(S')`. -/
theorem nonVacuity_dbCohSupported_push_of_isProper [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace hZ (baseSpace B S hS) ∧ IsProperHom (𝟙 (baseSpace B S hS)) ∧
      @IsClosed (Pts (baseSpace B S hS)) (ptsTopology _) Set.univ ∧
      ∀ E : D B S hS (baseSpace B S hS), IsZero E → DbCohSupported _ Set.univ E :=
  have h := setup_hypotheses_satisfiable B S hS h06LT hqc huc hfl hqs hZ
  ⟨h.1, h.2.1, @isClosed_univ _ (ptsTopology _), fun _ hE => dbCohSupported_of_isZero hE⟩

end Base

/-- **Non-vacuity of condition (2) of Proposition 6.8** (the hypothesis of
`isRelativelyPerfect_of_transformOver_preserves_dbCoh`): the integral transform with a zero kernel
sends `D^b_coh(Y₁)` (indeed everything) into `D^b_coh(Y₂)`, since `Φ_0 = 0`. -/
theorem nonVacuity_transformOver_preserves_dbCoh_of_isZero {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ :
    Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) (A : D B S hS Y₁) :
    DbCoh Y₂ ((transformOver f₁ f₂ K).obj A) :=
  DbCoh_of_isZero (isZero_spanTransform_obj _ _ hK A)

/-- **Non-vacuity of Lemma 6.13**: for a zero kernel `K`, every representative `x` of every point
satisfies the hypothesis `[x] ∉ (f₁ ∘ p₁)(Supp(K))` (`p₁ = pullback.fst f₁ f₂`), since
`Supp(K) = ∅`. -/
theorem nonVacuity_isRelPerfOver_and_isZero_fibreTransform_of_notMem (hempty :
    LP26.SupportEmptyInput B S hS)
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) (x : Representative S') :
    x.point ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K := by
  rw [supp_eq_empty_of_isZero hempty hK, Set.image_empty]
  exact Set.notMem_empty _

/-- **A faithfully flat morphism exists**: the identity of an algebraic space is flat
(`Statements.IsFlatIdInput`) and surjective on points. -/
theorem nonVacuity_faithfullyFlat (hfl : IsFlatIdInput B S hS) (X : AlgebraicSpaces B S hS) :
    IsFlatHom (𝟙 X) ∧ IsSurjective B S hS (𝟙 X : X ⟶ X).hom := by
  refine ⟨isFlatHom_id B S hS hfl X, ?_⟩
  change Function.Surjective (pointsMap B S hS X.1 (𝟙 X.1))
  rw [pointsMap_id]
  exact Function.surjective_id

/-- **Non-vacuity of Proposition 6.15**: for a zero kernel `K` and every `t : T ⟶ S'`,
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` and `L(t')^*K` is zero, hence relatively perfect over
`Y₁ ×_{S'} T` and over `Y₂ ×_{S'} T`: the hypotheses of parts (1), (2), (3) hold. -/
theorem nonVacuity_isRelPerfOver_of_baseChangeKernel {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁
    ⟶ S')
    (f₂ : Y₂ ⟶ S') (t : T ⟶ S') {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) :
    DbCoh _ K ∧
      IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
  have hz : IsZero (baseChangeKernel f₁ f₂ t K) := isZero_pull_obj _ hK
  ⟨DbCoh_of_isZero hK, isRelativelyPerfect_of_isZero _ hz, isRelativelyPerfect_of_isZero _ hz⟩

/-- **Non-vacuity of Lemma 6.14 and of Theorem 6.16**: a zero kernel lies in
`D^-_coh(Y₁ ×_{S'} Y₂)` and in `D^b_coh(Y₁ ×_{S'} Y₂)` and is relatively perfect over `Y₁` and over
`Y₂`. -/
theorem nonVacuity_fibreTransform_preserves_dbCoh_and_perf {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ :
    Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) :
    DminusCoh _ K ∧ DbCoh _ K ∧ IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K :=
  ⟨DminusCoh_of_isZero hK, DbCoh_of_isZero hK, isRelativelyPerfect_of_isZero _ hK,
    isRelativelyPerfect_of_isZero _ hK⟩

end RelativeFM.Spaces.Dbcoh
