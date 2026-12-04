/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.Proposition93AsStated
import SpacesVerified.BaseChangeAdjoints.Corollary94
import SpacesVerified.BaseChangeAdjoints.Lemma92

/-!
# GL26 Propositions 9.3, 9.6 and Lemma 9.5 with the paper's hypotheses, unconditional

Guisado Villalgordo–Lank (GL26), §9: Propositions 9.3 and 9.6, Corollary 9.4 and Lemma 9.5, with
every premise proved.

## Main results

* `exists_adjunction_rightAdjointKernel` (**Proposition 9.3 (1)**,
  `prop:right_adjoint_pullback1`);
* `rightAdjointKernel_baseChange` (**Proposition 9.3 (2)**, `prop:right_adjoint_pullback2`);
* `dbCoh_obj_of_rightAdjointKernel`, `exists_adjunction_dbCoh_rightAdjointKernel` (**Corollary
  9.4**, `cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`: `Φ_{K^r}` restricts
  to `D^b_coh`, and `Φ_K ⊣ Φ_{K^r}` on `D^b_coh`);
* `exists_adjunction_leftAdjointKernel` (**Lemma 9.5**, `lem:left_adjoint`);
* `leftAdjointKernel_baseChange` (**Proposition 9.6**, `prop:left_adjoint_pullback`).

## Implementation notes

Corollary 9.4 follows from Proposition 9.3 (1) and `rightAdjointPreservesDbCoh_unconditional`.
They are the theorems of the same names in
`Spaces/BaseChangeAdjoints/Proposition93AsStated.lean`
(statements and rendering there), with every premise proved: Lemma 9.2
(`isIso_relativeDualBaseChange_unconditional`), Proposition 6.2
(`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional`),
Lemma 4.4
(`quasiAffinePushReflectsBoundedStatement_unconditional`), Lemma 5.15
(`Duality.upperShriekPreservesDplusCohStatement_holds`),
Lemma 5.3 (3)
(`isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional`), and every tagged input.
Non-vacuity: Setup
2.20 with `S' = T = h_S` affine Noetherian, `f₁ = f₂ = t = 𝟙` and `K = 0`
(`setup_hypotheses_satisfiable_unconditional`).

## References

* GL26, §9: Proposition 9.3 (`prop:right_adjoint_pullback1`, `prop:right_adjoint_pullback2`),
  Corollary 9.4, Lemma 9.5 (`lem:left_adjoint`), Proposition 9.6 (`prop:left_adjoint_pullback`);
  Lemmas 4.4, 5.3, 5.15, 9.2, Proposition 6.2, Setup 2.20.

## Tags

Fourier–Mukai transform, integral transform, adjoint kernel, base change, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.SpacesVerified.Duality
  RelativeFM.SpacesVerified.Reflexive

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Proposition 9.3 (1)** (`prop:right_adjoint_pullback1`), unconditional: for `f_i` proper flat
over a Noetherian `S'` and `K` pseudo-coherent and relatively perfect over `Y₂`, `Φ_K ⊣ Φ_{K^r}` on
`D_qc` and `K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` is bounded pseudo-coherent
(`Spaces.BaseChangeAdjoints.exists_adjunction_rightAdjointKernel` with every premise and input
proved). -/
@[paper GL26 "prop:right_adjoint_pullback1"]
theorem exists_adjunction_rightAdjointKernel :
    Spaces.BaseChangeAdjoints.RightAdjointStatement (tag08FA B S hS) (tag0E55 B S hS) :=
  Spaces.BaseChangeAdjoints.exists_adjunction_rightAdjointKernel
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (h08IN := tag08IN B S hS) (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
    (h0CR4 := tag0CR4 B S hS) (h0A8A := tag0A8A B S hS) (hPq := perfectQcoh B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h08FAb := tag08FABound B S hS)
    (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (hsrc := quasiCompactSource B S hS)
    (hN := properNoetherian B S hS) (h08IKp := properness08IK B S hS) (hcoi := coherentOfIso B S hS)
    (hcoz := coherentOfIsZero B S hS) (hO := structureSheafQcoh B S hS) (htr := qcohTruncLE B S hS)
    (h09MB := tag09MB B S hS) (hbd := perfectBoundedAbove B S hS) (h0GFH := tag0GFH B S hS)
    (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS) (h073B := tag073B B S hS)
    (hcounit := openImmersionCounit B S hS) (hres := etaleRestrictionSupport B S hS)
    (hEDS := edsOfComplSubset B S hS) (h08GGu := tag08GGUnit B S hS)
    (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS) (h08FA := tag08FA B S hS)
    (h0E55 := tag0E55 B S hS) (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional
        B S hS)
    (h515 := fun hZ => upperShriekPreservesDplusCohStatement_holds hZ) (h53 :=
        isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional)

/-- **Proposition 9.3 (2)** (`prop:right_adjoint_pullback2`), unconditional: for `t` quasi-affine,
`(K^r)_T ≅ (K_T)^r`, this complex is bounded pseudo-coherent, and `Φ_{K_T} ⊣ Φ_{K_T^r}` on `D_qc`
(`Spaces.BaseChangeAdjoints.rightAdjointKernel_baseChange` with every premise and input
proved). -/
@[paper GL26 "prop:right_adjoint_pullback2"]
theorem rightAdjointKernel_baseChange :
    Spaces.BaseChangeAdjoints.RightAdjointKernelBaseChangeStatement (tag08F4 B S hS)
      (tag08FA B S hS) (tag0E55 B S hS) :=
  Spaces.BaseChangeAdjoints.rightAdjointKernel_baseChange
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (h08IN := tag08IN B S hS) (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
    (h0CR4 := tag0CR4 B S hS) (h0A8A := tag0A8A B S hS) (hPq := perfectQcoh B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h08FAb := tag08FABound B S hS)
    (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (hsrc := quasiCompactSource B S hS)
    (hN := properNoetherian B S hS) (h08IKp := properness08IK B S hS) (hcoi := coherentOfIso B S hS)
    (hcoz := coherentOfIsZero B S hS) (hO := structureSheafQcoh B S hS) (htr := qcohTruncLE B S hS)
    (h09MB := tag09MB B S hS) (hbd := perfectBoundedAbove B S hS) (h0GFH := tag0GFH B S hS)
    (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS) (h073B := tag073B B S hS)
    (hcounit := openImmersionCounit B S hS) (hres := etaleRestrictionSupport B S hS)
    (hEDS := edsOfComplSubset B S hS) (h08GGu := tag08GGUnit B S hS)
    (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS) (h08FA := tag08FA B S hS)
    (h0E55 := tag0E55 B S hS) (h08IR := tag08IR B S hS) (hA := compIsoAgree B S hS)
    (h073B2 := tag073BTwo B S hS) (htor := torIndependentOfFlat B S hS)
    (hsymm := torIndependentSymm B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h92 := isIso_relativeDualBaseChange_unconditional B S hS) (h62 :=
        isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional
        B S hS)
    (h44 := fun hZ => quasiAffinePushReflectsBoundedStatement_unconditional hZ) (h515 := fun hZ =>
        upperShriekPreservesDplusCohStatement_holds hZ)
    (h53 := isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional)

/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`), the
restriction: let `f_i : Y_i ⟶ S'` be proper flat with `S'` Noetherian and
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`.  Then the integral
transform `Φ_{K^r}` of Proposition 9.3 (1) restricts to `D^b_coh`: every functor `G` on `D_qc`
lifting `Φ_{K^r}` sends `D^b_coh(Y₂)` into `D^b_coh(Y₁)` (`rightAdjointPreservesDbCoh_unconditional`
for the
right adjoint `G` of `Φ_K` given by `exists_adjunction_rightAdjointKernel`). -/
@[paper GL26 "cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh"
  "(restriction to D^b_coh)"]
theorem dbCoh_obj_of_rightAdjointKernel (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (K : (Spaces.Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : IsPseudoCoherent _ K.obj) (hK₁ : IsRelPerfOverFst f₁ f₂ K.obj)
    (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj) (hp : Spaces.Duality.IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Spaces.Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Spaces.Dqc (pullback f₁ f₂)).ι ⊣ Q)
    (G : (Spaces.Dqc Y₂).FullSubcategory ⥤ (Spaces.Dqc Y₁).FullSubcategory)
    (eG : G ⋙ (Spaces.Dqc _).ι ≅ (Spaces.Dqc _).ι ⋙
      spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (Spaces.BaseChangeAdjoints.rightAdjointKernel (tag08FA B S hS) (tag0E55 B S hS) f₁ f₂ hp
          adjZ K).obj)
    (A : (Spaces.Dqc Y₂).FullSubcategory) (hA : Spaces.DbCoh Y₂ A.obj) :
    Spaces.DbCoh Y₁ (G.obj A).obj := by
  obtain ⟨adj⟩ := (exists_adjunction_rightAdjointKernel B S hS hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K
    hKpc hK₂ hp adjZ).1 (Spaces.BaseChangeAdjoints.transform (tag08F4 B S hS) (tag08F5 B S hS)
      (tag08FA B S hS) (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp.qc hp.qs K) G (Iso.refl _) eG
  exact rightAdjointPreservesDbCoh_unconditional B S hS hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K.obj
      K.property hKpc hK₁
    hK₂ _ (Iso.refl _) G adj A hA

/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`), the
adjunction: in the situation of `dbCoh_obj_of_rightAdjointKernel`, `Φ_K ⊣ Φ_{K^r}` on `D^b_coh`:
for all functors `F`, `G` on `D^b_coh` lifting `Φ_K` and `Φ_{K^r}`, `F ⊣ G`.  The adjunction of
Proposition 9.3 (1) restricted to the full subcategories `D^b_coh ⊆ D_qc`
(`Adjunction.restrictFullyFaithful`). -/
@[paper GL26 "cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh"
  "(adjunction on D^b_coh)"]
theorem exists_adjunction_dbCoh_rightAdjointKernel (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (K : (Spaces.Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : IsPseudoCoherent _ K.obj) (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp : Spaces.Duality.IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Spaces.Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Spaces.Dqc (pullback f₁ f₂)).ι ⊣ Q)
    (F : (Spaces.DbCoh Y₁).FullSubcategory ⥤ (Spaces.DbCoh Y₂).FullSubcategory)
    (G : (Spaces.DbCoh Y₂).FullSubcategory ⥤ (Spaces.DbCoh Y₁).FullSubcategory)
    (eF : F ⋙ (Spaces.DbCoh _).ι ≅ (Spaces.DbCoh _).ι ⋙ transformOver f₁ f₂ K.obj)
    (eG : G ⋙ (Spaces.DbCoh _).ι ≅ (Spaces.DbCoh _).ι ⋙
      spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (Spaces.BaseChangeAdjoints.rightAdjointKernel (tag08FA B S hS) (tag0E55 B S hS) f₁ f₂ hp
          adjZ K).obj) :
    Nonempty (F ⊣ G) := by
  have hY₁ := Spaces.Dbcoh.isNoetherianSpace_of_isProperHom (properNoetherian B S hS) hZ f₁ hS' hf₁
  have hW := Spaces.Dbcoh.isNoetherianSpace_of_isProperHom (properNoetherian B S hS) hZ
    (pullback.fst f₁ f₂) hY₁ (Spaces.Dbcoh.isProperHom_fst hf₂)
  have hp₁ := Spaces.BaseChangeAdjoints.isQcqsHom_fst hZ f₁ f₂ hY₁ hW hf₂
  let F₀ := Spaces.BaseChangeAdjoints.transform (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS)
    (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp.qc hp.qs K
  let G₀ := Spaces.BaseChangeAdjoints.transform (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS)
    (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁.qc hp₁.qs
    (Spaces.BaseChangeAdjoints.rightAdjointKernel (tag08FA B S hS) (tag0E55 B S hS) f₁ f₂ hp adjZ K)
  obtain ⟨adj₀⟩ := (exists_adjunction_rightAdjointKernel B S hS hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K
    hKpc hK₂ hp adjZ).1 F₀ G₀ (Iso.refl _) (Iso.refl _)
  have h₁ : Spaces.DbCoh Y₁ ≤ Spaces.Dqc Y₁ := Spaces.BaseChangeAdjoints.dbCoh_le_dqc
  have h₂ : Spaces.DbCoh Y₂ ≤ Spaces.Dqc Y₂ := Spaces.BaseChangeAdjoints.dbCoh_le_dqc
  exact ⟨adj₀.restrictFullyFaithful (ObjectProperty.fullyFaithfulιOfLE h₁)
    (ObjectProperty.fullyFaithfulιOfLE h₂)
    (((Spaces.Dqc Y₂).fullyFaithfulι.whiskeringRight _).preimageIso eF.symm)
    (((Spaces.Dqc Y₁).fullyFaithfulι.whiskeringRight _).preimageIso eG.symm)⟩

/-- **Lemma 9.5** (`lem:left_adjoint`), unconditional: for `f_i` proper flat over a Noetherian `S'`
and `K` pseudo-coherent and relatively perfect over `Y₁`, `Φ_{K^ℓ} ⊣ Φ_K` on `D_qc` and
`K^ℓ = 𝐑𝓗om(K, p₁^!𝒪_{Y₁})` is bounded pseudo-coherent
(`Spaces.BaseChangeAdjoints.exists_adjunction_leftAdjointKernel` with every premise and input
proved). -/
@[paper GL26 "lem:left_adjoint"]
theorem exists_adjunction_leftAdjointKernel :
    Spaces.BaseChangeAdjoints.LeftAdjointStatement (tag08FA B S hS) (tag0E55 B S hS) :=
  Spaces.BaseChangeAdjoints.exists_adjunction_leftAdjointKernel
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (h08IN := tag08IN B S hS) (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
    (h0CR4 := tag0CR4 B S hS) (h0A8A := tag0A8A B S hS) (hPq := perfectQcoh B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h08FAb := tag08FABound B S hS)
    (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (hsrc := quasiCompactSource B S hS)
    (hN := properNoetherian B S hS) (h08IKp := properness08IK B S hS) (hcoi := coherentOfIso B S hS)
    (hcoz := coherentOfIsZero B S hS) (hO := structureSheafQcoh B S hS) (htr := qcohTruncLE B S hS)
    (h09MB := tag09MB B S hS) (hbd := perfectBoundedAbove B S hS) (h0GFH := tag0GFH B S hS)
    (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS) (h073B := tag073B B S hS)
    (hcounit := openImmersionCounit B S hS) (hres := etaleRestrictionSupport B S hS)
    (hEDS := edsOfComplSubset B S hS) (h08GGu := tag08GGUnit B S hS)
    (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS) (h08FA := tag08FA B S hS)
    (h0E55 := tag0E55 B S hS) (h09JB := tag09JB B S hS) (hGEt := perfectTensorGE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h0GFD := tag0GFD B S hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h515 := fun hZ
        => upperShriekPreservesDplusCohStatement_holds hZ)
    (h53 := isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional)

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`), unconditional: for `t` quasi-affine,
`(K^ℓ)_T ≅ (K_T)^ℓ`, this complex is bounded pseudo-coherent, and `Φ_{K_T^ℓ} ⊣ Φ_{K_T}` on `D_qc`
(`Spaces.BaseChangeAdjoints.leftAdjointKernel_baseChange` with every premise and input proved). -/
@[paper GL26 "prop:left_adjoint_pullback"]
theorem leftAdjointKernel_baseChange :
    Spaces.BaseChangeAdjoints.LeftAdjointKernelBaseChangeStatement (tag08F4 B S hS)
      (tag08FA B S hS) (tag0E55 B S hS) :=
  Spaces.BaseChangeAdjoints.leftAdjointKernel_baseChange
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (h08IN := tag08IN B S hS) (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
    (h0CR4 := tag0CR4 B S hS) (h0A8A := tag0A8A B S hS) (hPq := perfectQcoh B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h08FAb := tag08FABound B S hS)
    (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (hsrc := quasiCompactSource B S hS)
    (hN := properNoetherian B S hS) (h08IKp := properness08IK B S hS) (hcoi := coherentOfIso B S hS)
    (hcoz := coherentOfIsZero B S hS) (hO := structureSheafQcoh B S hS) (htr := qcohTruncLE B S hS)
    (h09MB := tag09MB B S hS) (hbd := perfectBoundedAbove B S hS) (h0GFH := tag0GFH B S hS)
    (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS) (h073B := tag073B B S hS)
    (hcounit := openImmersionCounit B S hS) (hres := etaleRestrictionSupport B S hS)
    (hEDS := edsOfComplSubset B S hS) (h08GGu := tag08GGUnit B S hS)
    (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS) (h08FA := tag08FA B S hS)
    (h0E55 := tag0E55 B S hS) (h09JB := tag09JB B S hS) (hGEt := perfectTensorGE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h0GFD := tag0GFD B S hS) (h08IR := tag08IR B S hS)
    (hA := compIsoAgree B S hS) (h073B2 := tag073BTwo B S hS) (htor := torIndependentOfFlat B S hS)
    (hsymm := torIndependentSymm B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h92 := isIso_relativeDualBaseChange_unconditional B S hS) (h62 :=
        isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional
        B S hS)
    (h44 := fun hZ => quasiAffinePushReflectsBoundedStatement_unconditional hZ) (h515 := fun hZ =>
        upperShriekPreservesDplusCohStatement_holds hZ)
    (h53 := isPseudoCoherentSheafHomObjUpperTimesStatement_unconditional)

end RelativeFM.SpacesVerified.BaseChangeAdjoints
