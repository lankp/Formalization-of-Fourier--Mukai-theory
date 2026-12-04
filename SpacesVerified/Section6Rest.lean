/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Theorem13

/-!
# GL26 §6 and §1 after Theorem 1.3, unconditional

With Theorem 1.3 (`isRelativelyPerfect_tfae_unconditional`) and Proposition 6.2
(`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional`) proved, the remaining results
of `Spaces/Dbcoh/` hold with every input proved.

## Main results

* **Proposition 6.15 (2), (3)** (`prop:reflecting_bounded_pseudocoherence_perfectness2`, `…3`),
  as stated (`f₁`, `f₂` proper, one of them flat): `isRelPerfOverFst_of_fibres`,
  `isRelPerfOverSnd_of_fibres`, `isRelPerfOverFst_of_closedPoints`,
  `isRelPerfOverSnd_of_closedPoints`;
* **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), all
  conditions, as stated: `tfae_isRelPerfOverFst`, `tfae_isRelPerfOverSnd`;
* **Theorem 1.5** (`introthm:base_change`):
  `isRelPerfOver_baseChangeKernel_tfae_unconditional`;
* **Corollary 6.18** (`cor:noetherian_base_change_for_relative_perfectness`), as stated
  (`Spaces.Statements.IsRelPerfOverBaseChangeKernelStatement`):
  `isRelPerfOver_baseChangeKernel_of_isNoetherianSpace_unconditional`;
* **Corollary 1.4** (`cor:preservation`), both equivalences:
  `isRelativelyPerfect_iff_transformOver_preserves_unconditional`;
* **Proposition 6.8, (2) ⟹ (1)** (`prop:preservation_of_dbcoh`):
  `isRelativelyPerfect_of_transformOver_preserves_dbCoh_unconditional`; Proposition 6.8 as
  stated (both directions): `isRelativelyPerfect_iff_transformOver_preserves_dbCoh_unconditional`.

## Implementation notes

The statements are those of `Spaces/Dbcoh` (copied verbatim; deviations from GL26 are recorded
there).  Non-vacuity: as for `Section6` (`setup_hypotheses_satisfiable_unconditional` and zero
kernels, `Dbcoh.nonVacuity_isRelPerfOver_of_baseChangeKernel`,
`Dbcoh.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`,
`Dbcoh.nonVacuity_transformOver_preserves_dbCoh_of_isZero`).

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, §1 (Theorems 1.3, 1.5, Corollary 1.4) and §6 (Propositions 6.2, 6.8, 6.15,
  Theorem 6.16, Corollary 6.18).

## Tags

relative perfectness, Fourier–Mukai transform, base change, bounded coherent, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Section6

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Theorem 1.5** (`introthm:base_change`) , unconditional
    (`Dbcoh.isRelPerfOver_baseChangeKernel_tfae` with its inputs proved) . -/
@[paper GL26 "introthm:base_change"]
theorem isRelPerfOver_baseChangeKernel_tfae_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] ∧
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] :=
  Dbcoh.isRelPerfOver_baseChangeKernel_tfae (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
      (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
      (hempty := supportEmpty B S hS) (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS)
      (h08IR := tag08IR B S hS) (h08IN := tag08IN B S hS) (h073B := tag073B B S hS)
      (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
      (h44 := quasiAffinePushReflectsBoundedStatement_unconditional hZ) (htor :=
          torIndependentOfFlat B S hS)
      (hsymm := torIndependentSymm B S hS) (hN := properNoetherian B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
      (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS)
      (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S hS)
      (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h08IK :=
          properness08IK B S hS)
      (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
      (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
      (hPq := perfectQcoh B S hS) (hO := structureSheafQcoh B S hS)
      (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
      (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
      (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
      (h08H4 := pseudoCoherentPullback B S hS)
    (hZ := hZ) (S' := S') (Y₁ := Y₁) (Y₂ := Y₂) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
        (hfl₁ := hfl₁) (hf₂ := hf₂) (hfl₂ := hfl₂) (K := K) (hK := hK)

/-- **Corollary 6.18** (`cor:noetherian_base_change_for_relative_perfectness`) , unconditional
    (`Dbcoh.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace` with its inputs proved) . -/
@[paper GL26 "cor:noetherian_base_change_for_relative_perfectness"]
theorem isRelPerfOver_baseChangeKernel_of_isNoetherianSpace_unconditional :
    IsRelPerfOverBaseChangeKernelStatement B S hS :=
  Dbcoh.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace (h08F4 := tag08F4 B S hS) (h08F5 :=
      tag08F5 B S hS) (h08FA := tag08FA B S hS)
      (h08FAb := tag08FABound B S hS) (h08IR := tag08IR B S hS) (hIN := tag08IN B S hS)
      (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
      (h44 := quasiAffinePushReflectsBoundedStatement_unconditional B.contains_terminal) (htor :=
          torIndependentOfFlat B S hS)
      (hsymm := torIndependentSymm B S hS) (hN := properNoetherian B S hS)
      (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
      (hempty := supportEmpty B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
    (hZ := B.contains_terminal)

/-- **Corollary 1.4** (`cor:preservation`) , both equivalences, unconditional
    (`Dbcoh.isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae` with
    Theorem 1.3 and its other inputs proved) . -/
@[paper GL26 "cor:preservation"]
theorem isRelativelyPerfect_iff_transformOver_preserves_unconditional :
    RelativelyPerfectIffPreservesStatement B S hS :=
  Dbcoh.isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae (h312 :=
      Section6.perfOfTensorPointBoundedStatement_holds B S hS)
      (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (h08H4 := pseudoCoherentPullback B S hS)
      (h08IK := tag08IK B S hS) (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS)
      (h08HP := tag08HP B S hS) (h073B := tag073B B S hS)
      (hqcs := openSubspaceQuasiCompact B S hS) (hiso := coherentOfIso B S hS)
      (hle := tensorIsLE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
      (hN := properNoetherian B S hS) (h08GK := properness08GK B S hS)
      (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
      (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS) (h08IN := tag08IN B S hS)
      (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
      (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
      (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS)
      (h13 := isRelativelyPerfect_tfae_unconditional B S hS) (h08F3 := tag08F3 B S hS)
      (hsum := supportedDirectSums B S hS) (h0GFD := tag0GFD B S hS) (I := stepInputs B S hS)
      (hPQs := perfectQcohSupported B S hS) (h54 :=
          boxObjIsCompactGeneratorQcStatement_holds_unconditional)
      (h08I3 := tag08I3Perfect B S hS) (h06 := tag06UQ B S hS)
      (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
      (h09M8 := tag09M8 B S hS) (h09JB := tag09JB B S hS) (h073B2 := tag073BTwo B S hS)
      (hsrc := quasiCompactSource B S hS)


/-- **Proposition 6.8, (2) ⟹ (1)** (`prop:preservation_of_dbcoh`), unconditional:
`isRelativelyPerfect_of_transformOver_preserves_dbCoh_of_isRelativelyPerfectTFAE` with Theorem 1.3
proved
(`isRelativelyPerfect_tfae_unconditional`). -/
theorem isRelativelyPerfect_of_transformOver_preserves_dbCoh_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : Statements.IsNoetherianSpace hZ S') (hf₁ : Statements.IsProperHom f₁)
    (hf₂ : Statements.IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hEq : Spaces.Dqc _ E) (hEpc : IsPseudoCoherent _ E)
    (h2 : ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) :
    Spaces.IsRelativelyPerfect (pullback.fst f₁ f₂) E :=
  isRelativelyPerfect_of_transformOver_preserves_dbCoh_of_isRelativelyPerfectTFAE hZ
      (isRelativelyPerfect_tfae_unconditional B S hS) f₁ f₂ hS'
      hf₁ hf₂
    hEq hEpc h2

/-- **Proposition 6.8** (`prop:preservation_of_dbcoh`), unconditional, as stated: for a
Noetherian algebraic space `S'`, proper morphisms `f_i : Y_i ⟶ S'` and a pseudo-coherent
`E ∈ D_qc(Y₁ ×_{S'} Y₂)`, `E` is `p₁`-perfect iff `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`
(`transformOver_preserves_dbCoh_of_isRelativelyPerfect_unconditional` and
`isRelativelyPerfect_of_transformOver_preserves_dbCoh_unconditional`). -/
@[paper GL26 "prop:preservation_of_dbcoh"]
theorem isRelativelyPerfect_iff_transformOver_preserves_dbCoh_unconditional :
    IsRelativelyPerfectFstIffPreservesDbCohStatement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hf₁ hf₂ _ hEq hEpc =>
    ⟨fun hrel A hA => transformOver_preserves_dbCoh_of_isRelativelyPerfect_unconditional hZ f₁ f₂
        hS' hf₁ hf₂ hEq hEpc hrel A hA,
      fun h2 => isRelativelyPerfect_of_transformOver_preserves_dbCoh_unconditional hZ f₁ f₂ hS' hf₁
          hf₂ hEq hEpc h2⟩

/-! ### Proposition 6.15 (2), (3) and Theorem 6.16

GL26 states these results for `S` Noetherian, `f₁`, `f₂` proper and `f₂` (resp. `f₁`) flat, for
relative perfectness over `Y₁` (resp. over `Y₂`). -/

/-- **Proposition 6.15 (3)** (`prop:reflecting_bounded_pseudocoherence_perfectness3`), over `Y₁`,
unconditional, as stated: let `S'` be a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper,
`f₂ : Y₂ ⟶ S'` proper and flat, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  If every closed point
`p ∈ |S'|` has a representative `t : Spec k ⟶ S'` such that `L(t')^*K` is relatively perfect over
`Y₁ ×_{S'} Spec k`, then `K` is relatively perfect over `Y₁`
(`Dbcoh.isRelPerfOverFst_of_closedFibres` with its
inputs proved). -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(3), over Y₁"]
theorem isRelPerfOverFst_of_closedPoints (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
      IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K)) :
    IsRelPerfOverFst f₁ f₂ K :=
  Dbcoh.isRelPerfOverFst_of_closedFibres
      (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS)
      (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S hS)
      (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h08IK :=
          properness08IK B S hS)
      (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
      (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
      (h08FA := tag08FA B S hS) (h08F5 := tag08F5 B S hS) (h08FAb := tag08FABound B S hS)
      (hPq := perfectQcoh B S hS) (h08IN := tag08IN B S hS) (hO := structureSheafQcoh B S hS)
      (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
      (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
      (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
      (h08H4 := pseudoCoherentPullback B S hS) (hN := properNoetherian B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
    (hZ := hZ) (S' := S') (Y₁ := Y₁) (Y₂ := Y₂) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
      (hf₂ := hf₂) (hfl₂ := hfl₂) (K := K) (hK := hK) (h := h)

/-- **Proposition 6.15 (3)** (`prop:reflecting_bounded_pseudocoherence_perfectness3`), over `Y₂`,
unconditional, as stated: as `isRelPerfOverFst_of_closedPoints`, with `f₁` proper and flat,
`f₂` proper, and relative perfectness over `Y₂ ×_{S'} Spec k` and over `Y₂`
(`Dbcoh.isRelPerfOverSnd_of_closedFibres` with its inputs proved). -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(3), over Y₂"]
theorem isRelPerfOverSnd_of_closedPoints (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K)) :
    IsRelPerfOverSnd f₁ f₂ K :=
  Dbcoh.isRelPerfOverSnd_of_closedFibres
      (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS)
      (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S hS)
      (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h08IK :=
          properness08IK B S hS)
      (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
      (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
      (h08FA := tag08FA B S hS) (h08F5 := tag08F5 B S hS) (h08FAb := tag08FABound B S hS)
      (hPq := perfectQcoh B S hS) (h08IN := tag08IN B S hS) (hO := structureSheafQcoh B S hS)
      (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
      (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
      (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
      (h08H4 := pseudoCoherentPullback B S hS) (hN := properNoetherian B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
    (hZ := hZ) (S' := S') (Y₁ := Y₁) (Y₂ := Y₂) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
      (hfl₁ := hfl₁) (hf₂ := hf₂) (K := K) (hK := hK) (h := h)

/-- **Proposition 6.15 (2)** (`prop:reflecting_bounded_pseudocoherence_perfectness2`), over `Y₁`,
unconditional, as stated: let `S'` be a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper,
`f₂ : Y₂ ⟶ S'` proper and flat, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  If `L(t')^*K` is relatively
perfect over `Y₁ ×_{S'} Spec k` for every morphism `t : Spec k ⟶ S'` from a field, then `K` is
relatively perfect over `Y₁`.  Every point has a representative, so this is a case of (3)
(`isRelPerfOverFst_of_closedPoints`). -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(2), over Y₁"]
theorem isRelPerfOverFst_of_fibres (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
      (baseChangeKernel f₁ f₂ x.hom K)) :
    IsRelPerfOverFst f₁ f₂ K :=
  isRelPerfOverFst_of_closedPoints hZ f₁ f₂ hS' hf₁ hf₂ hfl₂ hK fun p _ =>
    (Perfectness.exists_represents p).imp fun x hx => ⟨hx, h x⟩

/-- **Proposition 6.15 (2)** (`prop:reflecting_bounded_pseudocoherence_perfectness2`), over `Y₂`,
unconditional, as stated: as `isRelPerfOverFst_of_fibres`, with `f₁` proper and flat, `f₂`
proper, and relative perfectness over `Y₂` (a case of `isRelPerfOverSnd_of_closedPoints`). -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(2), over Y₂"]
theorem isRelPerfOverSnd_of_fibres (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
      (baseChangeKernel f₁ f₂ x.hom K)) :
    IsRelPerfOverSnd f₁ f₂ K :=
  isRelPerfOverSnd_of_closedPoints hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hK fun p _ =>
    (Perfectness.exists_represents p).imp fun x hx => ⟨hx, h x⟩

/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), over `Y₁`,
unconditional, as stated: let `S'` be a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper,
`f₂ : Y₂ ⟶ S'` proper and flat, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The six conditions of the
theorem for `Y₁` are equivalent, in GL26's order
(`Dbcoh.isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae` with its inputs
proved). -/
@[paper GL26 "thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine" "(over Y₁)"]
theorem tfae_isRelPerfOverFst (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)] :=
  Dbcoh.isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae
      (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
      (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
      (hempty := supportEmpty B S hS) (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS)
      (h08IR := tag08IR B S hS) (h08IN := tag08IN B S hS) (h073B := tag073B B S hS)
      (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
      (h44 := quasiAffinePushReflectsBoundedStatement_unconditional hZ) (htor :=
          torIndependentOfFlat B S hS)
      (hsymm := torIndependentSymm B S hS) (hN := properNoetherian B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
      (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS)
      (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S hS)
      (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h08IK :=
          properness08IK B S hS)
      (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
      (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
      (hPq := perfectQcoh B S hS) (hO := structureSheafQcoh B S hS)
      (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
      (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
      (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
      (h08H4 := pseudoCoherentPullback B S hS)
    (hZ := hZ) (S' := S') (Y₁ := Y₁) (Y₂ := Y₂) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
      (hf₂ := hf₂) (hfl₂ := hfl₂) (K := K) (hK := hK)

/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), over `Y₂`,
unconditional, as stated: as `tfae_isRelPerfOverFst`, with `f₁` proper and flat and `f₂` proper,
for relative perfectness over `Y₂` (`Dbcoh.isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae` with
its inputs proved). -/
@[paper GL26 "thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine" "(over Y₂)"]
theorem tfae_isRelPerfOverSnd (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)] :=
  Dbcoh.isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae
      (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
      (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
      (hempty := supportEmpty B S hS) (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS)
      (h08IR := tag08IR B S hS) (h08IN := tag08IN B S hS) (h073B := tag073B B S hS)
      (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
      (h44 := quasiAffinePushReflectsBoundedStatement_unconditional hZ) (htor :=
          torIndependentOfFlat B S hS)
      (hsymm := torIndependentSymm B S hS) (hN := properNoetherian B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
      (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S hS)
      (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S hS)
      (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h08IK :=
          properness08IK B S hS)
      (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
      (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
      (hPq := perfectQcoh B S hS) (hO := structureSheafQcoh B S hS)
      (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
      (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
      (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
      (h08H4 := pseudoCoherentPullback B S hS)
    (hZ := hZ) (S' := S') (Y₁ := Y₁) (Y₂ := Y₂) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
      (hfl₁ := hfl₁) (hf₂ := hf₂) (K := K) (hK := hK)

end RelativeFM.SpacesVerified.Section6
