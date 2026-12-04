/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Conservative
import SpacesVerified.Coherence
import SpacesVerified.Dbcoh
import SpacesVerified.Lemma39
import SpacesVerified.Mates
import SpacesVerified.Perfectness
import SpacesVerified.PerfectLocality
import SpacesVerified.Properness
import SpacesVerified.QuasiPerfect
import SpacesVerified.RelPerfect

/-!
# GL26 §6, unconditional: Lemma 6.14, Proposition 6.15 (1), Theorem 6.16, Corollary 1.4

Lemma 6.14, Proposition 6.15 (1), Theorem 6.16 (without Theorem 1.3) and Corollary 1.4,
(1) ⟹ (2), unconditional: the statements of
`Spaces/Dbcoh/{Reflecting,Lemma614,Theorem616,Corollary14}.lean` that do not use GL26
Theorem 1.3, with every input proved.

## Main results

* the two statement-inputs: `perfOfTensorPointBoundedStatement_holds`
  (`PerfOfTensorPointBoundedStatement`, Proposition 3.12
  (3) ⟹ (1), `perf_of_tensorPointBounded`) and `perfOfFibreBoundedSomeClosedStatement_holds`
  (`PerfOfFibreBoundedSomeClosedStatement`, `Lemma39.perf_of_fibreBoundedSomeClosed`);
  `QuasiAffinePushReflectsBoundedStatement` is
  `quasiAffinePushReflectsBoundedStatement_unconditional`;
* **Proposition 6.15 (1)** (`prop:reflecting_bounded_pseudocoherence_perfectness1`):
  `isRelPerfOver_of_faithfullyFlat_baseChangeKernel_unconditional`;
* **Lemma 6.14** (`lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine`):
  `fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom_unconditional`;
* **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`),
  (1) ⟹ (5) and (1) ⟺ (6), over `Y₁` and `Y₂`:
  `isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres_unconditional`,
  `isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres_unconditional`,
  `isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel_unconditional`,
  `isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel_unconditional`;
* **Corollary 1.4, (1) ⟹ (2)** (`cor:preservation`):
  `transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect_unconditional`.

## Implementation notes

The comparison with GL26 is recorded at the `Spaces` statements (see their docstrings).
Non-vacuity: the hypotheses on spaces and morphisms hold for the base space over an affine locally
Noetherian `S` with all morphisms `𝟙` (`setup_hypotheses_satisfiable_unconditional`: Noetherian,
`𝟙` proper, flat, quasi-affine; `𝟙` is surjective, `Dbcoh.nonVacuity_faithfullyFlat`), and those
on kernels for a zero kernel (`Dbcoh.nonVacuity_isRelPerfOver_of_baseChangeKernel`,
`Dbcoh.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`, which use no input).

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, §6 (Lemma 6.14, Proposition 6.15, Theorem 6.16), Corollary 1.4,
  Proposition 3.12.

## Tags

relative perfectness, Fourier–Mukai transform, faithfully flat base change, quasi-affine,
algebraic spaces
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

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Proposition 3.12, (3) ⟹ (1)** as the statement-input of `Spaces/Properness`, proved
(`perf_of_tensorPointBounded`). -/
theorem perfOfTensorPointBoundedStatement_holds : PerfOfTensorPointBoundedStatement (B := B) (S :=
    S) (hS := hS) :=
  fun hZ hXqc hXqs hE hpc h => perf_of_tensorPointBounded hZ hXqc hXqs hE hpc h

/-- **Proposition 3.12, `prop:perfectness4_some_closed` ⟹ (1)** as the statement-input of
`Spaces/Dbcoh/Reflecting.lean`, proved (`Lemma39.perf_of_fibreBoundedSomeClosed`). -/
theorem perfOfFibreBoundedSomeClosedStatement_holds : PerfOfFibreBoundedSomeClosedStatement B S hS
    :=
  fun hZ _ hXqc hXqs _ hE hpc h =>
    Lemma39.perf_of_fibreBoundedSomeClosed hZ hXqc hXqs hE hpc h

variable {B S hS}

section Cube

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Proposition 6.15 (1)** (`prop:reflecting_bounded_pseudocoherence_perfectness1`),
unconditional (`Dbcoh.isRelPerfOver_of_faithfullyFlat_baseChangeKernel` with its inputs proved): for
`t : T ⟶ S'` flat and surjective
and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, if `L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T` (resp.
`Y₂ ×_{S'} T`), then `K` is relatively perfect over `Y₁` (resp. `Y₂`). -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(1)"]
theorem isRelPerfOver_of_faithfullyFlat_baseChangeKernel_unconditional (ht : IsFlatHom t) (hts :
    IsSurjective B S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hK : Spaces.Dqc _ K) :
    (IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) →
        IsRelPerfOverFst f₁ f₂ K) ∧
      (IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) →
        IsRelPerfOverSnd f₁ f₂ K) :=
  Dbcoh.isRelPerfOver_of_faithfullyFlat_baseChangeKernel (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5
      B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) f₁ f₂ t ht hts hK

/-- **Lemma 6.14** (`lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine`),
unconditional (`Dbcoh.fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom` with its inputs
proved). -/
@[paper GL26 "lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine"]
theorem fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom_unconditional (hZ : B.Contains
    (⊤_ Scheme.{u}))
    (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K) :
    (IsRelPerfOverFst f₁ f₂ K → ∀ A : D B S hS (pullback f₁ t), DbCoh _ A →
        DbCoh (pullback f₂ t) ((fibreTransform f₁ f₂ t K).obj A)) ∧
      (IsRelPerfOverSnd f₁ f₂ K → ∀ A : D B S hS (pullback f₁ t), Spaces.Perf _ A →
        Spaces.Perf (pullback f₂ t) ((fibreTransform f₁ f₂ t K).obj A)) :=
  Dbcoh.fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom (h08F4 := tag08F4 B S hS) (h08F5
      := tag08F5 B S hS)
    (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS) (h08IR := tag08IR B S hS)
    (hIN := tag08IN B S hS) (hZ := hZ) (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h44 :=
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (htor := torIndependentOfFlat B S hS) (hsymm := torIndependentSymm B S hS)
    (hN := properNoetherian B S hS) (h312 := perfOfTensorPointBoundedStatement_holds B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h08IK := tag08IK B S hS)
    (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS)
    (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS)
    f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht hK

end Cube

section Theorem616

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Theorem 6.16, (1) ⟹ (2) ⟹ (3) ⟹ (4) ⟹ (5), over `Y₁`**
(`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), unconditional
(`Dbcoh.isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres` with its inputs proved). -/
theorem isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverFst f₁ f₂ K) :
    (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)) ∧
      ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) :=
  Dbcoh.isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres (hZ := hZ) (h08F4 := tag08F4 B S
      hS) (h08F5 := tag08F5 B S hS)
    (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS) (h08IR := tag08IR B S hS)
    (h08IN := tag08IN B S hS) (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h44 :=
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (htor := torIndependentOfFlat B S hS) (hsymm := torIndependentSymm B S hS)
    (hN := properNoetherian B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS) f₁ f₂ hS' hf₁ hf₂ hfl₂ hK

/-- **Theorem 6.16, (1) ⟹ (2) ⟹ (3) ⟹ (4) ⟹ (5), over `Y₂`**, unconditional
(`Dbcoh.isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres` with its inputs proved). -/
theorem isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverSnd f₁ f₂ K) :
    (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)) ∧
      ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) :=
  Dbcoh.isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres (hZ := hZ) (h08F4 := tag08F4 B S
      hS) (h08F5 := tag08F5 B S hS)
    (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS) (h08IR := tag08IR B S hS)
    (h08IN := tag08IN B S hS) (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h44 :=
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (htor := torIndependentOfFlat B S hS) (hsymm := torIndependentSymm B S hS)
    (hN := properNoetherian B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS) f₁ f₂ hS' hf₁ hfl₁ hf₂ hK

/-- **Theorem 6.16, (1) ⟺ (6), over `Y₁`**, unconditional
(`Dbcoh.isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel` with
its inputs proved). -/
theorem isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel_unconditional (hZ : B.Contains
    (⊤_ Scheme.{u}))
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Spaces.Dqc _ K) :
    IsRelPerfOverFst f₁ f₂ K ↔
      ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
        IsSurjective B S hS t.hom ∧
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
  Dbcoh.isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel (hZ := hZ) (h08F4 := tag08F4 B S
      hS) (h08F5 := tag08F5 B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS)
    (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS) (h08IR := tag08IR B S hS)
    (h08IN := tag08IN B S hS) (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h44 :=
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (htor := torIndependentOfFlat B S hS) (hsymm := torIndependentSymm B S hS)
    (hN := properNoetherian B S hS) f₁ f₂ hS' hf₁ hf₂ hfl₂ hK

/-- **Theorem 6.16, (1) ⟺ (6), over `Y₂`**, unconditional
(`Dbcoh.isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel` with
its inputs proved). -/
theorem isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel_unconditional (hZ : B.Contains
    (⊤_ Scheme.{u}))
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Spaces.Dqc _ K) :
    IsRelPerfOverSnd f₁ f₂ K ↔
      ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
        IsSurjective B S hS t.hom ∧
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
  Dbcoh.isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel (hZ := hZ) (h08F4 := tag08F4 B S
      hS) (h08F5 := tag08F5 B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS)
    (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS) (h08IR := tag08IR B S hS)
    (h08IN := tag08IN B S hS) (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h44 :=
        quasiAffinePushReflectsBoundedStatement_unconditional hZ)
    (htor := torIndependentOfFlat B S hS) (hsymm := torIndependentSymm B S hS)
    (hN := properNoetherian B S hS) f₁ f₂ hS' hf₁ hfl₁ hf₂ hK

end Theorem616

/-- **Corollary 1.4, (1) ⟹ (2)** (`cor:preservation`), unconditional
(`Dbcoh.transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect`
with its inputs proved): for a Noetherian algebraic space `S'`, proper `f_i : Y_i ⟶ S'` and
`E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, if `E` is `p₁`-perfect then `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, and if
`E` is `p₂`-perfect then `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`. -/
theorem transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DminusCoh _ E) :
    (IsRelativelyPerfect (pullback.fst f₁ f₂) E →
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
      (IsRelativelyPerfect (pullback.snd f₁ f₂) E →
        ∀ A : D B S hS Y₁, Spaces.Perf Y₁ A → Spaces.Perf Y₂ ((transformOver f₁ f₂ E).obj A)) :=
  Dbcoh.transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect (h312 :=
      perfOfTensorPointBoundedStatement_holds B S
      hS) (h08F4 := tag08F4 B S hS)
    (h08F5 := tag08F5 B S hS) (h08H4 := pseudoCoherentPullback B S hS)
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
    hZ f₁ f₂ hS' hf₁ hf₂ hE

end RelativeFM.SpacesVerified.Section6
