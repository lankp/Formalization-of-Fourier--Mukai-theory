/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Section6Rest
import SpacesVerified.Lemma67
import SpacesVerified.BoxGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso

/-!
# GL26 Lemma 8.3 and Proposition 12.8, unconditional (item 17 (a))

Guisado Villalgordo–Lank (GL26): the inputs of `Spaces/Reflexive` and `Spaces/Locus` are proved,
and with them **Lemma 8.3** (`lem:derived_reflexive_by_covers`), (1) ⟺ (3) ⟺ (4), and
**Proposition 12.8** (`prop:relatively_perfect_locus`) hold unconditionally.

## Main results

* `etalePullbackSheafHom : Reflexive.EtalePullbackSheafHomInput` (étale pullback commutes with
  `R𝓗om`), proved: AxiomMath's `isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`;
* `perfectLocusIsOpenStatement_unconditional : Locus.PerfectLocusIsOpenStatement` (GL26
  Lemma 6.7), proved: `isOpen_setOf_exists_represents_perf_pull` (`SpacesVerified/Lemma67.lean`);
* `quasiAffinePushConservativeStatement_unconditional`
  (`Conservative.QuasiAffinePushConservativeStatement`) (GL26 Lemma 3.2), proved:
  `isZero_of_isZero_push_of_isQuasiAffineHom_unconditional` (`SpacesVerified/Conservative.lean`);
* **Lemma 8.3** (`lem:derived_reflexive_by_covers`), (1) ⟺ (3) ⟺ (4):
  `tfae_isDerivedReflexive_pull_unconditional`
  ((2) ⟹ (1) and all four conditions: `SpacesVerified/Reflexive/Lemma83.lean`);
* **Proposition 12.8** (`prop:relatively_perfect_locus`): `isOpen_relPerfLocusFst` (over `Y₁`,
  `f₂` flat) and `isOpen_relPerfLocusSnd` (over `Y₂`, `f₁` flat).

## Implementation notes

Statements copied verbatim from `Spaces/Reflexive/Lemma83.lean`,
`Spaces/Locus/Proposition128.lean` (inputs passed by name).  Non-vacuity: those of the `Spaces`
files (`Spaces/Reflexive/NonVacuity.lean`, `Spaces/Locus`), whose hypotheses on spaces are met by
`setup_hypotheses_satisfiable_unconditional`.

## References

* GL26 Lemmas 3.2, 6.7, 8.3, Proposition 12.8.

## Tags

derived reflexivity, relatively perfect locus, openness, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.Section6

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported RelativeFM.Spaces.Reflexive
  RelativeFM.Spaces.Locus

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Inputs

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Étale pullback commutes with `R𝓗om`, proved: AxiomMath's
`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`. -/
theorem etalePullbackSheafHom : Reflexive.EtalePullbackSheafHomInput B S hS :=
  fun a ha M K => isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale a ha M K

/-- **Lemma 6.7** (`lem:perfect_locus_open`) as the statement-input of `Spaces/Locus`, proved
(`isOpen_setOf_exists_represents_perf_pull`). -/
theorem perfectLocusIsOpenStatement_unconditional : Locus.PerfectLocusIsOpenStatement B S hS :=
  fun hZ _ hN _ hE => Lemma67.isOpen_setOf_exists_represents_perf_pull hZ hN hE

/-- **Lemma 3.2** (`lem:quasi-affine_is_conservative`) as the statement-input of
`Spaces/Conservative`, proved (`isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`). -/
theorem quasiAffinePushConservativeStatement_unconditional :
    Conservative.QuasiAffinePushConservativeStatement B S hS :=
  fun hZ _ _ f hf hYqc hYqs hXqs E hE h => isZero_of_isZero_push_of_isQuasiAffineHom_unconditional
      hZ f hf hYqc hYqs hXqs E hE h

end Inputs

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 8.3** (`lem:derived_reflexive_by_covers`), (1) ⟺ (3) ⟺ (4), unconditional
(`Reflexive.tfae_isDerivedReflexive_pull` with its inputs proved). -/
theorem tfae_isDerivedReflexive_pull_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) {E A : D B S hS X}
    (hE : DbCoh X E) (hA : DbCoh X A) (hEb : IsBoundedPseudoCoherent E)
    (hDb : IsBoundedPseudoCoherent (sheafHomObj E A)) :
    List.TFAE
      [IsDerivedReflexive E A,
        ∀ (U : BigFppfOver B S hS)
          (s : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X), IsEtale B S hS s.hom →
          IsDerivedReflexive ((pull s).obj E) ((pull s).obj A),
        ∃ (U : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X),
          IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A)] :=
  Reflexive.tfae_isDerivedReflexive_pull (hbr := pullTensorBraiding B S hS) (het :=
      etalePullbackSheafHom B S hS)
    (hex := flatPullbackExact B S hS) (hpc := pseudoCoherentPullback B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS) (h06UQ := tag06UQ B S hS)
    (h0A8A := tag0A8A B S hS)
    (hZ := hZ) (X := X) (hX := hX) (E := E) (A := A) (hE := hE) (hA := hA) (hEb := hEb) (hDb := hDb)

/-- **Proposition 12.8** (`prop:relatively_perfect_locus`), over `Y₁`, unconditional: let `S'` be
a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper, `f₂ : Y₂ ⟶ S'` proper and flat and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The set of `p ∈ |S'|` such that `L(t')^*K` is relatively perfect over
`Y₁ ×_{S'} Spec k`, for a representative `t : Spec k ⟶ S'` of `p`, is open
(`Locus.isOpen_relPerfLocusFst` with its inputs proved). -/
@[paper GL26 "prop:relatively_perfect_locus" "(over Y₁)"]
theorem isOpen_relPerfLocusFst (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) :
    IsOpen (relPerfLocusFst f₁ f₂ K) :=
  Locus.isOpen_relPerfLocusFst (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S
      hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h67 :=
        perfectLocusIsOpenStatement_unconditional B S hS)
    (h32 := quasiAffinePushConservativeStatement_unconditional B S hS) (h08IK := properness08IK B S
        hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
    (h08F4 := tag08F4 B S hS) (h08FA := tag08FA B S hS) (h08F5 := tag08F5 B S hS)
    (hPq := perfectQcoh B S hS)
    (hO := structureSheafQcoh B S hS)
    (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (hN := properNoetherian B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS) (hex := flatPullbackExact B S hS)
    (hqcO := openSubspaceQuasiCompact B S hS)
    (h06 := tag06UQ B S hS) (h09M8 := tag09M8 B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsuppT := supportTriangulated B S hS) (h08F3 := tag08F3 B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0GFD := tag0GFD B S hS)
    (h54 := boxObjIsCompactGeneratorQcStatement_holds_unconditional hZ) (h09JB := tag09JB B S hS)
    (hZ := hZ) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁) (hf₂ := hf₂) (hfl₂ := hfl₂)
    (hK := hK)

/-- **Proposition 12.8** (`prop:relatively_perfect_locus`), over `Y₂`, unconditional: let `S'` be
a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper and flat, `f₂ : Y₂ ⟶ S'` proper and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The set of `p ∈ |S'|` such that `L(t')^*K` is relatively perfect over
`Y₂ ×_{S'} Spec k`, for a representative `t : Spec k ⟶ S'` of `p`, is open
(`Locus.isOpen_relPerfLocusSnd` with its inputs proved). -/
@[paper GL26 "prop:relatively_perfect_locus" "(over Y₂)"]
theorem isOpen_relPerfLocusSnd (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) :
    IsOpen (relPerfLocusSnd f₁ f₂ K) :=
  Locus.isOpen_relPerfLocusSnd (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S
      hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h67 :=
        perfectLocusIsOpenStatement_unconditional B S hS)
    (h32 := quasiAffinePushConservativeStatement_unconditional B S hS) (h08IK := properness08IK B S
        hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
    (h08F4 := tag08F4 B S hS) (h08FA := tag08FA B S hS) (h08F5 := tag08F5 B S hS)
    (hPq := perfectQcoh B S hS)
    (hO := structureSheafQcoh B S hS)
    (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (hN := properNoetherian B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS) (hex := flatPullbackExact B S hS)
    (hqcO := openSubspaceQuasiCompact B S hS)
    (h06 := tag06UQ B S hS) (h09M8 := tag09M8 B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsuppT := supportTriangulated B S hS) (h08F3 := tag08F3 B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0GFD := tag0GFD B S hS)
    (h54 := boxObjIsCompactGeneratorQcStatement_holds_unconditional hZ) (h09JB := tag09JB B S hS)
    (hZ := hZ) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁) (hfl₁ := hfl₁) (hf₂ := hf₂)
    (hK := hK)

end RelativeFM.SpacesVerified.Section6
