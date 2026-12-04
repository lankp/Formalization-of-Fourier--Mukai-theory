/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.Conservative
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.Perfectness
import SpacesVerified.QuasiPerfect
import SpacesVerified.Statements
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PseudoCoherenceAndTorAmplitudeGeneral
import StacksFrontier.AlgebraicGeometry.Spaces.FlatSurjectiveMonomorphism
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectEtaleLocalSliceRestriction
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.FpqcDescent
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherentCohomologyUnconditional

/-!
# Locality of perfectness over algebraic spaces, unconditional: GL26 Lemmas 3.5, 3.7, 3.8

Guisado Villalgordo–Lank (GL26), §3.  The five tagged inputs of
`Spaces/PerfectLocality/Inputs.lean` are proved here by the AxiomMath/Stacks declarations they
name (commit `f56a316`).

Then **Lemma 3.5** (`lem:perf_pullback_characterize`; its second claim is
`perf_of_perf_pull_of_etale_surjective`), **Lemma 3.7**
(`lem:pseudocoherence_affine_faithfully_flat_cover`, pseudo-coherence; its second claim is
`isPseudoCoherent_of_pull_of_flat_surjective`) and **Lemma 3.8**
(`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`) with every input proved; the
statements are those of `Spaces/PerfectLocality/`.

**Proposition 3.12**, (5) ⇒ (1) (`perf_of_fibreBoundedSome`, by Lemma 3.8) and
the **last claim** (`perf_of_perf_pull_of_flat_surjective`): for `f` flat and surjective between
Noetherian algebraic spaces, `Lf^*E` perfect implies `E` perfect.  As in GL26, it is proved by
Lemmas 3.7 and 2.15 and Proposition 3.12, (5) ⇒ (1).

## Main results

* `perfectEtaleCovering`, `pseudoCoherentPullback`, `tag0DL1`, `fpqcOfFlatSurjective`,
  `tag08JL`: the five tagged inputs, proved.
* `perf_iff_exists_isEtalePresentation_perf_pull_unconditional`,
  `perf_iff_forall_isEtalePresentation_perf_pull_unconditional`: Lemma 3.5, `E` is perfect iff
  `Ls^*E` is perfect for some (every) étale presentation `s : U ⟶ X`.
* `perf_of_perf_pull_of_etale_surjective`: Lemma 3.5, second claim.
* `isPseudoCoherent_pull`, `perf_pull`: Lemma 3.7, first claim (`Lf^*` preserves
  pseudo-coherence and perfectness).
* `isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional`: Lemma 3.7, the Noetherian case, as
  an equivalence.
* `isPseudoCoherent_of_pull_of_flat_surjective`: Lemma 3.7, second claim.
* `exists_dbCoh_pull_iff_forall_dbCoh_pull_unconditional`: Lemma 3.8.
* `perf_of_fibreBoundedSome`: Proposition 3.12, (5) ⇒ (1).
* `perf_of_perf_pull_of_flat_surjective`: Proposition 3.12, last claim.

## Implementation notes

The inputs and the declarations that prove them (in `AlgebraicGeometry.Space.`):

* `PerfectEtaleCoveringInput` (Stacks 08G5, 04LX): `isPerfect_of_isEtaleCovering`;
* `PseudoCoherentPullbackInput` (Stacks 08H4):
  `isPseudoCoherent_smallEtaleDerivedModulePullback`;
* `Tag0DL1Input` (Stacks 0DL1):
  `isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering`;
* `FpqcOfFlatSurjectiveInput` (Stacks 03MQ):
  `isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective`;
* `Tag08JLInput` (Stacks 08JL): `derivedCategoryB_of_isPseudoCoherent_unconditional`.

`Tag0DL1Input` and `FpqcOfFlatSurjectiveInput` state AxiomMath's theorems with the index universe
set to `0`; the discharges are AxiomMath's theorems at that universe.

Non-vacuity: `perf_iff_exists_isEtalePresentation_perf_pull_unconditional_nonVacuity`,
`isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional_nonVacuity`.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, §3 (Lemmas 3.5, 3.7, 3.8, Proposition 3.12; Lemma 2.15).
* Stacks Project, Tags 03MQ, 04LX, 08G5, 08H4, 08JL, 0DL1.

## Tags

perfect complex, pseudo-coherent, étale local, fpqc descent, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.PerfectLocality ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `Spaces/PerfectLocality/Inputs.lean` -/

/-- **Stacks 08G5, 04LX**, proved: perfectness is étale local. -/
theorem perfectEtaleCovering : PerfectLocality.PerfectEtaleCoveringInput B S hS := by
  intro I X Yi f hcov E hE
  exact AlgebraicGeometry.Space.isPerfect_of_isEtaleCovering B S hS Yi f hcov E hE

/-- **Stacks 08H4** for spaces, proved: derived pullback preserves pseudo-coherence. -/
theorem pseudoCoherentPullback : PerfectLocality.PseudoCoherentPullbackInput B S hS := by
  intro X Y f E hE
  exact AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback f E hE

/-- **Stacks 0DL1**, proved: pseudo-coherence descends along fpqc coverings. -/
theorem tag0DL1 : PerfectLocality.Tag0DL1Input B S hS := by
  intro I X Xi f hf E hE m
  exact AlgebraicGeometry.Space.isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering
    B S hS f hf E hE m

/-- **Stacks 03MQ**, proved: a quasi-compact flat surjection is an fpqc covering. -/
theorem fpqcOfFlatSurjective : PerfectLocality.FpqcOfFlatSurjectiveInput B S hS := by
  intro X Y f I _ hqc hflat hsurj
  exact AlgebraicGeometry.Space.isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective B S hS f
    hqc hflat hsurj

/-- **Stacks 08JL**, proved: a pseudo-coherent object has quasi-coherent cohomology. -/
theorem tag08JL : PerfectLocality.Tag08JLInput B S hS := by
  intro F hF E hE
  exact AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent_unconditional B S hS F hF E hE

variable {B S hS}

/-! ### Lemma 3.5 -/

/-- **Lemma 3.5** (`lem:perf_pullback_characterize`), unconditional: for `X` quasi-compact
quasi-separated, `E` is perfect iff `Ls^*E` is perfect for some étale presentation `s : U ⟶ X`
(`Spaces.PerfectLocality.perf_iff_exists_isEtalePresentation_perf_pull` with 08G5 and 08H6 proved).
-/
@[paper GL26 "lem:perf_pullback_characterize" "(first claim)"]
theorem perf_iff_exists_isEtalePresentation_perf_pull_unconditional (hZ : B.Contains (⊤_
    Scheme.{u})) {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E : D B S hS X) :
    Spaces.Perf X E ↔ ∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
      IsEtalePresentation s ∧ Spaces.Perf U ((pull s).obj E) :=
  PerfectLocality.perf_iff_exists_isEtalePresentation_perf_pull (perfectEtaleCovering B S hS)
      (perfectPullback B S hS) hZ
    (tag073B B S hS) (tag073BTwo B S hS) hXqc hXqs E

/-- **Lemma 3.5** (`lem:perf_pullback_characterize`), the "every presentation" form,
unconditional. -/
theorem perf_iff_forall_isEtalePresentation_perf_pull_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (E : D B S hS X) :
    Spaces.Perf X E ↔ ∀ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
      IsEtalePresentation s → Spaces.Perf U ((pull s).obj E) :=
  PerfectLocality.perf_iff_forall_isEtalePresentation_perf_pull (perfectEtaleCovering B S hS)
      (perfectPullback B S hS) hZ
    (tag073B B S hS) (tag073BTwo B S hS) hXqc hXqs E

/-- **Lemma 3.5** (`lem:perf_pullback_characterize`), second claim ("Moreover"), unconditional:
for any algebraic space `X`, any étale surjective morphism `s : U ⟶ X` and any `E ∈ D(X)`, if
`Ls^*E` is perfect then `E` is perfect
(`Spaces.PerfectLocality.perf_of_perf_pull_of_isEtale_of_isSurjective` with the descent of
perfectness along étale coverings proved). -/
@[paper GL26 "lem:perf_pullback_characterize" "(second claim)"]
theorem perf_of_perf_pull_of_etale_surjective {U X : AlgebraicSpaces B S hS} (s : U ⟶ X)
    (hs : IsEtale B S hS s.hom) (hsurj : IsSurjective B S hS s.hom) (E : D B S hS X)
    (h : Spaces.Perf U ((pull s).obj E)) : Spaces.Perf X E :=
  PerfectLocality.perf_of_perf_pull_of_isEtale_of_isSurjective (perfectEtaleCovering B S hS) s hs
    hsurj E h

/-! ### Lemma 3.7 -/

/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), first claim,
pseudo-coherence, unconditional: for every morphism `f : Y ⟶ X` of algebraic spaces and every
pseudo-coherent `E ∈ D(X)`, `Lf^*E` is pseudo-coherent (Stacks 08H4 for spaces,
`pseudoCoherentPullback`). -/
@[paper GL26
  "lem:pseudocoherence_affine_faithfully_flat_cover" "(first claim, pseudo-coherence)"]
theorem isPseudoCoherent_pull {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS X}
    (hE : IsPseudoCoherent X E) : IsPseudoCoherent Y ((pull f).obj E) :=
  pseudoCoherentPullback B S hS f E hE

/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), first claim,
perfectness, unconditional: for every morphism `f : Y ⟶ X` of algebraic spaces and every perfect
`E ∈ D(X)`, `Lf^*E` is perfect (Stacks 08H6, `perfectPullback`). -/
@[paper GL26 "lem:pseudocoherence_affine_faithfully_flat_cover" "(first claim, perfectness)"]
theorem perf_pull {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS X}
    (hE : Spaces.Perf X E) : Spaces.Perf Y ((pull f).obj E) :=
  perfectPullback B S hS f E hE

/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), pseudo-coherence, the
Noetherian case, unconditional: for `f : Y ⟶ X` a flat surjective morphism of Noetherian
algebraic spaces and `E ∈ D_qc(X)`, `E` is pseudo-coherent iff `Lf^*E` is
(`Spaces.PerfectLocality.isPseudoCoherent_iff_isPseudoCoherent_pull` with 0DL1, 03MQ, 08FU, 08H4 and
073B proved).  The second
claim of Lemma 3.7 in general (`f` flat, surjective and quasi-compact) is
`PerfectLocality.isPseudoCoherent_of_isPseudoCoherent_pull`. -/
@[paper GL26 "lem:pseudocoherence_affine_faithfully_flat_cover" "Noetherian, as an equivalence"]
theorem isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y) (f : Y ⟶ X) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (hE : Spaces.Dqc X E) :
    IsPseudoCoherent X E ↔ IsPseudoCoherent Y ((pull f).obj E) :=
  PerfectLocality.isPseudoCoherent_iff_isPseudoCoherent_pull (tag0DL1 B S hS) (fpqcOfFlatSurjective
      B S hS)
    (pseudoCoherentPullback B S hS) (tag073B B S hS) hZ hX hY f hf hs E hE

/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), second claim,
unconditional: for `f : Y ⟶ X` flat, surjective and quasi-compact and `E ∈ D_qc(X)`, if `Lf^*E` is
pseudo-coherent then so is `E` (`Spaces.PerfectLocality.isPseudoCoherent_of_isPseudoCoherent_pull`
with Stacks 0DL1 and 03MQ proved). -/
@[paper GL26 "lem:pseudocoherence_affine_faithfully_flat_cover" "(second claim)"]
theorem isPseudoCoherent_of_pull_of_flat_surjective {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (hqc : IsQuasiCompact B S hS f.hom)
    (E : D B S hS X) (hE : Spaces.Dqc X E) (h : IsPseudoCoherent Y ((pull f).obj E)) :
    IsPseudoCoherent X E :=
  PerfectLocality.isPseudoCoherent_of_isPseudoCoherent_pull (tag0DL1 B S hS)
    (fpqcOfFlatSurjective B S hS) f hf hs hqc E hE h

/-! ### Lemma 3.8 -/

/-- **Lemma 3.8** (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`),
unconditional: for `E` pseudo-coherent and a point `p`, `Li^*E ∈ D^b_coh` for some representative
`i` of `p` iff for every representative
(`Spaces.PerfectLocality.exists_dbCoh_pull_iff_forall_dbCoh_pull` with its inputs proved).
-/
@[paper GL26 "lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class"]
theorem exists_dbCoh_pull_iff_forall_dbCoh_pull_unconditional {X : AlgebraicSpaces B S hS} (p : Pts
    X) (E : D B S hS X)
    (hE : IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ t : Representative X, t.Represents p → DbCoh t.space ((pull t.hom).obj E) :=
  PerfectLocality.exists_dbCoh_pull_iff_forall_dbCoh_pull (flatPullbackExact B S hS)
      (flatPullbackSupport B S hS)
    (supportEmpty B S hS) (flatOfSmooth B S hS) (tag08F4 B S hS) (pseudoCoherentPullback B S hS)
    (tag08JL B S hS) p E hE

/-! ### Proposition 3.12, (5) ⇒ (1), and its last claim -/

/-- **Proposition 3.12, (5) ⇒ (1)** (`prop:perfectness4_some` ⇒ `prop:perfectness1`),
unconditional: for `X` quasi-compact and `E ∈ D^b_qc(X)` pseudo-coherent, if every point of `X`
has a representative `i` with `Li^*E ∈ D^b_qc(Spec k)`, then `E` is perfect.  As in GL26: Lemma
3.8 gives (5) ⇒ (4), and (4) ⇒ (1) holds for quasi-compact `X`
(`perf_of_fibreBounded`). -/
theorem perf_of_fibreBoundedSome {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : IsPseudoCoherent X E) (h : Perfectness.FibreBoundedSome X E) : Spaces.Perf X E := by
  refine perf_of_fibreBounded hXqc hE hpc fun x => ?_
  obtain ⟨i, hi, hib⟩ := h x.point
  exact ((exists_dbCoh_pull_iff_forall_dbCoh_pull_unconditional x.point E hpc).1
    ⟨i, hi, hib, pseudoCoherentPullback B S hS i.hom E hpc⟩ x rfl).1

/-- **Proposition 3.12, last claim** (`prop:perfectness`), unconditional: for a flat surjective
morphism `f : Y ⟶ X` of Noetherian algebraic spaces and `E ∈ D_qc(X)`, if `Lf^*E` is perfect,
then `E` is perfect.

GL26's proof: `f` is quasi-compact (Stacks 073B), so `E` is pseudo-coherent by Lemma 3.7
(`isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional`).  The perfect complex `Lf^*E` on the
quasi-compact `Y` has bounded
cohomology (Proposition 3.12, (1) ⇒ (2), applied to `𝒪_Y`), so `E ∈ D^b_qc(X)` by Lemma 2.15
(`f` flat and surjective).  For `p ∈ |X|`, a point `q ∈ |Y|` with `f(q) = p` and a
representative `y` of `q` give the representative `f ∘ y` of `p`, and
`L(f ∘ y)^*E ≅ Ly^*Lf^*E ∈ D^b_qc(Spec k)` (Proposition 3.12, (1) ⇒ (4), on `Y`).  So (5) ⇒ (1)
(`perf_of_fibreBoundedSome`) shows that `E` is perfect. -/
@[paper GL26 "prop:perfectness" "(last claim)"]
theorem perf_of_perf_pull_of_flat_surjective (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y)
    (f : Y ⟶ X) (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X)
    (hE : Spaces.Dqc X E) (h : Spaces.Perf Y ((pull f).obj E)) : Spaces.Perf X E := by
  have hpcY : IsPseudoCoherent Y ((pull f).obj E) :=
    RingedSite.isPseudoCoherent_of_isPerfect_general _ h
  have hpc : IsPseudoCoherent X E := (isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional hZ hX
      hY f hf hs E hE).2 hpcY
  have hbY : Dbqc Y ((pull f).obj E) :=
    Perfectness.dbqc_of_iso ((smallEtaleDerivedTensorProduct B S hS Y).unitIso _)
      ((hasFiniteFlatDimension_of_perf_unconditional hY.1 h).2 _
        (Perfectness.dbqc_unitD (structureSheafQcoh B S hS) Y))
  have hb : Dbqc X E := RelPerfect.dbqc_of_dbqc_pull (flatPullbackExact B S hS)
    (flatPullbackSupport B S hS) (supportEmpty B S hS) f hf hs hE hbY
  have hfibY : Perfectness.FibreBounded Y ((pull f).obj E) :=
    (perf_iff_fibreBounded hZ hY.1 hY.2.1 hbY hpcY).1 h
  refine perf_of_fibreBoundedSome hX.1 hb hpc fun p => ?_
  obtain ⟨Q, hQ⟩ := hs p
  obtain ⟨q, rfl⟩ := Quot.exists_rep Q
  let q' : Representative X := q.map B S hS Y.1 f.hom
  have hq' : q'.hom = Representative.hom q ≫ f := FieldValuedPoint.toSpace_map X f q
  exact ⟨q', hQ, Perfectness.dbqc_of_iso (eqToIso (congrArg (fun g => (pull g).obj E) hq') ≪≫
    ((BaseChange.pullComp B S hS (Representative.hom q) f).app E)).symm (hfibY q)⟩

/-! ### Non-vacuity -/

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.5**, unconditional
(`Spaces.PerfectLocality.nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull`). -/
theorem perf_iff_exists_isEtalePresentation_perf_pull_unconditional_nonVacuity (hZ : B.Contains (⊤_
    Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (baseSpace B S hS).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1 ∧
      (∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ baseSpace B S hS), IsEtalePresentation s) ∧
      Spaces.Perf (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) :=
  PerfectLocality.nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull B S hS
      (affineQuasiSeparated B S hS) (tag073B B S hS)
    (tag073BTwo B S hS) hZ

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.7**, unconditional
(`Spaces.PerfectLocality.nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull`). -/
theorem isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional_nonVacuity (hZ : B.Contains (⊤_
    Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsNoetherianSpace hZ (baseSpace B S hS) ∧ IsFlatHom (𝟙 (baseSpace B S hS)) ∧
      IsSurjective B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom ∧
      Spaces.Dqc (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) ∧
      IsPseudoCoherent (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) ∧
      Spaces.Perf (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) :=
  PerfectLocality.nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull B S hS (affineQuasiSeparated
      B S hS) (flatOfSmooth B S hS) hZ

end RelativeFM.SpacesVerified
