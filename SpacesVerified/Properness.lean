/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.Perfectness
import SpacesVerified.QuasiPerfect
import SpacesVerified.Detecting
import SpacesVerified.Statements
import SpacesVerified.Supported
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentStalkLocalProperties
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPushforwardCoherentProperSupport
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtalePerfectTensorPseudoCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.Properness.ProperMorphismSupport
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.PseudoCoherentIffCoherentHomology

/-!
# Properness over algebraic spaces, unconditional: GL26 Lemma 5.7, Lemma 6.1, Proposition 6.2 ⇒

Guisado Villalgordo–Lank (GL26), Lemma 5.7 and §6 (`sec:properness`).  The five tagged inputs of
`Spaces/Properness/Inputs.lean` are proved here by the AxiomMath/Stacks declarations they name
(commit `f56a316`).  Then, with every input proved, Lemma 5.7, Lemma 6.1 and the forward
implication of Proposition 6.2 hold.

## Main results

* `properness08IK`, `properness08GK`, `properFiniteTypeSupport`, `coherentFiniteType`,
  `perfectTensorPseudoCoherent`: the five tagged inputs, proved.
* **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`) as stated
  (`isQuasiPerfect_of_isRelativelyPerfect_unconditional :
  IsQuasiPerfectOfIsRelativelyPerfectStatement`), with Proposition 3.12, (3) ⇒ (1)
  (`perf_of_tensorPointBounded`);
* **Lemma 6.1** (`lem:boundedness_via_coaisle`): `exists_isGE_iff_hom_shift_eq_zero_unconditional`,
  and its `D^-` clause
  `exists_isLE_iff_hom_shift_neg_eq_zero_unconditional`;
* **Proposition 6.2** (`prop:stacky_all_coincide`), forward implication with the boundedness:
  `isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_unconditional`.

## Implementation notes

The inputs and the declarations that prove them (in `AlgebraicGeometry.Space.`):

* `Tag08IKInput` (Stacks 08IK): `isPseudoCoherent_iff_isCoherent_homology`;
* `Tag08GKInput` (Stacks 08GK):
  `derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport`;
* `ProperFiniteTypeSupportInput` (Stacks 0CZD, 0CZI): `hasProperSupport_toSheaf_of_isProper`;
* `CoherentFiniteTypeInput` (Stacks 01BV, 07UA): `isFiniteTypeOnSite_of_isCoherentOnSite`;
* `PerfectTensorPseudoCoherentInput` (Stacks 09J9 (2)):
  `isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect`.

The statements are those of `Spaces/Properness/`.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Lemma 5.7, §6 (Lemma 6.1, Proposition 6.2), Proposition 3.12.
* Stacks Project, Tags 01BV, 07UA, 08GK, 08IK, 09J9, 0CZD, 0CZI.

## Tags

proper morphism, relatively perfect, quasi-perfect, bounded coherent, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open RelativeWeakApprox

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `Spaces/Properness/Inputs.lean` -/

/-- **Stacks 08IK**, proved: on a Noetherian algebraic space, pseudo-coherent objects of `D_qc`
are those of `D^-_Coh`. -/
theorem properness08IK : Properness.Tag08IKInput B S hS := by
  intro hZ X hX E
  exact isPseudoCoherent_iff_isCoherent_homology hZ X hX E

section Pushforward

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules

/-- **Stacks 08GK**, proved: `Rf_*` carries `D^b_Coh` with proper support into `D^b_Coh`. -/
theorem properness08GK : Properness.Tag08GKInput B S hS := by
  intro hTop X Y f hf hY E hE hsupp
  exact derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport B S hS hTop f hf hY
    E hE hsupp

end Pushforward

/-- **Stacks 0CZD, 0CZI**, proved: along a proper morphism, a finite type module has proper
support. -/
theorem properFiniteTypeSupport : Properness.ProperFiniteTypeSupportInput B S hS := by
  intro X Y hX hY f hf hproper F _
  exact hasProperSupport_toSheaf_of_isProper B S hS hX hY f hf hproper F

/-- A coherent module on the small étale site is of finite type, proved. -/
theorem coherentFiniteType : Properness.CoherentFiniteTypeInput B S hS := by
  intro X M _
  exact isFiniteTypeOnSite_of_isCoherentOnSite B S hS X M

/-- **Stacks 09J9 (2)** with a perfect factor, proved. -/
theorem perfectTensorPseudoCoherent : Properness.PerfectTensorPseudoCoherentInput B S hS := by
  intro Z E K hE hK
  exact isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect E K hE hK

variable {B S hS}

/-! ### Lemma 5.7 -/

/-- **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`), unconditional, as stated: for a proper
morphism `f : Y ⟶ X` of Noetherian algebraic spaces and a pseudo-coherent `E ∈ D_qc(Y)`, if `E`
is `f`-perfect then `E` is `f`-quasi-perfect
(`Spaces.Properness.isQuasiPerfect_of_isRelativelyPerfect` with
Proposition 3.12, (3) ⇒ (1) and every input proved). -/
@[paper GL26 "lem:f_perf_implies_perf_preserved"]
theorem isQuasiPerfect_of_isRelativelyPerfect_unconditional :
    IsQuasiPerfectOfIsRelativelyPerfectStatement (B := B) (S := S) (hS := hS) :=
  isQuasiPerfect_of_isRelativelyPerfect (@perf_of_tensorPointBounded B S hS) (properness08IK
      B S hS)
    (properness08GK B S hS) (properFiniteTypeSupport B S hS) (coherentFiniteType B S hS)
    (perfectTensorPseudoCoherent B S hS) (tag08FA B S hS) (tag08F5 B S hS)
    (tag08FABound B S hS) (perfectQcoh B S hS) (tag08IN B S hS) (structureSheafQcoh B S hS)
    (affinePushforwardLE B S hS) (pushforwardGE B S hS) (perfectTensorGE B S hS)
    (perfectTensorLE B S hS)

/-! ### Lemma 6.1 -/

section Lemma61

open RelativeFM.Spaces.Supported

attribute [local instance] isTriangulated_qcohDerived' isTriangulated_support'

/-- **Lemma 6.1** (`lem:boundedness_via_coaisle`), unconditional: for `X` quasi-compact
quasi-separated, `T ⊆ |X|` closed with quasi-compact complement, `G` a compact generator of
`D_{qc,T}(X)` and `E ∈ D_{qc,T}(X)`, `E` is bounded below iff `Hom(G[t], E) = 0` for all
`t ≫ 0` (`Spaces.Properness.exists_isGE_iff_hom_shift_eq_zero` with every input proved; the
triangulated-subcategory
instances are those of `SpacesVerified/Supported.lean`). -/
@[paper GL26 "lem:boundedness_via_coaisle" "(main claim)"]
theorem exists_isGE_iff_hom_shift_eq_zero_unconditional (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) {T : Set (points B S hS X.1)}
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G : DqcZ X T) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G) (E : DqcZ X T) :
    (∃ a : ℤ, (stdT X T).IsGE E a) ↔
      ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦t⟧ ⟶ E, f = 0 :=
  exists_isGE_iff_hom_shift_eq_zero X T (tag08F3 B S hS) (supportedDirectSums B S hS) (tag0GFD B S
      hS) (stepInputs B S hS)
    (perfectQcohSupported B S hS) hXqc hZ hXqs hT hTc G hGc hGg E

/-- **Lemma 6.1** (`lem:boundedness_via_coaisle`), the `D^-` clause, unconditional: for `X`
quasi-compact quasi-separated, `G` a compact generator of `D_qc(X)` and `E ∈ D_qc(X)`, `E` is
bounded above iff `Hom(G[-t], E) = 0` for all `t ≫ 0`
(`Spaces.Properness.exists_isLE_iff_hom_shift_neg_eq_zero` with
every input proved). -/
@[paper GL26 "lem:boundedness_via_coaisle" "(last claim)"]
theorem exists_isLE_iff_hom_shift_neg_eq_zero_unconditional (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : DqcZ X Set.univ) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G)
    (E : DqcZ X Set.univ) :
    (∃ b : ℤ, (stdT X Set.univ).IsLE E b) ↔
      ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦-t⟧ ⟶ E, f = 0 :=
  exists_isLE_iff_hom_shift_neg_eq_zero X (tag0AED B S hS) (tag0GFD B S hS) (tag0GFH B S hS)
      (tag09MB B S hS) hXqc hZ
    hXqs G hGc hGg E

end Lemma61

/-! ### Proposition 6.2, forward implication -/

/-- **Proposition 6.2** (`prop:stacky_all_coincide`), forward implication with the boundedness,
unconditional: for a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces and an
`f`-perfect `E ∈ D^-_coh(Y)`, `E` is `f`-quasi-perfect and lies in `D^b_coh(Y)`
(`Spaces.Properness.isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_of_perfOfTensorPointBounded`
with every input proved). -/
theorem isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X)
    (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f) {E : D B S hS Y} (hE : DminusCoh Y E)
    (hrp : Spaces.IsRelativelyPerfect f E) : IsQuasiPerfect f E ∧ DbCoh Y E :=
  isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_of_perfOfTensorPointBounded
      (@perf_of_tensorPointBounded B S hS)
    (properness08IK B S hS) (properness08GK B S hS) (properFiniteTypeSupport B S hS)
    (coherentFiniteType B S hS) (perfectTensorPseudoCoherent B S hS) (tag08FA B S hS)
    (tag08F5 B S hS) (tag08FABound B S hS) (perfectQcoh B S hS) (tag08IN B S hS)
    (structureSheafQcoh B S hS) (affinePushforwardLE B S hS) (pushforwardGE B S hS)
    (perfectTensorGE B S hS) (perfectTensorLE B S hS) hZ f hX hY hf hE hrp

end RelativeFM.SpacesVerified
