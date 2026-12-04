/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Reflexive.Lemma83
import Spaces.Reflexive.Involution
import Spaces.Duality.NonVacuity
import Spaces.PerfectLocality.NonVacuity

/-!
# Non-vacuity of GL26 Definition 8.1 and of the hypotheses of Lemmas 8.3 and 8.5

CLAUDE.md, verification step 5: the notions and hypotheses of `Spaces/Reflexive/` are
satisfiable.

* **Definition 8.1** (`isDerivedReflexive_zero`): on every algebraic space, `0` is derived
  `0`-reflexive: `R𝓗om(0, 0)` and `R𝓗om(R𝓗om(0, 0), 0)` are zero (`R𝓗om(P, -)` is a right adjoint),
  so the canonical morphism is a morphism between zero objects, and `0` is bounded pseudo-coherent.
* **Lemma 8.3** (`tfae_isDerivedReflexive_pull_hypotheses_satisfiable`): over an affine, locally
  Noetherian base scheme `S`, the base space is Noetherian and `E = A = 0` satisfy every hypothesis.
* **Lemma 8.5** (`isIso_reflexMap_and_isDerivedReflexive_upperShriek_hypotheses_satisfiable`): over
  the same base, `f = 𝟙` is a proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a Nagata
  compactification (`Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable`), and
  `E = 0` is `f`-perfect and pseudo-coherent.

The tagged inputs used (`Statements.AffineQuasiSeparatedInput`, `Statements.Tag06LTInput`,
`Statements.IsQuasiCompactOfIsIsoInput`, `Statements.UniversallyClosedOfIsIsoInput`) are AxiomMath
theorems.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open ZeroObject

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `R𝓗om(P, 0)` is zero: `R𝓗om(P, -)` is a right adjoint. -/
theorem isZero_sheafHomObj_right {X : AlgebraicSpaces B S hS} (P : D B S hS X)
    {A : D B S hS X} (hA : IsZero A) : IsZero (sheafHomObj P A) :=
  have : ((sheafHom X).obj (op P)).IsRightAdjoint := (tensorSheafHomAdj P).isRightAdjoint
  ((sheafHom X).obj (op P)).map_isZero hA

/-- A zero object of `D(X)` is bounded pseudo-coherent. -/
theorem isBoundedPseudoCoherent_of_isZero {X : AlgebraicSpaces B S hS} {E : D B S hS X}
    (hE : IsZero E) : IsBoundedPseudoCoherent E :=
  ⟨(Dbqc_of_isZero hE).1, IsPseudoCoherent_of_isZero hE⟩

/-- **Non-vacuity of Definition 8.1**: `0` is derived `0`-reflexive, on every algebraic space. -/
theorem isDerivedReflexive_zero (X : AlgebraicSpaces B S hS) :
    IsDerivedReflexive (0 : D B S hS X) 0 :=
  ⟨⟨⟨0, (isZero_zero _).eq_of_src _ _,
      (isZero_sheafHomObj_right _ (isZero_zero _)).eq_of_src _ _⟩⟩,
    isBoundedPseudoCoherent_of_isZero (isZero_zero _),
    isBoundedPseudoCoherent_of_isZero (isZero_sheafHomObj_right _ (isZero_zero _))⟩

variable (B S hS) in
/-- **The hypotheses of Lemma 8.3 are jointly satisfiable**: over an affine, locally Noetherian
base scheme, the base space is Noetherian, and `E = A = 0` lie in `D^b_coh` with `E` and
`R𝓗om(E, A)` bounded pseudo-coherent. -/
theorem tfae_isDerivedReflexive_pull_hypotheses_satisfiable (hqs : AffineQuasiSeparatedInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace hZ (baseSpace B S hS) ∧ DbCoh (baseSpace B S hS) 0 ∧
      DbCoh (baseSpace B S hS) 0 ∧ IsBoundedPseudoCoherent (0 : D B S hS (baseSpace B S hS)) ∧
      IsBoundedPseudoCoherent (sheafHomObj (0 : D B S hS (baseSpace B S hS)) 0) :=
  ⟨isNoetherianSpace_baseSpace B S hS hqs hZ, DbCoh_of_isZero (isZero_zero _),
    DbCoh_of_isZero (isZero_zero _), isBoundedPseudoCoherent_of_isZero (isZero_zero _),
    isBoundedPseudoCoherent_of_isZero (isZero_sheafHomObj_right _ (isZero_zero _))⟩

variable (B S hS) in
/-- **The hypotheses of Lemma 8.5 are jointly satisfiable**: over an affine, locally Noetherian
base scheme, `f = 𝟙` of the base space is a proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a
Nagata compactification, and `E = 0` is `f`-perfect and pseudo-coherent. -/
theorem isIso_reflexMap_and_isDerivedReflexive_upperShriek_hypotheses_satisfiable (h06LT :
    Tag06LTInput B S hS)
    (hqc : IsQuasiCompactOfIsIsoInput B S hS) (huc : UniversallyClosedOfIsIsoInput B S hS)
    (hqs : AffineQuasiSeparatedInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    Duality.IsNoethSepFpHom hZ (𝟙 (baseSpace B S hS)) ∧ IsProperHom (𝟙 (baseSpace B S hS)) ∧
      Nonempty (Duality.Compactification (𝟙 (baseSpace B S hS))) ∧
      IsRelativelyPerfect (𝟙 (baseSpace B S hS)) 0 ∧ IsPseudoCoherent (baseSpace B S hS) 0 :=
  ⟨(Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS h06LT hqc huc hqs
      hZ).1,
    (Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS h06LT hqc huc hqs
        hZ).2.1,
    (Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS h06LT hqc huc hqs
        hZ).2.2,
    isRelativelyPerfect_of_isZero _ (isZero_zero _), IsPseudoCoherent_of_isZero (isZero_zero _)⟩

end RelativeFM.Spaces.Reflexive
