/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Chi
import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangeMap
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBaseChangeAffineTorDimension
import StacksFrontier.AlgebraicGeometry.Spaces.HasFiniteTorDimension
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus

/-!
# GL26 Lemma 2.23 (`lem:neeman188`), second part: flat base change for `g^×`, over spaces

Guisado Villalgordo–Lank (GL26), **Lemma 2.23** (`lem:neeman188`; Neeman 2023, Theorem 1.8.8),
second part: for a fibered square of Noetherian algebraic spaces
```
W --u--> X
|f       |g
v        v
Y --v--> Z
```
with `v` flat and `g` proper, the base change morphism `Lu^* g^× E ⟶ f^× Lv^* E` is an
isomorphism (1) if `f` is of finite tor-dimension and `E ∈ D_qc(Z)`, or (2) on `D^+_qc(Z)`.

## Main results

* `upperTimesBaseChange sq hg hYqc hYqs hv`: **the base change map
  `Lu^* ∘ g^× ⟶ f^× ∘ Lv^*`** of a cartesian square with `v` flat, for `g` satisfying the
  hypotheses of Stacks 0E55 and `Y` quasi-compact and quasi-separated: AxiomMath's map of Stacks
  0E5D (`quasicoherentDerivedRightAdjointBaseChangeMap`; unit of `Lv^* ⊣ Rv_*`, the inverse of
  the invertible mate `Ru_* f^× ≅ g^× Rv_*` of Stacks 0E5B/0E5C, counit of `Lu^* ⊣ Ru_*`).  A flat
  `v` makes `X` and `Y` Tor independent over `Z` (Stacks 08IP, AxiomMath's
  `torIndependent_of_isFlat_left`).
* `isIso_upperTimesBaseChange_app_of_isAffine`: **case (2) when `Z` and `Y` are affine**: the base
  change map is an
  isomorphism at every `E ∈ D^+_qc(Z)` (Stacks 0E5I (3), AxiomMath's
  `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_hasFiniteTorDimension`; a flat
  morphism has finite Tor dimension, `HasFiniteTorDimension.of_isFlat`).

## What is open

* Case (2) for `Z`, `Y` not affine, and case (1).  Both need the étale-local nature of the base
  change map of `g^×` on algebraic spaces (base change of `g^×` along an étale, in particular an
  open, morphism of a non-affine base), which AxiomMath does not have for spaces (it has the
  affine cases 0E5I and the compatibilities 0E5E, 0E5F, 0E5G with stacking squares, not the
  localization).  Case (1) is moreover not among AxiomMath's cases of 0E5I ((1): `g` flat and of
  finite presentation; (2): `g` perfect).
* The first part of Lemma 2.23 (base change for `f^!`) needs `f^!` independent of the
  compactification (or the induced compactification of the base change) and, for its
  isomorphism, the same localization.

## Scope

The base `Z` and `Y` of `isIso_upperTimesBaseChange_app_of_isAffine` are AxiomMath's represented
affine schemes
`yoneda.obj U` (`U` an object of the big fppf site whose underlying scheme is affine), the form
in which AxiomMath states 0E5I; GL26 asks for Noetherian spaces, here only `Z` is required to be
Noetherian (as in Stacks 0E5I).

## Assumptions

None.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

section Square

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- In a cartesian square `W = X ×_Z Y`, if `g : X ⟶ Z` satisfies the hypotheses of Stacks 0E55
and `Y` is quasi-compact and quasi-separated, so does `f : W ⟶ Y`. -/
theorem isQcqsHom_of_isPullback (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) :
    IsQcqsHom hZ f :=
  have hWqc := isQuasiCompactSpace_of_isPullback hZ sq hg.srcQc hg.tgtQs hYqc
  have hWqs := isAbsolutelyQuasiSeparated_of_isPullback hZ sq hg.srcQs hYqs
  ⟨hWqc, hWqs, hYqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y.2 hYqs hWqc f.hom,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ W.2 hWqs f.hom⟩

/-- A flat `v : Y ⟶ Z` makes `X` and `Y` Tor independent over `Z` (Stacks 08IP). -/
theorem torIndependent_of_isFlat (g : X ⟶ Z) (hv : IsFlat B S hS v.hom) :
    TorIndependent X.2 Y.2 Z.2 g.hom v.hom :=
  (torIndependent_of_isFlat_left v g hv).symm

/-- **The base change map `Lu^* ∘ g^× ⟶ f^× ∘ Lv^*`** (GL26 `lem:neeman188`; Stacks 0E5D) of a
cartesian square `W = X ×_Z Y` with `v` flat, `g` satisfying the hypotheses of Stacks 0E55 and
`Y` quasi-compact and quasi-separated. -/
def upperTimesBaseChange (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hv : IsFlat B S hS v.hom) :
    upperTimes g hg ⋙ pullQc u ⟶
      pullQc v ⋙ upperTimes f (isQcqsHom_of_isPullback sq hg hYqc hYqs) :=
  quasicoherentDerivedRightAdjointBaseChangeMap hZ sq hg.srcQc hg.srcQs hg.tgtQs hYqc hYqs
    (torIndependent_of_isFlat g hv)

end Square

/-- **Lemma 2.23, second part, case (2), for affine `Z` and `Y`** (`lem:neeman188`): for a
cartesian square `W = X ×_Z Y` with `Z = Spec A` Noetherian and `Y = Spec A'` affine (AxiomMath's
represented spaces `yoneda.obj U`, `yoneda.obj U'`), `v : Y ⟶ Z` flat and `g : X ⟶ Z` proper, the
base change map `Lu^* g^× E ⟶ f^× Lv^* E` is an isomorphism for every `E ∈ D^+_qc(Z)`
(Stacks 0E5I (3)). -/
theorem isIso_upperTimesBaseChange_app_of_isAffine {U' U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]
    (v₀ : U' ⟶ U) {X W : AlgebraicSpaces B S hS}
    {g : X ⟶ ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩}
    {f : W ⟶ ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩} {u : W ⟶ X}
    (sq : IsPullback u f g (representedSpaceMap B S hS v₀)) (hgp : IsProper B S hS g.hom)
    (hg : IsQcqsHom hZ g) (hZN : IsNoetherian B S hS hZ (yoneda.obj U))
    (hYqc : IsQuasiCompactSpace B S hS (yoneda.obj U'))
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj U'))
    (hv : IsFlat B S hS (representedSpaceMap B S hS v₀).hom)
    (E : (Spaces.Dqc ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).FullSubcategory)
    (hE : DerivedCategoryB.IsBoundedBelow E.obj) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hv).app E) :=
  isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_hasFiniteTorDimension hZ v₀ sq hgp hZN
    (torIndependent_of_isFlat g hv) (HasFiniteTorDimension.of_isFlat hv) E hE

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isAffine
