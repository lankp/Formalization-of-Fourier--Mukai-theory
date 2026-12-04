/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.AppendixA
import SpacesVerified.Properness
import SpacesVerified.Dualizable
import SpacesVerified.LP26Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorComp

/-!
# GL26 Lemma 9.2, unconditional

The input of `Spaces/Mates/Inputs.lean` that Lemma 9.2 uses, proved from AxiomMath, and
**Lemma 9.2** with every input proved.

## Main results

* `pullTensorComp : Mates.PullTensorCompInput` (Stacks 07A4 is compatible with the composition of
  pullbacks): AxiomMath's `smallEtaleDerivedPullbackTensorIso_comp`;
* `pullbackCompactGeneratorStatement_unconditional`: Lemma A.7
  (`BaseChangeAdjoints.PullbackCompactGeneratorStatement`), from
  `isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional`;
* **Lemma 9.2** (`isIso_relativeDualBaseChange_unconditional`): the base change morphism of
  relative duals is an isomorphism.

## Implementation notes

`isIso_relativeDualBaseChange_unconditional` is
`Spaces.BaseChangeAdjoints.isIso_relativeDualBaseChange_of_pullbackCompactGenerator` with its
premises proved, Lemma A.7 (`pullbackCompactGeneratorStatement_unconditional`, from
`isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional`) and Lemma 5.7
(`isQuasiPerfect_of_isRelativelyPerfect_unconditional`), and every input proved.  The statement
is `BaseChangeAdjoints.RelativeDualBaseChangeStatement` (GL26's, with the spaces named as
there).  Non-vacuity: `Spaces.BaseChangeAdjoints` (the identity square of the base space,
`E = 0`).

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Lemma 9.2, Lemma 5.7, Lemma A.7.
* Stacks Project, Tag 07A4.

## Tags

relative dualizing complex, base change, Grothendieck duality, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChangeAdjoints

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 07A4 and composition of pullbacks**, proved: AxiomMath's
`smallEtaleDerivedPullbackTensorIso_comp`. -/
theorem pullTensorComp : Mates.PullTensorCompInput B S hS := fun f g =>
  smallEtaleDerivedPullbackTensorIso_comp f g

/-- **Lemma A.7** (`lem:pullback_compact_generator`) in the form
`BaseChangeAdjoints.PullbackCompactGeneratorStatement`:
`isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional`. -/
theorem pullbackCompactGeneratorStatement_unconditional :
    PullbackCompactGeneratorStatement (tag08F4 B S hS) (pullbackSupport B S hS) :=
  fun hZ _ _ _ _ _ _ hYqc hYqs hXqc hXqs f hf W hW hWc G hGc hGg =>
    isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional hZ hYqc hYqs
        hXqc hXqs f hf W hW hWc G hGc hGg

/-- **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`), unconditional: for a fibered
square of Noetherian algebraic spaces with `f` proper and flat, `g` quasi-affine and
`E ∈ D^b_coh(X)` `f`-perfect, the
canonical base change morphism `θ_E` of relative duals is an isomorphism
(`BaseChangeAdjoints.isIso_relativeDualBaseChange_of_pullbackCompactGenerator` with Lemma A.7,
Lemma 5.7 and every input proved). -/
@[paper GL26 "lem:base_change_relative_dualizing_complex"]
theorem isIso_relativeDualBaseChange_unconditional :
    RelativeDualBaseChangeStatement (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) :=
  BaseChangeAdjoints.isIso_relativeDualBaseChange_of_pullbackCompactGenerator (hassoc :=
      pullTensorAssoc B S hS) (h08F4 := tag08F4 B S hS)
    (h08F5 := tag08F5 B S hS) (h08FA := tag08FA B S hS) (h0E55 := tag0E55 B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08IN := tag08IN B S hS)
    (hcomp := pullTensorComp B S hS) (hA := compIsoAgree B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h0A8A := tag0A8A B S hS) (h06 := tag06UQ B S hS)
    (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
    (h0GFD := tag0GFD B S hS) (h09M8 := tag09M8 B S hS) (hPq := perfectQcoh B S hS)
    (hpb := pullbackSupport B S hS) (hpp := perfectPullback B S hS)
    (pullbackCompactGeneratorStatement_unconditional B S hS)
        isQuasiPerfect_of_isRelativelyPerfect_unconditional

end RelativeFM.SpacesVerified
