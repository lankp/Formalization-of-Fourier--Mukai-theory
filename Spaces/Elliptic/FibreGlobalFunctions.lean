/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.EndUnit
import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleChartGlobalFunctions

/-!
# Global functions of a represented space

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the spherical-twist theorem is applied
to `E = 𝒪_C` for the fibre `C` over `k̄`, which needs `End(𝒪_C)` to be a field
(`Elliptic.isIso_of_ne_zero` asks `GlobalFunctionsIsField C`).  The fibre is the algebraic space
represented by a scheme `W` with `Γ(W, 𝒪_W) = k̄` (A3, `IsGenusOneCurve.isIso_globalSections`).
This file transfers that equality to the space.

## Main results

* `globalSectionRingEquiv`: the ring of global sections of the structure sheaf of the small étale
  site of `yoneda.obj U` (AxiomMath's `GlobalSectionRing`) is AxiomMath's ring of global functions
  `globalFunctions'` (the same compatible families).
* `globalFunctionsIsField_of_isIso`: if the structure morphism `π : W ⟶ Spec K` of the scheme
  underlying `U` induces `K ≅ Γ(W, 𝒪_W)`, then `Γ(yoneda.obj U, 𝒪)` is a field.

AxiomMath's `globalFunctionsYonedaRingEquiv` (`Spaces/SpacesEtaleChartGlobalFunctions`, in the
`Spaces` import closure) identifies `globalFunctions'` of `yoneda.obj U` with `Γ(W, 𝒪_W)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The ring of global sections of the structure sheaf of the small étale site of a represented
space is AxiomMath's ring of global functions (both are the compatible families of sections). -/
def globalSectionRingEquiv (U : BigFppfOver B S hS) :
    Stacks.Cohomology.SiteModules.GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O) ≃+* globalFunctions' B S hS (yoneda.obj U) where
  toFun s := ⟨s.1, s.2⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- **`Γ(yoneda.obj U, 𝒪)` is a field when `Γ(W, 𝒪_W) = K`** for the scheme `W` underlying `U` and a
morphism `π : W ⟶ Spec K` inducing an isomorphism `K ≅ Γ(W, 𝒪_W)`. -/
theorem globalFunctionsIsField_of_isIso (U : BigFppfOver B S hS) {K : Type u} [Field K]
    (π : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of K))
    [IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop)] :
    GlobalFunctionsIsField (schemeSpace U) := by
  let e : K ≃+* Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    (asIso ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop)).commRingCatIsoToRingEquiv
  exact MulEquiv.isField (Field.toIsField K)
    (((globalSectionRingEquiv U).trans (globalFunctionsYonedaRingEquiv B S hS U)).trans
      e.symm).toMulEquiv

end RelativeFM.Spaces.Elliptic
