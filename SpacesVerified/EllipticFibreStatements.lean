/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.EllipticFibreCohomology
import Spaces.Elliptic.FibreCohomology
import Spaces.Elliptic.ExtUnit
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedModuleOfUnit
import StacksFrontier.AlgebraicGeometry.Spaces.VanishingAboveTheDimensionInduction

/-!
# The fibre statements of GL26 Theorem 1.7, proved

Guisado Villalgordo–Lank (GL26), §11, proof of **Theorem 1.7**
(`thm:elliptic_fibration_autoequivalence`).  The statements of
`Spaces/Elliptic/FibreCohomology.lean` on a proper genus-one curve `π : T ⟶ Spec K`, seen as the
algebraic space `h_T`, with `𝒪 = structureObj (schemeSpace U)`:

* `structureExtVanishing : Elliptic.StructureExtVanishingStatement` (S1): `Hom(𝒪, 𝒪[n]) = 0` for
  `n ≠ 0, 1`.  For `n < 0` the source is in degrees `≤ 0` and the target in degrees `≥ -n > 0`
  (`structureObj_hom_shift_eq_zero_of_neg`).  For `n ≥ 2`, `Hom(𝒪, 𝒪[n]) = Hⁿ(h_T, 𝒪)`
  (`Elliptic.homStructureObjAddEquiv`), which is `Hⁿ(T, 𝒪_T) = 0` (Stacks 03DW, 03DX through
  `isZero_representedCohomology_of_topologicalKrullDim_le`; Stacks 02UZ, `dim T = 1`).

## Main results

* `structureObj_hom_shift_eq_zero_of_neg`: `Hom(𝒪_X, 𝒪_X[n]) = 0` for `n < 0`.
* `structureExtVanishing`: S1 (GL26 Theorem 1.7, `thm:elliptic_fibration_autoequivalence`, the
  vanishing of `Hⁿ(C, 𝒪_C)` for `n ≠ 0, 1` …
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules
attribute [local instance] abelianRepresentedStructureRingSheafAlong
  enoughInjectives_representedModules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Hom(𝒪_X, 𝒪_X[n]) = 0` for `n < 0`**, for any algebraic space `X`: `𝒪_X` lies in degrees
`≤ 0` and `𝒪_X[n]` in degrees `≥ -n > 0` (Mathlib's t-structure of the derived category). -/
theorem structureObj_hom_shift_eq_zero_of_neg (X : AlgebraicSpaces B S hS) {n : ℤ} (hn : n < 0)
    (g : structureObj X ⟶ (structureObj X)⟦n⟧) : g = 0 := by
  have e : (structureObj X)⟦n⟧ ≅
      (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) (-n)).obj
        (SheafOfModules.unit _) :=
    ((DerivedCategory.singleFunctors (Space.Modules.{u, u} B S hS X.1 X.2)).shiftIso n (-n) 0
      (by omega)).app _
  have hGE : DerivedCategory.TStructure.t.IsGE ((structureObj X)⟦n⟧) (-n) :=
    DerivedCategory.TStructure.t.isGE_of_iso e.symm (-n)
  have hLE : DerivedCategory.TStructure.t.IsLE (structureObj X) 0 :=
    (inferInstance : ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj
      (SheafOfModules.unit _)).IsLE 0)
  exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g 0 (-n) (by omega) hLE hGE

/-- **S1** (GL26 Theorem 1.7, `thm:elliptic_fibration_autoequivalence`, the vanishing of
`Hⁿ(C, 𝒪_C)` for `n ≠ 0, 1` on the fibre): `Elliptic.StructureExtVanishingStatement`, proved
(module docstring). -/
theorem structureExtVanishing : Elliptic.StructureExtVanishingStatement B S hS := by
  intro U K _ π hπ hp n hn0 hn1 g
  rcases lt_or_ge n 0 with hneg | hpos
  · exact structureObj_hom_shift_eq_zero_of_neg _ hneg g
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
  have hm : 1 < m := by omega
  have hdim : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) ≤
      ((1 : ℕ) : WithBot ℕ∞) := le_of_eq (by rw [hπ.2.1]; rfl)
  have hZ : IsZero (((globalSectionsAb B S hS (schemeSpace U)).rightDerived m).obj
      (SheafOfModules.unit _)) := by
    rw [isZero_rightDerived_globalSectionsAb_iff]
    exact (isZero_representedCohomology_of_topologicalKrullDim_le U π (SheafOfModules.unit _)
      (Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _) hdim hm).of_iso
      (Functor.mapIso _ (representedModuleOfUnitIso B S hS U)).symm
  have hsub := (AddCommGrpCat.isZero_iff_subsingleton.mp hZ)
  exact (Elliptic.homStructureObjAddEquiv (schemeSpace U) (SheafOfModules.unit _) m).injective
    ((Subsingleton.elim _ _).trans (map_zero _).symm)

end RelativeFM.SpacesVerified
