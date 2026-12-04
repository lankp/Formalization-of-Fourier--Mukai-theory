/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.EllipticFibre
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension

/-!
# The fibre of an elliptic fibration: cohomology of the structure sheaf

Guisado Villalgordo–Lank (GL26), §11, proof of **Theorem 1.7**
(`thm:elliptic_fibration_autoequivalence`): the spherical-twist theorem needs
`Hom(𝒪_C, 𝒪_C[1])` one-dimensional and `Hom(𝒪_C, 𝒪_C[n]) = 0` for `n ≥ 2` on the fibre `C = h_T`,
the algebraic space represented by a proper genus-one curve `T` over a field `k`.  This file
computes the étale cohomology of `h_T` from the Zariski cohomology of `T`, over the original base
`S` of the big fppf site (no change of base to `Spec k`).

* `representedBaseRingHom`: `k ⟶ Γ(T, 𝒪_T) ≅ Γ(h_T, 𝒪)`, the `k`-structure of the global
  functions of `h_T` (`representedGlobalSectionsRingEquiv`);
* `representedCohomologyIsoCohomologyOverField`: **`Hⁿ(h_T, 𝓕ᵃ) ≅ Hⁿ(T, 𝓕)` as `k`-modules** for
  `𝓕` quasi-coherent (Stacks 03DW, 03DX; AxiomMath's
  `representedCohomologyAssociatedModuleIsoAlong` with `A = k`, the compatibility being
  `representedGlobalSectionsRingEquiv_compat`);
* `finrank_representedCohomology_eq`: the dimensions agree;
* `finrank_representedCohomology_one_unit_eq_genus`: `dim_k H¹(h_T, 𝒪ᵃ) = genus(T/k)`;
* `isZero_representedCohomology_of_topologicalKrullDim_le`: `Hⁱ(h_T, 𝓕ᵃ) = 0` for `i > dim T`,
  `T` proper over `k` (Stacks 02UZ, AxiomMath's
  `isZero_cohomologyOverField_of_topologicalKrullDim_le`).

## Main results

* `representedZariskiBaseRingHom`: The structure map `k ⟶ Γ(T, 𝒪_T)` of `π : T ⟶ Spec k`, as in
  AxiomMath's `cohomologyOverField`.
* `representedBaseRingHom`: The `k`-structure of the global functions of `h_T`.
* `representedCohomologyIsoCohomologyOverField`: `Hⁿ(h_T, 𝓕ᵃ) ≅ Hⁿ(T, 𝓕)` as `k`-modules (Stacks
  03DW, 03DX).
* `finrank_representedCohomology_eq`: `dim_k Hⁿ(h_T, 𝓕ᵃ) = dim_k Hⁿ(T, 𝓕)`.
* `finrank_representedCohomology_one_unit_eq_genus`: `dim_k H¹(h_T, 𝒪ᵃ) = genus(T/k)` (Stacks 0BY7;
  AxiomMath's `finrank_cohomologyOverField_one_unit_eq_genus`).
* `isZero_representedCohomology_of_topologicalKrullDim_le`: `Hⁱ(h_T, 𝓕ᵃ) = 0` for `i > dim T`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

universe u

attribute [local instance] abelianRepresentedStructureRingSheafAlong
  enoughInjectives_representedModules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)
  {k : Type u} [Field k] (π : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k))

/-- The structure map `k ⟶ Γ(T, 𝒪_T)` of `π : T ⟶ Spec k`, as in AxiomMath's
`cohomologyOverField`. -/
abbrev representedZariskiBaseRingHom : k →+* Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ ⊤ (by simp)).hom

/-- **The `k`-structure of the global functions of `h_T`**: `k ⟶ Γ(T, 𝒪_T) ≅ Γ(h_T, 𝒪)`. -/
def representedBaseRingHom :
    k →+* Stacks.Cohomology.SiteModules.GlobalSectionRing (representedStructureRingSheaf B S hS
        U) :=
  (representedGlobalSectionsRingEquiv U).symm.toRingHom.comp (representedZariskiBaseRingHom U π)

/-- **`Hⁿ(h_T, 𝓕ᵃ) ≅ Hⁿ(T, 𝓕)` as `k`-modules** (Stacks 03DW, 03DX), for `π : T ⟶ Spec k`, `T` the
scheme underlying an object `U` of the big fppf site over `S` and `𝓕` a quasi-coherent
`𝒪_T`-module: AxiomMath's `representedCohomologyAssociatedModuleIsoAlong` with `A = k`. -/
def representedCohomologyIsoCohomologyOverField
    (F : SheafOfModules.{u} ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf)
    (hF : SheafOfModules.IsQuasicoherent F) (n : ℕ) :
    (ModuleCat.restrictScalars (representedBaseRingHom U π)).obj
      (((Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (representedStructureRingSheaf B S hS U)).rightDerived n).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj
          ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj F))) ≅
      (ModuleCat.uliftFunctor.{u + 1} k).obj (cohomologyOverField k π F n) :=
  representedCohomologyAssociatedModuleIsoAlong B S hS U k (representedBaseRingHom U π)
    (representedZariskiBaseRingHom U π)
    (fun a => representedGlobalSectionsRingEquiv_compat U (representedZariskiBaseRingHom U π a))
    F hF n

/-- **`dim_k Hⁿ(h_T, 𝓕ᵃ) = dim_k Hⁿ(T, 𝓕)`** for `𝓕` quasi-coherent. -/
theorem finrank_representedCohomology_eq
    (F : SheafOfModules.{u} ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf)
    (hF : SheafOfModules.IsQuasicoherent F) (n : ℕ) :
    Module.finrank k ((ModuleCat.restrictScalars (representedBaseRingHom U π)).obj
      (((Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (representedStructureRingSheaf B S hS U)).rightDerived n).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj
          ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj F)))) =
      Module.finrank k (cohomologyOverField k π F n) :=
  ((representedCohomologyIsoCohomologyOverField U π F hF n).toLinearEquiv.trans
    ULift.moduleEquiv).finrank_eq

/-- **`dim_k H¹(h_T, 𝒪ᵃ) = genus(T/k)`** (Stacks 0BY7; AxiomMath's
`finrank_cohomologyOverField_one_unit_eq_genus`). -/
theorem finrank_representedCohomology_one_unit_eq_genus :
    Module.finrank k ((ModuleCat.restrictScalars (representedBaseRingHom U π)).obj
      (((Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (representedStructureRingSheaf B S hS U)).rightDerived 1).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj
          ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
            (SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf))))) =
      genus π :=
  (finrank_representedCohomology_eq U π _
    (Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _) 1).trans
    (finrank_cohomologyOverField_one_unit_eq_genus k π)

/-- **`Hⁱ(h_T, 𝓕ᵃ) = 0` for `i > dim T`** when `T` is proper over `k` (Stacks 02UZ; AxiomMath's
`isZero_cohomologyOverField_of_topologicalKrullDim_le` through
`representedCohomologyIsoCohomologyOverField`). -/
theorem isZero_representedCohomology_of_topologicalKrullDim_le [IsProper π]
    (F : SheafOfModules.{u} ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf)
    (hF : SheafOfModules.IsQuasicoherent F) {d i : ℕ}
    (hdim : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) ≤ (d : WithBot ℕ∞))
    (hi : d < i) :
    IsZero (((Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (representedStructureRingSheaf B S hS U)).rightDerived i).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj
          ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj F))) := by
  have h0 := isZero_cohomologyOverField_of_topologicalKrullDim_le k π F hdim hi
  have h1 : IsZero ((ModuleCat.restrictScalars (representedBaseRingHom U π)).obj
      (((Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (representedStructureRingSheaf B S hS U)).rightDerived i).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj
          ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj F)))) :=
    ((ModuleCat.uliftFunctor.{u + 1} k).map_isZero h0).of_iso
      (representedCohomologyIsoCohomologyOverField U π F hF i)
  rw [ModuleCat.isZero_iff_subsingleton] at h1 ⊢
  exact h1

end RelativeFM.SpacesVerified
