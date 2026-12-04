/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Kernels.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.ModuleHigherPushforwardEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardGlobalSections
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparisonDef
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.GlobalSectionsCorepresentable

/-!
# Maps out of the structure sheaf compute cohomology

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the fibre statement uses
`Hom^•(𝒪_C, 𝒪_C) = H^•(C, 𝒪_C)` for the fibre `C` (`k ⊕ k[-1]` for a curve of genus one).  This
file proves the identification for any algebraic space `X` and any `𝒪_X`-module `F` (no Stacks
tag; standard: `Ext^n(𝒪_X, F) = Hⁿ(X, F)`, the unit corepresents global sections):
`Hom_{D(𝒪_X)}(𝒪_X, F[n]) ≃ Hⁿ(X, F)`, `homStructureObjAddEquiv`, where `Hⁿ(X, F)` is the `n`-th
right derived functor of global sections on the small étale site, read in abelian groups
(AxiomMath's `Space.globalSectionsAb`; injective resolutions:
`Space.hasInjectiveResolutions_modules`).

## Proof

`Hom_{D(𝒪_X)}(𝒪_X, F[n]) ≃ Ext^n(𝒪_X, F)` (Mathlib's `Abelian.Ext.homAddEquiv`), and
`Ext^n(𝒪_X, -) ≅ Rⁿ Γ` because `𝒪_X` corepresents `Γ` (AxiomMath's
`ModuleSheafCohomology.extFunctorObjIsoRightDerived` with
`SiteModules.coyonedaUnitGlobalSectionsIso`; global sections are left exact,
`SiteModules.preservesFiniteLimits_globalSectionsFunctor_ringUniverse`).  All AxiomMath results
used are in the `Spaces` import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- Global sections, read in abelian groups, are left exact. -/
instance preservesFiniteLimits_globalSectionsAb :
    PreservesFiniteLimits (globalSectionsAb B S hS X) := by
  have := Stacks.Cohomology.SiteModules.preservesFiniteLimits_globalSectionsFunctor_ringUniverse
    (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
  exact comp_preservesFiniteLimits _ _

/-- **`Hom(𝒪_X, F[n]) = Hⁿ(X, F)`**: maps in `D(𝒪_X)` from the structure sheaf to the `n`-th shift
of an `𝒪_X`-module `F` (in degree zero) are the `n`-th cohomology of `F` on the small étale site,
as abelian groups. -/
def homStructureObjAddEquiv (F : Space.Modules.{u, u} B S hS X.1 X.2) (n : ℕ) :
    (structureObj X ⟶ ((DerivedCategory.singleFunctor _ 0).obj F)⟦(n : ℤ)⟧) ≃+
      (((globalSectionsAb B S hS X).rightDerived n).obj F) :=
  letI := hasExt_of_hasDerivedCategory.{u + 1} (Space.Modules.{u, u} B S hS X.1 X.2)
  (Abelian.Ext.homAddEquiv (X := SheafOfModules.unit _) (Y := F) (n := n)).symm.trans
    ((ModuleSheafCohomology.extFunctorObjIsoRightDerived (globalSectionsAb B S hS X)
      (SheafOfModules.unit _)
      (Stacks.Cohomology.SiteModules.coyonedaUnitGlobalSectionsIso _).symm n).app
        F).addCommGroupIsoToAddEquiv

section Abstract

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] [HasExt A]

/-- The class in `R(F)` of a map `U[0] ⟶ F[0][n]`, for a natural isomorphism
`Ext^n(U, -) ≅ R`. -/
def homExtIsoClass {U : A} {n : ℕ} {R : A ⥤ AddCommGrpCat} (E : Abelian.extFunctorObj U n ≅ R)
    (F : A) :
    ((DerivedCategory.singleFunctor A 0).obj U ⟶
        ((DerivedCategory.singleFunctor A 0).obj F)⟦(n : ℤ)⟧) ≃+ R.obj F :=
  (Abelian.Ext.homAddEquiv (X := U) (Y := F) (n := n)).symm.trans
    (E.app F).addCommGroupIsoToAddEquiv

/-- `homExtIsoClass` is natural in `F`. -/
theorem homExtIsoClass_naturality {U : A} {n : ℕ} {R : A ⥤ AddCommGrpCat}
    (E : Abelian.extFunctorObj U n ≅ R) {F F' : A} (f : F ⟶ F')
    (g : (DerivedCategory.singleFunctor A 0).obj U ⟶
      ((DerivedCategory.singleFunctor A 0).obj F)⟦(n : ℤ)⟧) :
    homExtIsoClass E F' (g ≫ ((DerivedCategory.singleFunctor A 0).map f)⟦(n : ℤ)⟧') =
      R.map f (homExtIsoClass E F g) := by
  obtain ⟨α, rfl⟩ := (Abelian.Ext.homAddEquiv (X := U) (Y := F) (n := n)).surjective g
  have key : (Abelian.Ext.homAddEquiv (X := U) (Y := F') (n := n)).symm
      (Abelian.Ext.homAddEquiv α ≫ ((DerivedCategory.singleFunctor A 0).map f)⟦(n : ℤ)⟧') =
      α.comp (Abelian.Ext.mk₀ f) (add_zero n) := by
    apply (Abelian.Ext.homAddEquiv (X := U) (Y := F') (n := n)).injective
    rw [AddEquiv.apply_symm_apply, Abelian.Ext.homAddEquiv_apply, Abelian.Ext.homAddEquiv_apply,
      Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  change (E.app F').hom ((Abelian.Ext.homAddEquiv (X := U) (Y := F') (n := n)).symm _) =
    R.map f ((E.app F).hom ((Abelian.Ext.homAddEquiv (X := U) (Y := F) (n := n)).symm _))
  rw [AddEquiv.symm_apply_apply, key]
  have h := congrArg (fun φ => φ.hom α) (E.hom.naturality f)
  simp only [AddCommGrpCat.hom_comp, Abelian.extFunctorObj_map] at h
  exact h

end Abstract

/-- `homStructureObjAddEquiv` is `homExtIsoClass` for the identification of `Ext^n(𝒪_X, -)` with
`Hⁿ(X, -)`. -/
theorem homStructureObjAddEquiv_eq (F : Space.Modules.{u, u} B S hS X.1 X.2) (n : ℕ) :
    letI := hasExt_of_hasDerivedCategory.{u + 1} (Space.Modules.{u, u} B S hS X.1 X.2)
    homStructureObjAddEquiv X F n = homExtIsoClass
      (ModuleSheafCohomology.extFunctorObjIsoRightDerived (globalSectionsAb B S hS X)
        (SheafOfModules.unit _)
        (Stacks.Cohomology.SiteModules.coyonedaUnitGlobalSectionsIso _).symm n)
      F :=
  rfl

/-- **`homStructureObjAddEquiv` is natural in the module**: for `f : F ⟶ F'` and
`g : 𝒪_X ⟶ F[n]`, the class of `g ≫ f[n]` in `Hⁿ(X, F')` is the image under `Hⁿ(X, f)` of the
class of `g`. -/
theorem homStructureObjAddEquiv_naturality {F F' : Space.Modules.{u, u} B S hS X.1 X.2}
    (f : F ⟶ F') (n : ℕ)
    (g : structureObj X ⟶ ((DerivedCategory.singleFunctor _ 0).obj F)⟦(n : ℤ)⟧) :
    homStructureObjAddEquiv X F' n (g ≫ ((DerivedCategory.singleFunctor _ 0).map f)⟦(n : ℤ)⟧') =
      ((globalSectionsAb B S hS X).rightDerived n).map f (homStructureObjAddEquiv X F n g) :=
  letI := hasExt_of_hasDerivedCategory.{u + 1} (Space.Modules.{u, u} B S hS X.1 X.2)
  homExtIsoClass_naturality _ f g

end RelativeFM.Spaces.Elliptic
