/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.ExtUnit
import Spaces.Elliptic.Central
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.GlobalSectionLinear
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen

/-!
# `Hom(𝒪_X, 𝒪_X[1]) = H¹(X, 𝒪_X)` as modules over the global functions

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`), towards S2 (`StructureExtOneStatement`):
`Hom(𝒪_C, 𝒪_C[1])` is generated over `End(𝒪_C)` by one class, read from `dim H¹(C, 𝒪_C) = 1`.
This file gives, for any algebraic space `X`, the identification of `Hom(𝒪_X, 𝒪_X[1])` with the
first cohomology `H¹(X, 𝒪_X)` of the module-valued global sections functor
(AxiomMath's `globalSectionsFunctor`, a module over `Γ = Γ(X, 𝒪_X)`), compatibly with the action of
`Γ`: precomposition with multiplication by `a ∈ Γ` is `a • -` (`structureExtOneAddEquiv`,
`structureExtOneAddEquiv_smulHom_comp`).

## Proof

`Hom(𝒪_X, 𝒪_X[1]) ≃+ H¹_Ab(X, 𝒪_X)` is `homStructureObjAddEquiv`; `H¹_Ab = H¹ ⋙ forget₂` because
the forgetful functor from `Γ`-modules is exact (AxiomMath's
`ModuleComparison.rightDerivedCompIso`).
Multiplication by `a` commutes with every map of `D(𝒪_X)` from `𝒪_X` (`comp_eq_comp_shift`), so
precomposition with it is postcomposition with its shift, which `homStructureObjAddEquiv`
carries to `H¹(a·)` (`homStructureObjAddEquiv_naturality`); `H¹` is `Γ`-linear (AxiomMath's
`globalModuleCohomology_linear`), and multiplication by `a` is `a • 𝟙`.  All AxiomMath results
used are in the `Spaces` import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels

section Abstract

variable {A : Type*} [Category A] [Abelian A] [HasInjectiveResolutions A] [EnoughInjectives A]
  {R : Type*} [CommRing R] [Linear R A]

/-- **Derived functors of a linear functor, read in abelian groups, are linear**: for a linear
functor `F : A ⥤ R`-modules and `H = F ⋙ forget₂`, the identification
`Rⁿ F ⋙ forget₂ ≅ Rⁿ H` carries `Rⁿ H (a • 𝟙)` to multiplication by `a`. -/
theorem rightDerivedCompIso_inv_map_smul_id (F : A ⥤ ModuleCat.{max u_1 u_2} R) [F.Additive]
    [F.Linear R] (n : ℕ) (M : A) (a : R)
    (x : ((F ⋙ forget₂ (ModuleCat R) AddCommGrpCat).rightDerived n).obj M) :
    ((Stacks.Cohomology.ModuleComparison.rightDerivedCompIso F
        (forget₂ (ModuleCat R) AddCommGrpCat) (F ⋙ forget₂ (ModuleCat R) AddCommGrpCat)
        (Iso.refl _) n).inv.app M).hom
        (((F ⋙ forget₂ (ModuleCat R) AddCommGrpCat).rightDerived n).map (a • 𝟙 M) x) =
      (a • 𝟙 ((F.rightDerived n).obj M)).hom
        (((Stacks.Cohomology.ModuleComparison.rightDerivedCompIso F
          (forget₂ (ModuleCat R) AddCommGrpCat) (F ⋙ forget₂ (ModuleCat R) AddCommGrpCat)
          (Iso.refl _) n).inv.app M).hom x) := by
  have : (F.rightDerived n).Linear R := Stacks.DerivedLinear.rightDerived_linear F n
  have h := congrArg (fun φ => φ.hom x)
    ((Stacks.Cohomology.ModuleComparison.rightDerivedCompIso F
      (forget₂ (ModuleCat R) AddCommGrpCat) (F ⋙ forget₂ (ModuleCat R) AddCommGrpCat)
      (Iso.refl _) n).inv.naturality (a • 𝟙 M))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h
  rw [h, Functor.comp_map, Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

end Abstract

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules enoughInjectives_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- **`Hom(𝒪_X, 𝒪_X[1]) = H¹(X, 𝒪_X)`**, with `H¹` the first right derived functor of the
module-valued global sections functor (a module over `Γ(X, 𝒪_X)`): `homStructureObjAddEquiv`
followed by `H¹_Ab = H¹ ⋙ forget₂`. -/
def structureExtOneAddEquiv :
    (structureObj X ⟶ (structureObj X)⟦(1 : ℤ)⟧) ≃+
      ((Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (Stacks.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived 1).obj (SheafOfModules.unit _) :=
  (homStructureObjAddEquiv X (SheafOfModules.unit _) 1).trans
    ((Stacks.Cohomology.ModuleComparison.rightDerivedCompIso
      (Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
      (forget₂ _ AddCommGrpCat) (globalSectionsAb B S hS X) (Iso.refl _) 1).app
        (SheafOfModules.unit _)).symm.addCommGroupIsoToAddEquiv

/-- **`structureExtOneAddEquiv` is `Γ(X, 𝒪_X)`-linear**: precomposing with multiplication by a
global function `a` (`smulHom`) multiplies the class by `a`. -/
theorem structureExtOneAddEquiv_smulHom_comp
    (a : Stacks.Cohomology.SiteModules.GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
    (θ : structureObj X ⟶ (structureObj X)⟦(1 : ℤ)⟧) :
    structureExtOneAddEquiv X
        ((DerivedCategory.singleFunctor _ 0).map (smulHom _ a (SheafOfModules.unit _)) ≫ θ) =
      a • structureExtOneAddEquiv X θ := by
  have e1 := comp_eq_comp_shift (X := X)
    ((DerivedCategory.singleFunctor _ 0).map (smulHom _ a (SheafOfModules.unit _))) 1 θ
  have h1 := homStructureObjAddEquiv_naturality X (smulHom _ a (SheafOfModules.unit _)) 1 θ
  have h2 := rightDerivedCompIso_inv_map_smul_id
    (Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
      (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) 1
    (SheafOfModules.unit _) a (homStructureObjAddEquiv X (SheafOfModules.unit _) 1 θ)
  have hs : smulHom _ a (SheafOfModules.unit _) =
      a • 𝟙 (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)) :=
    (show smulHom _ a (SheafOfModules.unit _) = Stacks.Cohomology.SiteModules.globalSmul _ a _ by
      ext U
      exact (Stacks.Cohomology.SiteModules.globalSmul_app _ a (SheafOfModules.unit _) U
        (1 : (Stacks.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj U)).symm).trans
      (Stacks.Cohomology.SiteModules.globalSmul_eq_smul_id _ a _)
  refine (congrArg (structureExtOneAddEquiv X) e1).trans ?_
  refine (congrArg ((Stacks.Cohomology.ModuleComparison.rightDerivedCompIso
      (Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
      (forget₂ _ AddCommGrpCat) (globalSectionsAb B S hS X) (Iso.refl _) 1).inv.app
        (SheafOfModules.unit _)).hom h1).trans ?_
  refine (congrArg (fun φ => ((Stacks.Cohomology.ModuleComparison.rightDerivedCompIso
      (Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
      (forget₂ _ AddCommGrpCat) (globalSectionsAb B S hS X) (Iso.refl _) 1).inv.app
        (SheafOfModules.unit _)).hom ((((globalSectionsAb B S hS X).rightDerived 1).map φ).hom
          (homStructureObjAddEquiv X (SheafOfModules.unit _) 1 θ))) hs).trans ?_
  refine h2.trans ?_
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
  rfl

end RelativeFM.Spaces.Elliptic
