/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.EndUnit
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Global functions act centrally on `D(𝒪_X)`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the spherical-twist theorem asks that a
generator `θ` of `Hom(𝒪_C, 𝒪_C[1])` generate it both by precomposition and by postcomposition with
endomorphisms of `𝒪_C`.  Both actions are the action of `Γ(C, 𝒪_C)`, because multiplication by a
global function is a natural endomorphism of the identity of `D(𝒪_X)` commuting with the shift:
`t ≫ θ = θ ≫ t[n]` for every endomorphism `t` of `𝒪_X` and every `θ : 𝒪_X ⟶ 𝒪_X[n]`
(`comp_eq_comp_shift`), for any algebraic space `X`.

## Proof

Multiplication by a global section `a` is a natural endomorphism `smulNatTrans a` of the identity
of `𝒪_X`-modules (the structure ring is commutative).  Mathlib's
`NatTrans.mapDerivedCategory` turns it into a natural endomorphism of the identity of `D(𝒪_X)`
commuting with the shift; naturality on `θ` and the shift compatibility give the claim, and every
endomorphism of `𝒪_X` in `D(𝒪_X)` is multiplication by its value at `1`
(`Elliptic.endUnitSection_surjective`, the functor `M ↦ M[0]` being full).  The same construction
appears in AxiomMath (`RingedSite.InvertibleDerived.smulNatTrans`) for ringed sites whose objects
and morphisms live in one universe, which excludes the small étale site of an algebraic space;
the four lines are repeated here at the universes of that site.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

universe w v u

section Smul

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{w})
  (a : Stacks.Cohomology.SiteModules.GlobalSectionRing (Stacks.SheafOfModules.Tensor.ringSheaf O))

/-- **Multiplication by a global section** `a`, as an endomorphism of a module. -/
def smulHom (M : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O)) : M ⟶ M :=
  ⟨{ app := fun U => ModuleCat.ofHom
        { toFun := fun m => a.1 U • m
          map_add' := fun m m' => smul_add _ m m'
          map_smul' := fun r m => by
            change a.1 U • r • m = r • a.1 U • m
            rw [smul_smul, smul_smul]
            exact congrArg (fun b => b • m) (mul_comm (G := (O.obj.obj U : Type w)) (a.1 U) r) }
     naturality := fun {U V} f => ModuleCat.hom_ext (LinearMap.ext fun m =>
        ((M.val.map_smul f (a.1 U) m).trans
          (congrArg (fun b => b • M.val.map f m) (a.2 f))).symm) }⟩

theorem smulHom_naturality {M N : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O)}
    (φ : M ⟶ N) : φ ≫ smulHom O a N = smulHom O a M ≫ φ := by
  ext U m
  exact ((φ.val.app U).hom.map_smul _ m).symm

/-- Multiplication by a global section, as an endomorphism of the identity functor. -/
def smulNatTrans :
    𝟭 (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O)) ⟶ 𝟭 _ where
  app M := smulHom O a M
  naturality _ _ φ := smulHom_naturality O a φ

/-- Multiplication by `a` on the unit module is the endomorphism with value `a` at `1`. -/
theorem endUnitSection_smulHom : endUnitSection _ (smulHom O a (SheafOfModules.unit _)) = a :=
  Subtype.ext (funext fun U => mul_one (M := (O.obj.obj U : Type w)) _)

end Smul

section Abstract

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- For a natural endomorphism `τ` of the identity of an abelian category `A`, the induced natural
endomorphism of the identity of `D(A)` is `τ` on objects in degree zero. -/
theorem mapDerivedCategory_id_app_single (τ : 𝟭 A ⟶ 𝟭 A) (M : A) :
    ((Functor.mapDerivedCategoryIdIso A).inv ≫ NatTrans.mapDerivedCategory τ ≫
        (Functor.mapDerivedCategoryIdIso A).hom).app ((DerivedCategory.singleFunctor A 0).obj M) =
      (DerivedCategory.singleFunctor A 0).map (τ.app M) := by
  rw [NatTrans.comp_app, NatTrans.comp_app,
    Functor.mapDerivedCategoryIdIso_inv_app_singleFunctor_obj,
    NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj]
  simp only [Functor.id_obj, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

end Abstract

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- **Multiplication by a global function on `D(𝒪_X)`**: a natural endomorphism of the identity
commuting with the shift. -/
def centralNatTrans (a : Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :
    𝟭 (D B S hS X) ⟶ 𝟭 (D B S hS X) :=
  (Functor.mapDerivedCategoryIdIso _).inv ≫
    NatTrans.mapDerivedCategory (smulNatTrans _ a) ≫ (Functor.mapDerivedCategoryIdIso _).hom

instance (a : Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :
    NatTrans.CommShift (centralNatTrans a) ℤ := by
  dsimp only [centralNatTrans]
  infer_instance

/-- On `𝒪_X` (in degree zero), multiplication by `a` on `D(𝒪_X)` is the image of multiplication by
`a` on the unit module. -/
theorem centralNatTrans_app_structureObj (a : Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :
    (centralNatTrans a).app (Kernels.structureObj X) =
      (DerivedCategory.singleFunctor _ 0).map (smulHom _ a (SheafOfModules.unit _)) :=
  mapDerivedCategory_id_app_single _ _

/-- **Endomorphisms of `𝒪_X` act centrally**: for `t : 𝒪_X ⟶ 𝒪_X` and `θ : 𝒪_X ⟶ 𝒪_X[n]` in
`D(𝒪_X)`, `t ≫ θ = θ ≫ t[n]`. -/
theorem comp_eq_comp_shift (t : Kernels.structureObj X ⟶ Kernels.structureObj X) (n : ℤ)
    (θ : Kernels.structureObj X ⟶ (Kernels.structureObj X)⟦n⟧) : t ≫ θ = θ ≫ t⟦n⟧' := by
  obtain ⟨f, rfl⟩ :=
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).map_surjective t
  obtain ⟨a, ha⟩ : ∃ a, smulHom _ a (SheafOfModules.unit _) = f :=
    ⟨endUnitSection _ f, endUnitSection_injective _ (endUnitSection_smulHom _ _)⟩
  subst ha
  rw [← centralNatTrans_app_structureObj, NatTrans.shift_app (centralNatTrans a) n]
  rw [Functor.commShiftIso_id_hom_app, Functor.commShiftIso_id_inv_app]
  erw [Category.id_comp, Category.comp_id]
  exact ((centralNatTrans a).naturality θ).symm

/-- **A left generator of `Hom(𝒪_X, 𝒪_X[n])` is a right generator** (the hypotheses `hθr` and `hθl`
of the spherical-twist theorem for `E = 𝒪_X`): if every `g : 𝒪_X ⟶ 𝒪_X[n]` is `t ≫ θ` for some
endomorphism `t` of `𝒪_X`, then every `g` is `θ ≫ t[n]` for some `t`. -/
theorem exists_eq_comp_shift_of_exists_eq_comp {n : ℤ}
    (θ : Kernels.structureObj X ⟶ (Kernels.structureObj X)⟦n⟧)
    (hθr : ∀ g : Kernels.structureObj X ⟶ (Kernels.structureObj X)⟦n⟧,
      ∃ t : Kernels.structureObj X ⟶ Kernels.structureObj X, g = t ≫ θ)
    (g : Kernels.structureObj X ⟶ (Kernels.structureObj X)⟦n⟧) :
    ∃ t : Kernels.structureObj X ⟶ Kernels.structureObj X, g = θ ≫ t⟦n⟧' :=
  (hθr g).imp fun t h => h.trans (comp_eq_comp_shift t n θ)

end RelativeFM.Spaces.Elliptic
