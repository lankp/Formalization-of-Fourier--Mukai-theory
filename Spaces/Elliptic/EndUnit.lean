/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Kernels.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules

/-!
# Endomorphisms of the structure sheaf

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the spherical-twist theorem is applied
to `E = 𝒪_C` for the fibre `C` over `k̄`, and needs `E ≠ 0` and every nonzero endomorphism of `E`
to be invertible (`End(𝒪_C) = H⁰(C, 𝒪_C) = k̄`, a field).  This file proves both for any algebraic
space `X` whose ring of global functions `Γ(X, 𝒪_X)` (AxiomMath's `GlobalSectionRing` of the
structure sheaf of the small étale site) is a field, in `D(𝒪_X)` (`isIso_of_ne_zero`,
`not_isZero_structureObj`).

## Proof

An endomorphism `f` of the unit module `𝒪` is multiplication by the global section `f(1)`, so
`(f ≫ g)(1) = f(1) g(1)` (`endUnitSection_comp`).  If `f ≠ 0` then `f(1) ≠ 0` has an inverse `b`
in the field of global sections, and multiplication by `b` inverts `f`.  In `D(𝒪_X)` the functor
`M ↦ M[0]` is fully faithful (Mathlib).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

universe w v u

section Unit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})

/-- The global section `f(1)` of an endomorphism `f` of the unit module, as an element of the
ring of global sections. -/
def endUnitSection (f : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    Stacks.Cohomology.SiteModules.GlobalSectionRing R :=
  ⟨fun X => (f.val.app X).hom (1 : R.obj.obj X),
    fun {_ _} φ => ((SheafOfModules.unit R).unitHomEquiv f).property φ⟩

/-- An endomorphism of the ring `A` as a module over itself is multiplication by its value at
`1`. -/
theorem moduleCatEnd_apply {A : Type w} [Ring A] (φ : ModuleCat.of A A ⟶ ModuleCat.of A A)
    (a : A) : φ.hom a = a * φ.hom 1 := by
  have h := φ.hom.map_smul a (1 : A)
  rw [smul_eq_mul, mul_one] at h
  exact h

/-- **Composition of endomorphisms of the unit module is multiplication of global sections**:
`(f ≫ g)(1) = f(1) · g(1)`. -/
theorem endUnitSection_comp (f g : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    endUnitSection R (f ≫ g) = endUnitSection R f * endUnitSection R g :=
  Subtype.ext (funext fun X => moduleCatEnd_apply (A := R.obj.obj X) (g.val.app X)
    ((f.val.app X).hom (1 : R.obj.obj X)))

theorem endUnitSection_id : endUnitSection R (𝟙 _) = 1 :=
  Subtype.ext (funext fun _ => rfl)

theorem endUnitSection_injective : Function.Injective (endUnitSection R) := fun _ _ h =>
  (SheafOfModules.unit R).unitHomEquiv.injective
    (Subtype.ext (funext fun X => congrFun (congrArg Subtype.val h) X))

/-- Every global section is `f(1)` for an endomorphism `f` of the unit module. -/
theorem endUnitSection_surjective : Function.Surjective (endUnitSection R) := fun a =>
  ⟨(SheafOfModules.unit R).unitHomEquiv.symm ⟨fun j => (a.1 j : R.obj.obj j), fun φ => a.2 φ⟩,
    Subtype.ext (funext fun X => congrFun (congrArg Subtype.val
      ((SheafOfModules.unit R).unitHomEquiv.apply_symm_apply
        ⟨fun j => (a.1 j : R.obj.obj j), fun φ => a.2 φ⟩)) X)⟩

theorem endUnitSection_zero : endUnitSection R 0 = 0 :=
  Subtype.ext (funext fun _ => rfl)

/-- **A nonzero endomorphism of the unit module is invertible** when the ring of global sections
is a field. -/
theorem isIso_endUnit_of_ne_zero (hR : IsField (Stacks.Cohomology.SiteModules.GlobalSectionRing R))
    (f : SheafOfModules.unit R ⟶ SheafOfModules.unit R) (hf : f ≠ 0) : IsIso f := by
  have ha : endUnitSection R f ≠ 0 := fun h =>
    hf (endUnitSection_injective R (h.trans (endUnitSection_zero R).symm))
  obtain ⟨b, hb⟩ := hR.mul_inv_cancel ha
  obtain ⟨g, rfl⟩ := endUnitSection_surjective R b
  refine ⟨g, endUnitSection_injective R ?_, endUnitSection_injective R ?_⟩
  · rw [endUnitSection_comp, hb, endUnitSection_id]
  · rw [endUnitSection_comp, hR.mul_comm, hb, endUnitSection_id]

/-- **The unit module is nonzero** when its ring of global sections is a field. -/
theorem not_isZero_unit (hR : IsField (Stacks.Cohomology.SiteModules.GlobalSectionRing R)) :
    ¬ IsZero (SheafOfModules.unit R) := fun h => by
  have h1 : endUnitSection R (𝟙 _) = endUnitSection R 0 := congrArg _ (h.eq_of_src _ _)
  rw [endUnitSection_id, endUnitSection_zero] at h1
  exact hR.exists_pair_ne.elim fun x hx => hx.elim fun y hxy => hxy (by
    rw [← one_mul x, ← one_mul y, h1, zero_mul, zero_mul])

end Unit

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- `Γ(X, 𝒪_X)` is a field: the ring of global sections of the structure sheaf of the small étale
site of `X` (AxiomMath's `GlobalSectionRing`). -/
abbrev GlobalFunctionsIsField : Prop :=
  IsField (Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

variable {X}

/-- **Every nonzero endomorphism of `𝒪_X` in `D(𝒪_X)` is invertible** when `Γ(X, 𝒪_X)` is a field
(the first hypothesis of the spherical-twist theorem for `E = 𝒪_X`). -/
theorem isIso_of_ne_zero (hX : GlobalFunctionsIsField X)
    (t : Kernels.structureObj X ⟶ Kernels.structureObj X) (ht : t ≠ 0) : IsIso t := by
  obtain ⟨f, rfl⟩ :=
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).map_surjective t
  have hf : f ≠ 0 := fun h => ht (by subst h; exact Functor.map_zero _ _ _)
  have := isIso_endUnit_of_ne_zero _ hX f hf
  exact Functor.map_isIso _ f

/-- **`𝒪_X` is nonzero in `D(𝒪_X)`** when `Γ(X, 𝒪_X)` is a field. -/
theorem not_isZero_structureObj (hX : GlobalFunctionsIsField X) :
    ¬ IsZero (Kernels.structureObj X) := fun h =>
  not_isZero_unit _ hX (IsZero.of_full_of_faithful_of_isZero
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0) _ h)

end RelativeFM.Spaces.Elliptic
