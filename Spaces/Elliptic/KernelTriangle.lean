/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Kernels.Induced
import Spaces.Perfectness.Affine
import Spaces.Elliptic.DiagonalIdeal

/-!
# Triangles of integral transforms from triangles of kernels

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), used in the
proof of **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`) for the triangle of kernels
`𝓘_Δ ⟶ 𝒪 ⟶ RΔ_*𝒪 ⟶ 𝓘_Δ[1]` (GL26, proof of Proposition 11.4), and implicit in GL26 Appendix C
(`cmp:def:induced`): for a span `Y₁ ←p− W −q→ Y₂` and fixed `F ∈ D(𝒪_{Y₁})`, the functor
`K ↦ Φ_K F = Rq_*(Lp^*F ⊗^L K)` of the kernel is triangulated.

* `kernelFunctor p q F`: this functor, the composite of `Lp^*F ⊗^L -` and `Rq_*`;
* `spanTransformShiftIso p q K n : Φ_{K[n]} ≅ Φ_K[n]`, natural in the argument of the transform (the
  two-variable shift structure of `⊗^L`);
* `spanTransform_distinguished`: a distinguished triangle `T` of kernels gives distinguished
  triangles `Φ_{T₁}F ⟶ Φ_{T₂}F ⟶ Φ_{T₃}F ⟶ (Φ_{T₁}F)[1]`, the maps being `Φ` of the maps of `T`
  (`Kernels.spanTransformMap`) and the last one followed by `spanTransformShiftIso`.

No hypothesis on the spaces or the morphisms is needed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Pretriangulated
  AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Span

variable {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)

/-- The functor of the kernel, `K ↦ Rq_*(Lp^*F ⊗^L K)`, for fixed `F`. -/
abbrev kernelFunctor (F : D B S hS Y₁) : D B S hS W ⥤ D B S hS Y₂ :=
  (tensor W).obj ((pull p).obj F) ⋙ push q

/-- The morphism `kernelFunctor p q F ⟶ kernelFunctor p q F'` induced by `a : F ⟶ F'`. -/
def kernelFunctorMap {F F' : D B S hS Y₁} (a : F ⟶ F') :
    kernelFunctor p q F ⟶ kernelFunctor p q F' :=
  Functor.whiskerRight ((tensor W).map ((pull p).map a)) (push q)

instance kernelFunctorMap_commShift {F F' : D B S hS Y₁} (a : F ⟶ F') :
    NatTrans.CommShift (kernelFunctorMap p q a) ℤ := by
  have : NatTrans.CommShift ((tensor W).map ((pull p).map a)) ℤ :=
    (smallEtaleDerivedTensorProduct B S hS W).commShift₂.commShift_map ((pull p).map a)
  exact inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerRight ((tensor W).map ((pull p).map a)) (push q)) ℤ)

/-- `Φ_{K[n]} ≅ Φ_K[n]`, naturally: the kernel variable of `Rq_*(Lp^*(-) ⊗^L K)` commutes with the
shifts. -/
def spanTransformShiftIso (K : D B S hS W) (n : ℤ) :
    spanTransform p q (K⟦n⟧) ≅ spanTransform p q K ⋙ shiftFunctor (D B S hS Y₂) n :=
  NatIso.ofComponents (fun F => ((kernelFunctor p q F).commShiftIso n).app K)
    (fun a => (NatTrans.shift_app_comm (kernelFunctorMap p q a) n K).symm)

/-- **A distinguished triangle of kernels gives distinguished triangles of transforms**: for
`T` distinguished in `D(𝒪_W)` and `F ∈ D(𝒪_{Y₁})`, the triangle
`Φ_{T₁}F ⟶ Φ_{T₂}F ⟶ Φ_{T₃}F ⟶ (Φ_{T₁}F)[1]` is distinguished. -/
theorem spanTransform_distinguished (T : Triangle (D B S hS W))
    (hT : T ∈ distTriang (D B S hS W)) (F : D B S hS Y₁) :
    Triangle.mk ((spanTransformMap p q T.mor₁).app F) ((spanTransformMap p q T.mor₂).app F)
        ((spanTransformMap p q T.mor₃).app F ≫ (spanTransformShiftIso p q T.obj₁ 1).hom.app F) ∈
      distTriang (D B S hS Y₂) :=
  (kernelFunctor p q F).map_distinguished T hT

end Span

end RelativeFM.Spaces.Elliptic
