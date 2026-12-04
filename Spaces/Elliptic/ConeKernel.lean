/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# The fibre of a morphism identified with an epimorphism in degree zero

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11:
"Since `f` is proper, the diagonal `Δ_f` is a closed immersion.  Hence, `𝓘_{Δ_f}` is the negative
shift of the cone of the unit `𝒪_{Y ×_X Y} → R(Δ_f)_*𝒪_Y`" (proof of Theorem 1.7,
`thm:elliptic_fibration_autoequivalence`).

This file proves the categorical half of that identification, for any abelian category `A`:
if a distinguished triangle `X ⟶ Y ⟶ C ⟶ X[1]` of `D(A)` has its first morphism identified, through
isomorphisms `X ≅ M[0]` and `Y ≅ N[0]`, with `v[0]` for an epimorphism `v : M ⟶ N` of `A`, then
`C[-1] ≅ (ker v)[0]` (`nonempty_shift_obj₃_iso_single_kernel`).  Mathlib only.

The geometric half (for a closed immersion `g`, the unit `𝒪 ⟶ Rg_*𝒪` is `w[0]` for an
epimorphism `w` with the kernel of the structure map) is `Spaces/Elliptic/IdealSheaf.lean`.

## Proof

The short exact sequence `0 ⟶ ker v ⟶ M ⟶ N ⟶ 0` gives a distinguished triangle of `D(A)`
(Mathlib's `DerivedCategory.triangleOfSES`); its rotation and the given triangle have isomorphic
first morphisms, hence isomorphic third objects (`Pretriangulated.exists_iso_of_arrow_iso`):
`C ≅ (ker v)[0][1]`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace RelativeFM.Spaces.Elliptic

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The short complex `ker v ⟶ M ⟶ N` of a morphism `v : M ⟶ N`. -/
def kernelShortComplex {M N : A} (v : M ⟶ N) : ShortComplex A :=
  ShortComplex.mk (kernel.ι v) v (kernel.condition v)

/-- `0 ⟶ ker v ⟶ M ⟶ N ⟶ 0` is short exact for an epimorphism `v`. -/
theorem kernelShortComplex_shortExact {M N : A} (v : M ⟶ N) [Epi v] :
    (kernelShortComplex v).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel v)
  mono_f := by dsimp [kernelShortComplex]; infer_instance
  epi_g := by dsimp [kernelShortComplex]; infer_instance

/-- The same short exact sequence, as complexes concentrated in degree zero. -/
theorem shortExact_single_kernelShortComplex {M N : A} (v : M ⟶ N) [Epi v] :
    ((kernelShortComplex v).map
      (HomologicalComplex.single A (ComplexShape.up ℤ) 0)).ShortExact :=
  (kernelShortComplex_shortExact v).map_of_exact _

variable [HasDerivedCategory.{w} A]

/-- **The fibre of a morphism identified with an epimorphism in degree zero is its kernel**: in
`D(A)`, let `T` be a distinguished triangle and let `T.mor₁` be identified, through isomorphisms
`T.obj₁ ≅ M[0]` and `T.obj₂ ≅ N[0]`, with `v[0]` for an epimorphism `v : M ⟶ N` of `A`.  Then
`T.obj₃[-1] ≅ (ker v)[0]`. -/
theorem nonempty_shift_obj₃_iso_single_kernel {M N : A} (v : M ⟶ N) [Epi v]
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang (DerivedCategory A))
    (e₁ : T.obj₁ ≅ (DerivedCategory.singleFunctor A 0).obj M)
    (e₂ : T.obj₂ ≅ (DerivedCategory.singleFunctor A 0).obj N)
    (w : T.mor₁ ≫ e₂.hom = e₁.hom ≫ (DerivedCategory.singleFunctor A 0).map v) :
    Nonempty ((T.obj₃)⟦(-1 : ℤ)⟧ ≅ (DerivedCategory.singleFunctor A 0).obj (kernel v)) := by
  let S := (kernelShortComplex v).map (HomologicalComplex.single A (ComplexShape.up ℤ) 0)
  have hS : S.ShortExact := shortExact_single_kernelShortComplex v
  let T' := (DerivedCategory.triangleOfSES hS).rotate
  have hT' : T' ∈ distTriang _ :=
    rot_of_distTriang _ (DerivedCategory.triangleOfSES_distinguished hS)
  let iso := DerivedCategory.singleFunctorIsoCompQ A 0
  let e : Arrow.mk T.mor₁ ≅ Arrow.mk T'.mor₁ :=
    Arrow.isoMk (e₁ ≪≫ iso.app M) (e₂ ≪≫ iso.app N) (by
      change (e₁.hom ≫ iso.hom.app M) ≫
          (CochainComplex.singleFunctor A 0 ⋙ DerivedCategory.Q).map v =
        T.mor₁ ≫ e₂.hom ≫ iso.hom.app N
      rw [reassoc_of% w, Category.assoc, iso.hom.naturality v])
  obtain ⟨e', -, -⟩ := exists_iso_of_arrow_iso _ _ hT hT' e
  exact ⟨(shiftFunctor _ (-1 : ℤ)).mapIso (Triangle.π₃.mapIso e') ≪≫
    (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).app _ ≪≫ (iso.app (kernel v)).symm⟩

end RelativeFM.Spaces.Elliptic
