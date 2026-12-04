/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.SphericalTwist.Twist

/-!
# Non-vacuity of the notions used for the Seidel–Thomas twist theorem

For `FourierMukai/SphericalTwist/Twist.lean` (Seidel–Thomas, Definition 2.9 and
Proposition 2.10).

## Main definitions

* `RelativeFM.SphericalTwist.NonVacuity.evaluationDataZero`: `EvaluationData` for the zero family
  (the zero functor).

## Main results

Each hypothesis-carrying notion is satisfiable on its own:

* `RelativeFM.SphericalTwist.NonVacuity.exists_finset_forall_eq_sum_comp`: for every object `U`,
  the set `{𝟙 U}` spans `End(U)` over itself: the hypothesis of `exists_dual_family` for `F = U`
  (and the field `IsSphericalFamily.finite` in that case);
* `RelativeFM.SphericalTwist.NonVacuity.isEquivalence_id_of_spanning`: the hypotheses of the
  spanning-family criterion `isEquivalence_of_spanning` hold for the identity functor and the
  family `E[n]` of shifts of an arbitrary object `E`.

## Implementation notes

No instance of all the hypotheses of `isEquivalence_twist` is built here.  A `d`-spherical object
`E` with `d ≠ 0` has `Hom(E, E[d]) ≠ 0` while every nonzero endomorphism of `E` is invertible.
In a semisimple triangulated category such as graded vector spaces over a field, an object with
this last property is a shift of the unit, and has no nonzero morphism to its `d`-th shift; so
the hypotheses of `isEquivalence_twist` (equivalently, `IsSphericalFamily`) have no instance
there.  An instance needs the bounded derived category of a non-semisimple abelian category
together with a functorial twist, which Mathlib does not provide ready-made.  The instance of all
the hypotheses together is the one the theorem is proved for: the structure sheaf of the curve
of GL26 §11 (`d = 1`), where the hypotheses are verified.

## Tags

spherical object, non-vacuity
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open scoped ZeroObject

namespace RelativeFM.SphericalTwist.NonVacuity

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `{𝟙 U}` spans `End(U)` over `End(U)`: the hypothesis of `exists_dual_family` holds for
`F = U`. -/
theorem exists_finset_forall_eq_sum_comp (U : C) :
    ∃ s : Finset (U ⟶ U), ∀ b : U ⟶ U, ∃ c : (U ⟶ U) → (U ⟶ U), b = ∑ a ∈ s, c a ≫ a :=
  ⟨{𝟙 U}, fun b => ⟨fun _ => b, by simp⟩⟩

/-- Evaluation data for the zero family: `G = 0`. -/
noncomputable def evaluationDataZero [HasZeroObject C] :
    EvaluationData (fun _ : ℤ => (0 : C)) where
  G := (Functor.const C).obj 0
  ev := 0
  coev _ _ := 0
  coev_comp _ _ _ _ := (isZero_zero C).eq_of_src _ _
  coev_ev _ _ _ := (isZero_zero C).eq_of_src _ _
  coev_natural _ _ _ := (isZero_zero C).eq_of_src _ _
  existsUnique_desc _ _ _ _ :=
    ⟨0, fun _ _ => (isZero_zero C).eq_of_src _ _, fun _ _ => (isZero_zero C).eq_of_src _ _⟩

end Preadditive

section Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The hypotheses of `isEquivalence_of_spanning` hold for the identity functor and the family of
shifts of any object. -/
theorem isEquivalence_id_of_spanning (E : C) : (𝟭 C).IsEquivalence :=
  isEquivalence_of_spanning (fun n : ℤ => E⟦n⟧)
    (fun n => ⟨n + 1, ⟨((shiftFunctorAdd' C n 1 (n + 1) rfl).app E).symm⟩⟩)
    (fun n => ⟨n - 1, ⟨((shiftFunctorAdd' C n (-1) (n - 1) (by omega)).app E).symm⟩⟩) (𝟭 C)
    (fun _ _ => Function.bijective_id) (fun _ _ _ => Function.bijective_id)
    (fun i => ⟨i, ⟨Iso.refl _⟩⟩) (fun _ _ => ⟨Iso.refl _⟩)

end Pretriangulated

end RelativeFM.SphericalTwist.NonVacuity
