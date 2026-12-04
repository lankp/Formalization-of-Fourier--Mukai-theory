/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Hom-groups over an endomorphism ring whose nonzero elements are invertible

Auxiliary to the Seidel–Thomas twist theorem (`FourierMukai/SphericalTwist/Twist.lean`).

Let `U`, `F` be objects of a preadditive category.  The group `Hom(U, F)` is a left module over
`End(U)ᵐᵒᵖ`, acting by precomposition.  If every nonzero endomorphism of `U` is an isomorphism,
then `End(U)ᵐᵒᵖ` is a division ring (or zero), so a finitely generated `Hom(U, F)` has a finite
basis with its coordinate functionals.

## Main definitions

* `RelativeFM.SphericalTwist.moduleEndLeft`: the `End(U)ᵐᵒᵖ`-module structure on `Hom(U, F)`,
  the counterpart on the left of Mathlib's `CategoryTheory.Preadditive.moduleEndRight`.

## Main results

* `RelativeFM.SphericalTwist.exists_dual_family`: if every nonzero endomorphism of `U` is an
  isomorphism and `Hom(U, F)` is spanned over `End(U)` by a finite set, there are a finite set
  `s ⊆ Hom(U, F)` and additive maps `l a : Hom(U, F) ⟶ End(U)`, compatible with precomposition,
  such that `b = ∑ a ∈ s, l a b ≫ a` for every `b`.

## Implementation notes

`exists_dual_family` is stated with morphisms and compositions only (no `Module` in its
statement), which is the form its users need; its proof is Mathlib's existence of a basis of a
finitely generated module over a division ring (`Module.finBasis`), for the division ring
structure `DivisionRing.ofIsUnitOrEqZero` on `End(U)ᵐᵒᵖ`.  `moduleEndLeft` is a reducible
definition and a local instance of this file, not a global instance: Mathlib has the action
(`CategoryTheory.End.mulActionLeft`) but not the module structure.

## Tags

endomorphism ring, division ring, dual basis
-/

universe v u

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace RelativeFM.SphericalTwist

variable {C : Type u} [Category.{v} C] [Preadditive C] {U F : C}

/-- `Hom(U, F)` is a module over `End(U)ᵐᵒᵖ`, acting by precomposition: the counterpart on the
left of `CategoryTheory.Preadditive.moduleEndRight`. -/
abbrev moduleEndLeft : Module (End U)ᵐᵒᵖ (U ⟶ F) where
  smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
  smul_zero _ := comp_zero
  add_smul _ _ _ := Preadditive.add_comp _ _ _ _ _ _
  zero_smul _ := zero_comp

attribute [local instance] moduleEndLeft

/-- **Basis and dual family.**  If every nonzero endomorphism of `U` is an isomorphism and
`Hom(U, F)` is spanned over `End(U)` by a finite set, then there are a finite set
`s ⊆ Hom(U, F)` and additive maps `l a : Hom(U, F) ⟶ End(U)`, compatible with precomposition by
endomorphisms of `U`, such that `b = ∑ a ∈ s, l a b ≫ a` for every `b : U ⟶ F`. -/
theorem exists_dual_family (hU : ∀ t : U ⟶ U, t ≠ 0 → IsIso t)
    (h : ∃ s : Finset (U ⟶ F), ∀ b : U ⟶ F, ∃ c : (U ⟶ F) → (U ⟶ U), b = ∑ a ∈ s, c a ≫ a) :
    ∃ (s : Finset (U ⟶ F)) (l : (U ⟶ F) → ((U ⟶ F) →+ (U ⟶ U))),
      (∀ (a : U ⟶ F) (t : U ⟶ U) (b : U ⟶ F), l a (t ≫ b) = t ≫ l a b) ∧
        ∀ b : U ⟶ F, b = ∑ a ∈ s, l a b ≫ a := by
  classical
  rcases subsingleton_or_nontrivial (End U)ᵐᵒᵖ with hU₀ | hU₁
  · -- `𝟙 U = 0`, so `Hom(U, F) = 0`
    refine ⟨∅, fun _ => 0, fun _ _ _ => comp_zero.symm, fun b => ?_⟩
    have h1 : 𝟙 U = 0 := congrArg (fun r : (End U)ᵐᵒᵖ => r.unop.asHom) (Subsingleton.elim 1 0)
    rw [Finset.sum_empty, ← Category.id_comp b, h1, zero_comp]
  · -- `End(U)ᵐᵒᵖ` is a division ring and `Hom(U, F)` a finitely generated module over it
    let _ : DivisionRing (End U)ᵐᵒᵖ := DivisionRing.ofIsUnitOrEqZero fun r => by
      by_cases hr : r = 0
      · exact Or.inr hr
      · have := hU r.unop.asHom fun h0 => hr (unop_injective (End.ext h0))
        exact Or.inl (IsUnit.op ((isUnit_iff_isIso r.unop).2 this))
    have : Module.Finite (End U)ᵐᵒᵖ (U ⟶ F) := by
      obtain ⟨s, hs⟩ := h
      refine ⟨⟨s, eq_top_iff.2 fun b _ => ?_⟩⟩
      obtain ⟨c, rfl⟩ := hs b
      exact Submodule.sum_mem _ fun a ha =>
        Submodule.smul_mem _ (op (End.of (c a))) (Submodule.subset_span ha)
    let e := Module.finBasis (End U)ᵐᵒᵖ (U ⟶ F)
    -- the coordinate functionals of the basis `e`, as maps to `Hom(U, U)`
    let coord (i) : (U ⟶ F) →+ (U ⟶ U) := End.addEquiv.toAddMonoidHom.comp
      ((opAddEquiv.symm : (End U)ᵐᵒᵖ ≃+ End U).toAddMonoidHom.comp (e.coord i).toAddMonoidHom)
    have hcoord (i) (b : U ⟶ F) : coord i b ≫ e i = e.repr b i • e i := rfl
    refine ⟨Finset.univ.image e, fun a => ∑ i with e i = a, coord i, fun a t b => ?_, fun b => ?_⟩
    · simp only [AddMonoidHom.finsetSum_apply, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((e.coord i (op (End.of t) • b)).unop).asHom = t ≫ ((e.coord i b).unop).asHom
      rw [map_smul, smul_eq_mul, unop_mul, unop_op, End.mul_asHom]
    · rw [Finset.sum_image fun i _ j _ hij => e.injective hij]
      conv_lhs => rw [← e.sum_repr b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hcoord, AddMonoidHom.finsetSum_apply,
        Finset.sum_eq_single_of_mem i (by simp) fun j hj hne =>
          (hne (e.injective (Finset.mem_filter.1 hj).2)).elim]

end RelativeFM.SphericalTwist
