/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Tags.Attribute
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The right mate of a natural transformation

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.1
(`sec:mates`), for functors between categories: the right mate of **Lemma 7.2(2)**
(`lem:mates_bijection`, Definition 7.3) as a function, and **Lemma 7.11(2)**
(`lem:when_mate_correspondence_preserves_isos`).  The statements of §7.1 in an arbitrary
2-category are in `FourierMukai/Prelim/MatesBicategory.lean`.

For adjunctions `adj : F ⊣ G` and `adj' : F' ⊣ G'`, a natural transformation
`α : H ⋙ F' ⟶ F ⋙ K` (the paper's `α : F'H ⟶ KF`) has the right mate
`mate adj adj' α : G ⋙ H ⟶ K ⋙ G'` (the paper's `β : HG ⟶ G'K`).

## Main definitions

* `RelativeFM.mate`: the right mate, by the unit-counit formula of Lemma 7.2(2).

## Main results

* `RelativeFM.mate_eq_mateEquiv`: `mate adj adj' α` is Mathlib's `mateEquiv adj adj' α`.
* `RelativeFM.mate_app`: its components, `η' ≫ G'(α) ≫ G'K(ε)`.
* `RelativeFM.isIso_mate`, `RelativeFM.isIso_of_isIso_mate`, `RelativeFM.isIso_mate_iff`:
  Lemma 7.11(2) for functors: the mate of an isomorphism is an isomorphism when the unit of
  `adj'` and the counit of `adj` are, and conversely when the unit of `adj` and the counit of
  `adj'` are.

## Implementation notes

The bijection of Lemma 7.2(2) is Mathlib's `CategoryTheory.mateEquiv adj adj'`, and the left
mate is its inverse `(mateEquiv adj adj').symm`.  `mate` is the function underlying it, kept as a
definition because the base change maps of §7.2 (`BaseChangeMates.PullPushData.theta`, …) and
their uses for algebraic spaces are written with it.

## Tags

mate, adjunction, base change
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} B]
  {F : C ⥤ D} {G : D ⥤ C} {F' : E ⥤ B} {G' : B ⥤ E}
  {H : C ⥤ E} {K : D ⥤ B}

/-- The **right mate** of `α : H ⋙ F' ⟶ F ⋙ K` with respect to `adj : F ⊣ G` and
`adj' : F' ⊣ G'` (GL26 **Lemma 7.2(2)**, `lem:mates_bijection`; Definition 7.3):
`(G ⋙ H) ◁ adj'.unit`, then `G ◁ (α ▷ G')`, then `adj.counit ▷ (K ⋙ G')`, with the associators and
unitors inserted.  It is the function underlying Mathlib's `mateEquiv` (`mate_eq_mateEquiv`). -/
@[paper GL26 "lem:mates_bijection2" "for functors, the right mate"]
def mate (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) :
    G ⋙ H ⟶ K ⋙ G' :=
  (rightUnitor _).inv ≫
  whiskerLeft (G ⋙ H) adj'.unit ≫
  (associator _ _ _).hom ≫ whiskerLeft _ (associator _ _ _).inv ≫
  whiskerLeft G (whiskerRight α G') ≫
  whiskerLeft _ (associator _ _ _).hom ≫ (associator _ _ _).inv ≫
  whiskerRight adj.counit (K ⋙ G') ≫
  (leftUnitor _).hom

/-- `mate` is the function underlying Mathlib's mate bijection `mateEquiv`. -/
theorem mate_eq_mateEquiv (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) :
    mate adj adj' α = mateEquiv adj adj' α := rfl

/-- The components of the right mate: the unit of `adj'`, then `G'` of `α`, then `G' K` of the
counit of `adj`. -/
@[simp]
theorem mate_app (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) (d : D) :
    (mate adj adj' α).app d =
      adj'.unit.app (H.obj (G.obj d)) ≫
        G'.map (α.app (G.obj d)) ≫ G'.map (K.map (adj.counit.app d)) := by
  simp [mate]

/-! ### Lemma 7.11(2): mates of isomorphisms -/

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos`) for functors, from `α` to
its mate: if the unit of `adj'` and the counit of `adj` are isomorphisms, then the mate of an
isomorphism is an isomorphism.  (Only these two of the four units and counits occur in the
formula for the right mate.) -/
theorem isIso_mate (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) [IsIso α]
    [IsIso adj'.unit] [IsIso adj.counit] : IsIso (mate adj adj' α) := by
  unfold mate
  infer_instance

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos`) for functors, from the mate
to `α`: if the unit of `adj` and the counit of `adj'` are isomorphisms, then `α` is an isomorphism
as soon as its mate is.  (Only these two occur in the formula for the left mate.) -/
theorem isIso_of_isIso_mate (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K)
    [IsIso adj.unit] [IsIso adj'.counit] [IsIso (mate adj adj' α)] : IsIso α := by
  rw [← (mateEquiv adj adj').symm_apply_apply α, ← mate_eq_mateEquiv, mateEquiv_symm_apply]
  infer_instance

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos`) for functors: if both
adjunctions are adjoint equivalences, the mate correspondence preserves and reflects
isomorphisms. -/
@[paper GL26 "lem:when_mate_correspondence_preserves_isos2" "for functors"]
theorem isIso_mate_iff (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K)
    [IsIso adj.unit] [IsIso adj.counit] [IsIso adj'.unit] [IsIso adj'.counit] :
    IsIso (mate adj adj' α) ↔ IsIso α :=
  ⟨fun _ => isIso_of_isIso_mate adj adj' α, fun _ => isIso_mate adj adj' α⟩

end RelativeFM
