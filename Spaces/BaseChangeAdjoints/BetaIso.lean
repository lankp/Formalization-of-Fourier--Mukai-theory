/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.BetaPasting
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The `^*`-`^×` base change map of a square of isomorphisms

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7 and §9:
for the abstract data `PullPushData` (`FourierMukai/Prelim/BaseChangeMates.lean`) and a commutative
square whose vertical morphisms `p`, `p'` are isomorphisms, the base change map
`β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` of Lemma-Definition 7.15 is an isomorphism
(`isIso_beta_of_isIso`): `Rp_*` and `Rp'_*` are equivalences (`pushEquivalence`), so the units
and counits of `Rp_* ⊣ p^×`, `Rp'_* ⊣ (p')^×` are invertible, and `β_□` is a mate of the
isomorphism `θ_□⁻¹` between adjoint equivalences.  Mathlib only; nothing is assumed.

Used for the non-vacuity of GL26 Lemma 9.1 (`Spaces/BaseChangeAdjoints/NonVacuity.lean`): the
premises of `isIso_upperTimesBeta_app_of_etaleChartBaseChange` hold for an isomorphism `f`.
-/

noncomputable section

namespace RelativeFM.BaseChangeMates.PullPushData

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

/-- `Rp_*` is an equivalence for an isomorphism `p`, with quasi-inverse `R(p⁻¹)_*`. -/
def pushEquivalence {X Y : S} (p : X ⟶ Y) [IsIso p] : P.obj X ≌ P.obj Y :=
  CategoryTheory.Equivalence.mk (P.push p) (P.push (inv p))
    ((P.pushId X).symm ≪≫ eqToIso (by rw [IsIso.hom_inv_id]) ≪≫ P.pushComp p (inv p))
    ((P.pushComp (inv p) p).symm ≪≫ eqToIso (by rw [IsIso.inv_hom_id]) ≪≫ P.pushId Y)

/-- `Rp_*` is an equivalence for an isomorphism `p`. -/
theorem isEquivalence_push {X Y : S} (p : X ⟶ Y) [IsIso p] : (P.push p).IsEquivalence :=
  (P.pushEquivalence p).isEquivalence_functor

variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
  {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}

/-- For a commutative square whose vertical morphisms `p`, `p'` are isomorphisms (and with
invertible `θ_□`), the `^*`-`^×` base change map `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` is an
isomorphism. -/
theorem isIso_beta_of_isIso (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') [IsIso (P.theta sq)] [IsIso p] [IsIso p'] :
    IsIso (P.beta sq cp cp') := by
  have := P.isEquivalence_push p
  have := P.isEquivalence_push p'
  have := cp.isEquivalence_right_of_isEquivalence_left
  unfold beta mateEquiv
  dsimp only [Equiv.coe_fn_mk]
  infer_instance

end RelativeFM.BaseChangeMates.PullPushData
