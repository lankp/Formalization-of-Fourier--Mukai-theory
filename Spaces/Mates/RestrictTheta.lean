/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.Restrict

/-!
# The base change map of a restricted pullback pseudofunctor, as a natural transformation

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2
(`sec:base_change_morphisms`), **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`).  For a
pullback pseudofunctor with adjunctions `P` and restriction data `R` (full subcategories preserved
by `Lf^*` and `Rf_*`; `Spaces/Mates/Restrict.lean`), `Restriction.theta_app_hom` says that the
base change map `θ_□` of the restriction is, componentwise, that of `P`.  This file gives the same
statement as an equality of natural transformations:

* `Restriction.thetaLift R sq`: the natural transformation between the restricted functors whose
  component at `E` is `θ_□(E)` of `P`;
* `Restriction.theta_eq_thetaLift`: `θ_□` of the restriction is `thetaLift`;
* `Restriction.theta_eq_of_app`: `θ_□` of the restriction equals any natural transformation `τ`
  between the restricted functors whose components are those of `θ_□` of `P`.

The point is the form: an equality of natural transformations for an abstract `P` can be
instantiated at a pseudofunctor whose categories are expensive to unfold (the derived categories
of AxiomMath, `Spaces/Mates/ThetaBaseChange.lean`) and specialised by `congrArg`, where the
componentwise statement, restated in another spelling of the same terms, makes the kernel reduce
the functors involved.

Nothing is assumed; Mathlib and `Spaces/Mates/Restrict.lean` only.  Non-vacuity: as for
`Restriction` (`Restriction.top`).
-/

noncomputable section

namespace RelativeFM.Spaces.BaseChange.PullPseudofunctor.Restriction

open CategoryTheory CategoryTheory.Functor RelativeFM.BaseChangeMates

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] {P : PullPseudofunctor.{v, u, v₁, u₁} S}
  {W : ObjectProperty S} (R : P.Restriction W)
  {X' X Z' Z : W.FullSubcategory} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **The base change map of `P` on the subcategories**: for a commutative square of
`W.FullSubcategory`, the natural transformation `Rp_* ⋙ Lq^* ⟶ L(q')^* ⋙ Rp'_*` of the restricted
functors whose component at `E` is the component at `E` of `θ_□` (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`) of `P`. -/
def thetaLift (sq : CommSq p' q' q p) : R.push p ⋙ R.pull q ⟶ R.pull q' ⋙ R.push p' where
  app E := ObjectProperty.homMk ((P.toPullPushData.theta (commSq_hom sq)).app E.obj)
  naturality _ _ φ :=
    ObjectProperty.hom_ext _ ((P.toPullPushData.theta (commSq_hom sq)).naturality φ.hom)

@[simp] lemma thetaLift_app_hom (sq : CommSq p' q' q p) (E : (R.prop X.obj).FullSubcategory) :
    ((R.thetaLift sq).app E).hom = (P.toPullPushData.theta (commSq_hom sq)).app E.obj := rfl

/-- **The `^*`-`_*` base change map of the restriction is that of `P`**, as natural
transformations (GL26 Lemma-Definition 7.13, `def:upper_star_lower_star_bc`): `θ_□` of the
restricted data is `thetaLift`.  Componentwise this is `Restriction.theta_app_hom`. -/
theorem theta_eq_thetaLift (sq : CommSq p' q' q p) :
    R.restrict.toPullPushData.theta sq = R.thetaLift sq :=
  NatTrans.ext (funext fun E => ObjectProperty.hom_ext _ (theta_app_hom R sq E))

/-- `θ_□` of the restriction equals a natural transformation `τ` between the restricted functors
as soon as the components of `τ` are those of `θ_□` of `P`. -/
theorem theta_eq_of_app (sq : CommSq p' q' q p)
    (τ : R.push p ⋙ R.pull q ⟶ R.pull q' ⋙ R.push p')
    (h : ∀ E : (R.prop X.obj).FullSubcategory,
      (P.toPullPushData.theta (commSq_hom sq)).app E.obj = (τ.app E).hom) :
    R.restrict.toPullPushData.theta sq = τ :=
  NatTrans.ext (funext fun E => ObjectProperty.hom_ext _ ((theta_app_hom R sq E).trans (h E)))

end RelativeFM.Spaces.BaseChange.PullPseudofunctor.Restriction
