/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChange.Cube
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction

/-!
# `θ_□` on `D(𝒪)` is AxiomMath's base change map of Stacks 07A7

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2
(`sec:base_change_morphisms`), **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`): the
`^*`-`_*` base change map `θ_□ : Lg^* Rf_* ⟶ Rf'_* L(g')^*` of a commutative square
`g' ≫ f = f' ≫ g` of algebraic spaces.  Here `θ_□` is `PullPushData.theta`
(`FourierMukai/Prelim/BaseChangeMates.lean`) of the pullback pseudofunctor of algebraic spaces
(`pullPseudofunctor B S hS`, `Spaces/BaseChange/PullPush.lean`).

This file identifies it with AxiomMath's base change map (Stacks 07A7), **named by AxiomMath's own
declarations**, on all of `D(𝒪_X)`:

* `theta_eq_smallEtaleDerivedBaseChangeSquare`: as natural transformations,
  `θ_□ = smallEtaleDerivedBaseChangeSquare B S hS f g f' g' w`;
* `theta_app_eq_smallEtaleDerivedModuleBaseChangeMap`: componentwise,
  `θ_□(E) = smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E`.

`Spaces/BaseChange/Cube.lean` (`theta_app_eq_baseChangeMap`) states the same for
`tensorPullPushData` and with AxiomMath's map written out by its body
(`Stacks.CategoryTheory.BaseChange.map …`), as the tagged inputs of `Spaces/BaseChange/Inputs.lean`
do.  AxiomMath's two declarations are in the import closure of `Spaces`, and they are equal to
these bodies by `rfl` (`twoSquare_eq_smallEtaleDerivedBaseChangeSquare`,
`baseChangeMap_eq_smallEtaleDerivedModuleBaseChangeMap`).

## Why the statements are spelled this way

The kernel compares two applications of a structure projection (`NatTrans.app`, `Functor.obj`,
`≫`, `⟶`) whose arguments are not syntactically equal by reducing the structures to weak head
normal form; for functors and natural transformations of AxiomMath's derived categories this does
not terminate in practice.  So the identification is proved as an equality of natural
transformations (closed terms, compared by unfolding definitions lazily), and the componentwise
statement is its image under `fun t ↦ t.app E`.  The left-hand sides are spelled
`(pullPseudofunctor B S hS).toPullPushData.theta sq`, which is syntactically what an instance of
a lemma about an abstract `PullPseudofunctor` (e.g. `PullPseudofunctor.Restriction.theta_app_hom`)
produces.

## Inputs

`CompIsoAgreeInput` (AxiomMath's two spellings of the composition isomorphism of Stacks 0D6D
agree; `Spaces/BaseChange/Inputs.lean`).  Nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space
  RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- AxiomMath's base change square `smallEtaleDerivedBaseChangeSquare` (Stacks 07A7, as a natural
transformation `Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*`) is its body in the spelling of `Spaces`
(`Spaces/BaseChange/Inputs.lean`). -/
theorem twoSquare_eq_smallEtaleDerivedBaseChangeSquare (w : g' ≫ f = f' ≫ g) :
    Stacks.CategoryTheory.BaseChange.twoSquare (pullPushAdj f) (pullPushAdj f')
        (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)) =
      smallEtaleDerivedBaseChangeSquare B S hS f g f' g' w := rfl

/-- AxiomMath's base change map `smallEtaleDerivedModuleBaseChangeMap` (Stacks 07A7) is its body
in the spelling of `Spaces`: the right-hand side of `theta_app_eq_baseChangeMap` and of the tagged
inputs of `Spaces/BaseChange/Inputs.lean`. -/
theorem baseChangeMap_eq_smallEtaleDerivedModuleBaseChangeMap (w : g' ≫ f = f' ≫ g)
    (E : D B S hS X) :
    Stacks.CategoryTheory.BaseChange.map (pullPushAdj f) (pullPushAdj f') (moduleCompIso f' g)
        (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)) E =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E := rfl

/-- `θ_□` of the pullback pseudofunctor of algebraic spaces is the mate of the comparison of the
two composites of derived pullbacks around the square, in the spelling of `Spaces`. -/
theorem theta_eq_twoSquare (hA : CompIsoAgreeInput B S hS) (sq : CommSq f' g' g f)
    (w : g' ≫ f = f' ≫ g) :
    (pullPseudofunctor B S hS).toPullPushData.theta sq =
      Stacks.CategoryTheory.BaseChange.twoSquare (pullPushAdj f) (pullPushAdj f')
        (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)) :=
  (theta_eq_mate sq).trans ((mate_lam_eq hA sq w).trans (twoSquare_eq_mate w).symm)

/-- **`θ_□` is AxiomMath's base change square** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`; Stacks 07A7): for a commutative square `g' ≫ f = f' ≫ g` of
algebraic spaces (Mathlib's `CommSq f' g' g f`), the base change map
`θ_□ : Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*` of the pullback pseudofunctor of algebraic spaces is
AxiomMath's `smallEtaleDerivedBaseChangeSquare`, as natural transformations of functors
`D(𝒪_X) ⥤ D(𝒪_{Y'})`.  Input: the agreement of AxiomMath's two spellings of Stacks 0D6D. -/
theorem theta_eq_smallEtaleDerivedBaseChangeSquare (hA : CompIsoAgreeInput B S hS)
    (sq : CommSq f' g' g f) (w : g' ≫ f = f' ≫ g) :
    (pullPseudofunctor B S hS).toPullPushData.theta sq =
      smallEtaleDerivedBaseChangeSquare B S hS f g f' g' w :=
  (theta_eq_twoSquare hA sq w).trans (twoSquare_eq_smallEtaleDerivedBaseChangeSquare w)

/-- **`θ_□(E)` is AxiomMath's base change map** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`; Stacks 07A7): the component at `E ∈ D(𝒪_X)` of the base change
map of the pullback pseudofunctor of algebraic spaces is
`smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E : Lg^* Rf_* E ⟶ Rf'_* L(g')^* E`.
Input: the agreement of AxiomMath's two spellings of Stacks 0D6D. -/
theorem theta_app_eq_smallEtaleDerivedModuleBaseChangeMap (hA : CompIsoAgreeInput B S hS)
    (sq : CommSq f' g' g f) (w : g' ≫ f = f' ≫ g) (E : D B S hS X) :
    ((pullPseudofunctor B S hS).toPullPushData.theta sq).app E =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E :=
  (congrArg (fun t => NatTrans.app t E) (theta_eq_twoSquare hA sq w)).trans
    (baseChangeMap_eq_smallEtaleDerivedModuleBaseChangeMap w E)

end RelativeFM.Spaces.BaseChange
