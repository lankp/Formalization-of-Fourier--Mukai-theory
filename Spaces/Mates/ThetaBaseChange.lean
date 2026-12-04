/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChange.ThetaSquare
import Spaces.Mates.BaseChange
import Spaces.Mates.RestrictTheta

/-!
# `θ_□` of GL26 Lemma 2.13 is AxiomMath's base change map on `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2
(`sec:base_change_morphisms`), **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`), for the
adjoint pair of pseudofunctors `dqcPullPushData hZ h08F4 h08FA` on `D_qc` of quasi-compact
quasi-separated algebraic spaces (**Lemma 2.13**, `lem:spacey_Lipman_Hashimoto`;
`Spaces/Mates/Qcqs.lean`).  The `^*`-`_*` base change map `θ_□ : Rp_* ⋙ Lq^* ⟶ L(q')^* ⋙ Rp'_*` of a
commutative square `q' ≫ p = p' ≫ q` of `Sp` is identified with the base change map of the Stacks
Project (07A7) as AxiomMath defines it:

* `dqcBaseChange h08F4 h08FA w`: the natural transformation of functors `D_qc(X) ⥤ D_qc(Z')` with
  components `smallEtaleDerivedModuleBaseChangeMap B S hS p q p' q' w K`.  It is AxiomMath's
  `quasicoherentDerivedBaseChange` (`Spaces/DualityRightAdjointBaseChange.lean`, outside the import
  closure of `Spaces`), written out by its body, between the functors of `dqcPullPushData`;
* **`dqcPullPushData_theta_eq_dqcBaseChange`**:
  `(dqcPullPushData …).theta sq = dqcBaseChange h08F4 h08FA w`, an equality of natural
  transformations;
* `dqcPullPushData_theta_app_hom_eq_baseChangeMap`: componentwise, in `D(𝒪_{Z'})`,
  `(θ_□(E)).hom = smallEtaleDerivedModuleBaseChangeMap B S hS p q p' q' w E.obj`;
* `dqcPullPushData_theta_eq_thetaLift`, `dqcPullPushData_theta_app_hom`: `θ_□` on `D_qc` is `θ_□` of
  `D(𝒪)` (`PullPseudofunctor.Restriction.theta_app_hom` in the spelling of `dqcPullPushData`).

## Use

`θ_□` is the 2-cell from which `β_□` (`BaseChangeAdjoints.upperTimesBeta`, GL26 Lemma-Definition
7.15) is built, as the mate of `θ_□⁻¹`; AxiomMath's base change map of Stacks 0E5D
(`quasicoherentDerivedRightAdjointBaseChangeMap`, the map of GL26 Lemma 9.1,
`lem:base_change_relative_formula`, as proved in `SpacesVerified`) is built in the same way from
`quasicoherentDerivedBaseChange`.  With the present file the two 2-cells are identified by
`dqcPullPushData_theta_eq_dqcBaseChange` and, in `SpacesVerified`,

```
example : dqcBaseChange h08F4 h08FA w =
    quasicoherentDerivedBaseChange p.hom q.hom p'.hom q'.hom w hpqc hpqs hp'qc hp'qs := rfl
```

(both sides are the structure with components `ObjectProperty.homMk
(smallEtaleDerivedModuleBaseChangeMap B S hS p.hom q.hom p'.hom q'.hom w K.obj)`; `pullQc` and
`pushQc` are the bodies of AxiomMath's `quasicoherentDerivedModulePullback` and
`quasicoherentDerivedPushforward`).

## Why the statements are spelled this way

See `Spaces/BaseChange/ThetaSquare.lean`: the kernel compares applications of structure
projections with arguments that are not syntactically equal by reducing the structures, which
does not terminate in practice for AxiomMath's derived categories.  Hence:

* the identifications are equalities of natural transformations whose two sides have syntactically
  the same type (the functors of `dqcPullPushData`), proved by instantiating lemmas about an
  abstract `PullPseudofunctor` (`Spaces/Mates/RestrictTheta.lean`);
* the componentwise statements are their images under `fun t ↦ (t.app E).hom`, and their
  right-hand sides are closed AxiomMath terms applied to `E.obj`;
* in `dqcPullPushData_theta_app_hom` the object of `D(𝒪_X)` under `E` is written with the property
  `(dqcRestriction …).prop X.obj` (which is `Dqc X.obj` by `rfl`) and not with `Dqc X.obj`: with
  the latter the statement is not checked by the kernel in reasonable time.

## Inputs

Stacks 08F4, 08FA (1) (in `dqcPullPushData`), and for the identification with AxiomMath's map the
agreement of AxiomMath's two spellings of Stacks 0D6D (`BaseChange.CompIsoAgreeInput`).

## Non-vacuity

`Spaces/Mates/NonVacuity.lean` (`Sp` contains the base space; `dqcPullPushData` carries no
hypothesis besides its tagged inputs).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.BaseChange RelativeFM.Spaces.BaseChange.PullPseudofunctor

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}
variable (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-! ### `θ_□` on `D_qc` is `θ_□` on `D(𝒪)` -/

/-- **`θ_□` on `D_qc` is the restriction of `θ_□` on `D(𝒪)`** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`), as natural transformations: for a commutative square of `Sp`, the
base change map of `dqcPullPushData` is the natural transformation whose component at `E ∈ D_qc(X)`
is the base change map of the pullback pseudofunctor of algebraic spaces at `E`
(`PullPseudofunctor.Restriction.thetaLift`). -/
theorem dqcPullPushData_theta_eq_thetaLift (sq : CommSq p' q' q p) :
    (dqcPullPushData hZ h08F4 h08FA).theta sq = (dqcRestriction hZ h08F4 h08FA).thetaLift sq :=
  Restriction.theta_eq_thetaLift (dqcRestriction hZ h08F4 h08FA) sq

/-- **`θ_□` on `D_qc` is, componentwise, `θ_□` on `D(𝒪)`** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`): `PullPseudofunctor.Restriction.theta_app_hom` for `dqcPullPushData`
and `E : (Dqc X.obj).FullSubcategory`.  On the right, the object of `D(𝒪_X)` under `E` is written
with the property `(dqcRestriction hZ h08F4 h08FA).prop X.obj`, which is `Dqc X.obj` by `rfl`
(module docstring). -/
theorem dqcPullPushData_theta_app_hom (sq : CommSq p' q' q p) (E : (Dqc X.obj).FullSubcategory) :
    (((dqcPullPushData hZ h08F4 h08FA).theta sq).app E).hom =
      ((pullPseudofunctor B S hS).toPullPushData.theta (Restriction.commSq_hom sq)).app
        (ObjectProperty.FullSubcategory.obj (C := (pullPseudofunctor B S hS).obj X.obj)
          (P := (dqcRestriction hZ h08F4 h08FA).prop X.obj) E) :=
  congrArg
    (fun t : (dqcPullPushData hZ h08F4 h08FA).push p ⋙ (dqcPullPushData hZ h08F4 h08FA).pull q ⟶
        (dqcPullPushData hZ h08F4 h08FA).pull q' ⋙ (dqcPullPushData hZ h08F4 h08FA).push p' =>
      (NatTrans.app t E).hom)
    (dqcPullPushData_theta_eq_thetaLift h08F4 h08FA sq)

/-! ### `θ_□` on `D_qc` is AxiomMath's base change map -/

/-- **The base change map of Stacks 07A7 on `D_qc`**: for a commutative square `q' ≫ p = p' ≫ q` of
quasi-compact quasi-separated algebraic spaces, the natural transformation
`Rp_* ⋙ Lq^* ⟶ L(q')^* ⋙ Rp'_*` of functors `D_qc(X) ⥤ D_qc(Z')` whose component at `K` is
AxiomMath's `smallEtaleDerivedModuleBaseChangeMap B S hS p q p' q' w K`.  This is the body of
AxiomMath's `quasicoherentDerivedBaseChange p q p' q' w …`
(`Spaces/DualityRightAdjointBaseChange.lean`, outside the import closure of `Spaces`), between the
functors of `dqcPullPushData`. -/
def dqcBaseChange (w : q'.hom ≫ p.hom = p'.hom ≫ q.hom) :
    (dqcPullPushData hZ h08F4 h08FA).push p ⋙ (dqcPullPushData hZ h08F4 h08FA).pull q ⟶
      (dqcPullPushData hZ h08F4 h08FA).pull q' ⋙ (dqcPullPushData hZ h08F4 h08FA).push p' where
  app K := ObjectProperty.homMk
    (smallEtaleDerivedModuleBaseChangeMap B S hS p.hom q.hom p'.hom q'.hom w K.obj)
  naturality _ _ u := ObjectProperty.hom_ext _
    (smallEtaleDerivedModuleBaseChangeMap_naturality B S hS p.hom q.hom p'.hom q'.hom w u.hom)

@[simp] theorem dqcBaseChange_app_hom (w : q'.hom ≫ p.hom = p'.hom ≫ q.hom)
    (E : (Dqc X.obj).FullSubcategory) :
    ((dqcBaseChange h08F4 h08FA w).app E).hom =
      smallEtaleDerivedModuleBaseChangeMap B S hS p.hom q.hom p'.hom q'.hom w E.obj := rfl

/-- **`θ_□` of Lemma 2.13 is the base change map of Stacks 07A7** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`; Lemma 2.13, `lem:spacey_Lipman_Hashimoto`): for a commutative square
`q' ≫ p = p' ≫ q` of quasi-compact quasi-separated algebraic spaces, the `^*`-`_*` base change map
`θ_□ : Rp_* ⋙ Lq^* ⟶ L(q')^* ⋙ Rp'_*` of `dqcPullPushData` is `dqcBaseChange`, the natural
transformation with components AxiomMath's `smallEtaleDerivedModuleBaseChangeMap` (the body of
AxiomMath's `quasicoherentDerivedBaseChange`).  Inputs: 08F4, 08FA (1), 0D6D. -/
theorem dqcPullPushData_theta_eq_dqcBaseChange (hA : CompIsoAgreeInput B S hS)
    (sq : CommSq p' q' q p) (w : q'.hom ≫ p.hom = p'.hom ≫ q.hom) :
    (dqcPullPushData hZ h08F4 h08FA).theta sq = dqcBaseChange h08F4 h08FA w :=
  Restriction.theta_eq_of_app (dqcRestriction hZ h08F4 h08FA) sq (dqcBaseChange h08F4 h08FA w)
    fun E => theta_app_eq_smallEtaleDerivedModuleBaseChangeMap hA (Restriction.commSq_hom sq) w
      E.obj

/-- `dqcPullPushData_theta_eq_dqcBaseChange` for the commutative square under a fibered square of
algebraic spaces (the square of `BaseChangeAdjoints.upperTimesBeta`). -/
theorem dqcPullPushData_theta_eq_dqcBaseChange_of_isPullback (hA : CompIsoAgreeInput B S hS)
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) :
    (dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq) =
      dqcBaseChange h08F4 h08FA sq.w :=
  dqcPullPushData_theta_eq_dqcBaseChange h08F4 h08FA hA (commSq_of_isPullback sq) sq.w

/-- **`θ_□(E)` of Lemma 2.13 is AxiomMath's base change map** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`; Stacks 07A7): for `E ∈ D_qc(X)`, the morphism of `D(𝒪_{Z'})` under
the component at `E` of the base change map of `dqcPullPushData` is
`smallEtaleDerivedModuleBaseChangeMap B S hS p q p' q' w E : Lq^* Rp_* E ⟶ Rp'_* L(q')^* E`.
Inputs: 08F4, 08FA (1), 0D6D. -/
theorem dqcPullPushData_theta_app_hom_eq_baseChangeMap (hA : CompIsoAgreeInput B S hS)
    (sq : CommSq p' q' q p) (w : q'.hom ≫ p.hom = p'.hom ≫ q.hom)
    (E : (Dqc X.obj).FullSubcategory) :
    (((dqcPullPushData hZ h08F4 h08FA).theta sq).app E).hom =
      smallEtaleDerivedModuleBaseChangeMap B S hS p.hom q.hom p'.hom q'.hom w E.obj :=
  congrArg
    (fun t : (dqcPullPushData hZ h08F4 h08FA).push p ⋙ (dqcPullPushData hZ h08F4 h08FA).pull q ⟶
        (dqcPullPushData hZ h08F4 h08FA).pull q' ⋙ (dqcPullPushData hZ h08F4 h08FA).push p' =>
      (NatTrans.app t E).hom)
    (dqcPullPushData_theta_eq_dqcBaseChange h08F4 h08FA hA sq w)

end RelativeFM.Spaces.Mates
