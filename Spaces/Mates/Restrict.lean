/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChange.OfPull

/-!
# Restricting a pullback pseudofunctor to full subcategories

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.2
(`sec:preliminaries_stacks_lipman_hashimoto`) and §7.2.  GL26 states the base change formalism for
`D_qc` of quasi-compact quasi-separated algebraic spaces, while `Lf^*`, `Rf_*` and their
pseudofunctoriality are constructed on all of `D(𝒪)` and for all morphisms
(`Spaces/BaseChange/PullPush.lean`).  This file is the categorical step between the two:

* `PullPseudofunctor.Restriction P W`: for a pullback pseudofunctor with adjunctions `P` on a
  category `S` (`Spaces/BaseChange/OfPull.lean`) and a class `W` of objects of `S`, a family of full
  subcategories `prop X ⊆ P.obj X` that `Lf^*` and `Rf_*` preserve *for morphisms between objects of
  `W`* (for `D_qc`: Stacks 08F4, and Stacks 08FA for morphisms of quasi-compact quasi-separated
  spaces);
* `Restriction.restrict`: the restricted pullback pseudofunctor with adjunctions on the full
  subcategory `W.FullSubcategory`, with values the full subcategories `prop X`.  Its functors are
  the restrictions (`ObjectProperty.lift`), the unit and counit of its adjunctions and its
  composition and unit isomorphisms are those of `P` (the pseudofunctor laws are inherited);
* the comparison of the base change maps: the `^*`-`_*` base change map `θ_□` of the restriction
  (GL26 Lemma-Definition 7.13) is, componentwise, that of `P` (`Restriction.theta_app_hom`), so it
  is invertible if and only if `θ_□` of `P` is invertible at every object of `prop`
  (`Restriction.isIso_theta_iff`).

Nothing is assumed; Mathlib and `Spaces/BaseChange/OfPull.lean` only.

## Non-vacuity

`Restriction.top` (all objects, all of `P.obj X`) is a restriction of every `P`; the geometric
instance is `D_qc` on quasi-compact quasi-separated algebraic spaces (`Spaces/Mates/Qcqs.lean`).
-/

noncomputable section

namespace RelativeFM.Spaces.BaseChange.PullPseudofunctor

open CategoryTheory CategoryTheory.Functor RelativeFM.BaseChangeMates

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPseudofunctor.{v, u, v₁, u₁} S)

/-- **Restriction data** for a pullback pseudofunctor with adjunctions `P` on `S`, relative to a
class `W` of objects of `S`: full subcategories `prop X` of the categories `P.obj X`, preserved by
`Lf^*` and by `Rf_*` for every morphism `f` between objects of `W`. -/
structure Restriction (W : ObjectProperty S) where
  /-- The full subcategory of `P.obj X` (in GL26: `D_qc(X) ⊆ D(𝒪_X)`). -/
  prop : ∀ X : S, ObjectProperty (P.obj X)
  /-- `Lf^*` preserves the subcategories, for `f` between objects of `W`. -/
  pull_mem : ∀ {X Y : W.FullSubcategory} (f : X ⟶ Y) (E : P.obj Y.obj),
    prop Y.obj E → prop X.obj ((P.pull f.hom).obj E)
  /-- `Rf_*` preserves the subcategories, for `f` between objects of `W`. -/
  push_mem : ∀ {X Y : W.FullSubcategory} (f : X ⟶ Y) (E : P.obj X.obj),
    prop X.obj E → prop Y.obj ((P.push f.hom).obj E)

namespace Restriction

variable {P} {W : ObjectProperty S} (R : P.Restriction W)

/-- The restriction of `Lf^*` to the full subcategories. -/
abbrev pull {X Y : W.FullSubcategory} (f : X ⟶ Y) :
    (R.prop Y.obj).FullSubcategory ⥤ (R.prop X.obj).FullSubcategory :=
  (R.prop X.obj).lift ((R.prop Y.obj).ι ⋙ P.pull f.hom) fun E => R.pull_mem f E.obj E.property

/-- The restriction of `Rf_*` to the full subcategories. -/
abbrev push {X Y : W.FullSubcategory} (f : X ⟶ Y) :
    (R.prop X.obj).FullSubcategory ⥤ (R.prop Y.obj).FullSubcategory :=
  (R.prop Y.obj).lift ((R.prop X.obj).ι ⋙ P.push f.hom) fun E => R.push_mem f E.obj E.property

@[simp] lemma pull_map_hom {X Y : W.FullSubcategory} (f : X ⟶ Y)
    {E E' : (R.prop Y.obj).FullSubcategory} (φ : E ⟶ E') :
    ((R.pull f).map φ).hom = (P.pull f.hom).map φ.hom := rfl

@[simp] lemma push_map_hom {X Y : W.FullSubcategory} (f : X ⟶ Y)
    {E E' : (R.prop X.obj).FullSubcategory} (φ : E ⟶ E') :
    ((R.push f).map φ).hom = (P.push f.hom).map φ.hom := rfl

/-- The restricted adjunction `Lf^* ⊣ Rf_*`: its unit and counit are those of `P`. -/
def adj {X Y : W.FullSubcategory} (f : X ⟶ Y) : R.pull f ⊣ R.push f :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun E => ObjectProperty.homMk ((P.adj f.hom).unit.app E.obj)
          naturality := fun _ _ φ =>
            ObjectProperty.hom_ext _ ((P.adj f.hom).unit.naturality φ.hom) }
      counit :=
        { app := fun E => ObjectProperty.homMk ((P.adj f.hom).counit.app E.obj)
          naturality := fun _ _ φ =>
            ObjectProperty.hom_ext _ ((P.adj f.hom).counit.naturality φ.hom) }
      left_triangle := by
        ext E
        simp
      right_triangle := by
        ext E
        simp }

@[simp] lemma adj_unit_app_hom {X Y : W.FullSubcategory} (f : X ⟶ Y)
    (E : (R.prop Y.obj).FullSubcategory) :
    ((R.adj f).unit.app E).hom = (P.adj f.hom).unit.app E.obj := rfl

@[simp] lemma adj_counit_app_hom {X Y : W.FullSubcategory} (f : X ⟶ Y)
    (E : (R.prop X.obj).FullSubcategory) :
    ((R.adj f).counit.app E).hom = (P.adj f.hom).counit.app E.obj := rfl

/-- The restriction of `L(𝟙)^* ≅ 𝟭`. -/
def pullId (X : W.FullSubcategory) : R.pull (𝟙 X) ≅ 𝟭 (R.prop X.obj).FullSubcategory :=
  NatIso.ofComponents (fun E => ObjectProperty.isoMk _ ((P.pullId X.obj).app E.obj))
    (fun φ => ObjectProperty.hom_ext _ ((P.pullId X.obj).hom.naturality φ.hom))

/-- The restriction of `L(f ≫ g)^* ≅ Lf^* Lg^*`. -/
def pullComp {X Y Z : W.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) :
    R.pull (f ≫ g) ≅ R.pull g ⋙ R.pull f :=
  NatIso.ofComponents (fun E => ObjectProperty.isoMk _ ((P.pullComp f.hom g.hom).app E.obj))
    (fun φ => ObjectProperty.hom_ext _ ((P.pullComp f.hom g.hom).hom.naturality φ.hom))

@[simp] lemma pullId_hom_app_hom (X : W.FullSubcategory) (E : (R.prop X.obj).FullSubcategory) :
    ((R.pullId X).hom.app E).hom = (P.pullId X.obj).hom.app E.obj := rfl

@[simp] lemma pullComp_hom_app_hom {X Y Z : W.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : (R.prop Z.obj).FullSubcategory) :
    ((R.pullComp f g).hom.app E).hom = (P.pullComp f.hom g.hom).hom.app E.obj := rfl

@[simp] lemma pullComp_inv_app_hom {X Y Z : W.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : (R.prop Z.obj).FullSubcategory) :
    ((R.pullComp f g).inv.app E).hom = (P.pullComp f.hom g.hom).inv.app E.obj := rfl

set_option linter.checkUnivs false in
/-- **The restricted pullback pseudofunctor with adjunctions** on `W.FullSubcategory`, with values
the full subcategories `prop X` of `P.obj X`. -/
abbrev restrict : PullPseudofunctor.{v, u, v₁, u₁} W.FullSubcategory where
  obj X := (R.prop X.obj).FullSubcategory
  pull f := R.pull f
  push f := R.push f
  adj f := R.adj f
  pullId X := R.pullId X
  pullComp f g := R.pullComp f g
  pull_assoc a b c := by
    ext E
    have h := congr_app (P.pull_assoc a.hom b.hom c.hom) E.obj
    simpa [ObjectProperty.eqToHom_hom] using h
  pull_id_comp f := by
    ext E
    have h := congr_app (P.pull_id_comp f.hom) E.obj
    simpa [ObjectProperty.eqToHom_hom] using h
  pull_comp_id f := by
    ext E
    have h := congr_app (P.pull_comp_id f.hom) E.obj
    simpa [ObjectProperty.eqToHom_hom] using h

/-! ### The base change maps of the restriction -/

section Square

variable {X' X Z' Z : W.FullSubcategory} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- The commutative square of `S` under a commutative square of `W.FullSubcategory`. -/
lemma commSq_hom (sq : CommSq p' q' q p) : CommSq p'.hom q'.hom q.hom p.hom :=
  ⟨congrArg (fun k => k.hom) sq.w⟩

/-- `λ_□` of the restriction is, componentwise, `λ_□` of `P`. -/
lemma lam_hom_app_hom (sq : CommSq p' q' q p) (E : (R.prop Z.obj).FullSubcategory) :
    ((R.restrict.toPullPushData.lam sq).hom.app E).hom =
      (P.toPullPushData.lam (commSq_hom sq)).hom.app E.obj := by
  simp only [PullPushData.lam, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, NatTrans.comp_app,
    eqToHom_app, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    pullComp_inv_app_hom, pullComp_hom_app_hom]

/-- **The `^*`-`_*` base change map of the restriction is that of `P`**: for a commutative square
of `W.FullSubcategory` and `E` in the subcategory `prop X`, the component at `E` of `θ_□` (GL26
Lemma-Definition 7.13, `PullPushData.theta`) of the restricted data is the component at `E` of
`θ_□` of `P`. -/
theorem theta_app_hom (sq : CommSq p' q' q p) (E : (R.prop X.obj).FullSubcategory) :
    ((R.restrict.toPullPushData.theta sq).app E).hom =
      (P.toPullPushData.theta (commSq_hom sq)).app E.obj := by
  change ((mate (R.adj p) (R.adj p') (R.restrict.toPullPushData.lam sq).hom).app E).hom =
    (mate (P.adj p.hom) (P.adj p'.hom) (P.toPullPushData.lam (commSq_hom sq)).hom).app E.obj
  rw [mate_app, mate_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, adj_unit_app_hom, push_map_hom,
    pull_map_hom, adj_counit_app_hom, lam_hom_app_hom]
  rfl

/-- `θ_□` of the restriction is invertible if and only if `θ_□` of `P` is invertible at every
object of the subcategory. -/
theorem isIso_theta_iff (sq : CommSq p' q' q p) :
    IsIso (R.restrict.toPullPushData.theta sq) ↔
      ∀ E : P.obj X.obj, R.prop X.obj E →
        IsIso ((P.toPullPushData.theta (commSq_hom sq)).app E) := by
  rw [NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h E hE
    have := h ⟨E, hE⟩
    rw [← ObjectProperty.isIso_hom_iff, theta_app_hom] at this
    exact this
  · intro h E
    rw [← ObjectProperty.isIso_hom_iff, theta_app_hom]
    exact h E.obj E.property

end Square

end Restriction

/-- The trivial restriction: all objects of `S` and all of `P.obj X`. -/
def Restriction.top (W : ObjectProperty S) : P.Restriction W where
  prop _ := ⊤
  pull_mem _ _ _ := trivial
  push_mem _ _ _ := trivial

end RelativeFM.Spaces.BaseChange.PullPseudofunctor
