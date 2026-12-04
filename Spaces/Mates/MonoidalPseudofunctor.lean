/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.MonoidalBaseChange

/-!
# Lemma 2.13: `(^*, _*)` is an adjoint pair of monoidal pseudofunctors

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), **Lemma
2.13** (`lem:spacey_Lipman_Hashimoto`): for `Sp` the category of quasi-compact quasi-separated
algebraic spaces, `X^* = X_* = D_qc(X)`, `f^* = Lf^*`, `f_* = Rf_*` and `d_{f,g}`, `c_{f,g}` of
Stacks 0D6D, 0D6E, "this defines an adjoint pair `(^*, _*)` of monoidal `Δ`-pseudofunctors on `Sp`"
(Lipman (3.6.10)).  This file proves the monoidal clauses for the pseudofunctors `dqcPullPushData`
(`Spaces/Mates/Qcqs.lean`): the structure isomorphisms of `L(-)^*` and of `R(-)_*` are monoidal
natural isomorphisms.

## Main results

* `isMonoidal_pullId_qc`: `L(𝟙)^* ≅ 𝟭` is monoidal ("`d_{1,g}`, `d_{f,1}` are identities",
  compatibly with the monoidal structures).  From the unit law of `dqcPullPushData` at `𝟙`
  (`pull_comp_id`): `L(𝟙)^*` applied to it is a composite of monoidal maps (`d_{𝟙,𝟙}⁻¹`,
  `isMonoidal_pullComp_qc`), and `L(𝟙)^*` is faithful and strong monoidal
  (`isMonoidal_of_whiskerRight`).  No input beyond those of `d_{f,g}`.
* `isMonoidal_pushId_qc`, `isMonoidal_pushComp_qc`: `R(𝟙)_* ≅ 𝟭` and
  `c_{f,g} : R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` are monoidal for the lax monoidal structures of the right
  adjoints (`Adjunction.rightAdjointLaxMonoidal`, whose tensorator is the relative cup product,
  Stacks 0B6C, `BaseChangeAdjoints.pushPairing_eq_μ`): they are conjugate to `L(𝟙)^* ≅ 𝟭` and
  `d_{f,g}⁻¹` (`conj_id`, `conj_comp_inv`), hence monoidal by doctrinal adjunction
  (`BaseChangeAdjoints.isMonoidal_conjugateEquiv`).
* `dqcPullPushData_isMonoidal`: **Lemma 2.13, the monoidal pseudofunctor clauses** together, with
  the compatibility of `Lf^* ⊣ Rf_*` with the monoidal structures (`Adjunction.IsMonoidal`).

The other monoidal clauses of Lemma 2.13: `D_qc(X)` symmetric monoidal (`monoidalDqc`,
`symmetricDqc`, Stacks 0FPT) and closed (`monoidalClosedDqc`, `Spaces/Mates/MonoidalClosed.lean`);
`Lf^*` symmetric monoidal (`pullQcMonoidal`, `pullQcBraided`, Stacks 07A4); `d_{f,g}` monoidal
(`BaseChangeAdjoints.isMonoidal_pullComp_qc`); the projection maps of `Lf^* ⊣ Rf_*` invertible
(Stacks 08IN, `BaseChangeAdjoints.isIso_projectionFormulaMap_dqcPullPushData`).

## Elsewhere

"`D_qc(X)` is a closed `Δ`-category" (Lipman (3.6.7)(c), Definition 3.5.1: `⊗` a `Δ`-functor of
two variables, (2.4.3)) is `closedDeltaCategory_dqc` (`Spaces/Mates/DeltaMonoidal.lean`).

## Inputs

`Mates.PullTensorAssocInput`, `Mates.PullTensorCompInput`, `BaseChange.CompIsoAgreeInput`,
`Spaces.Tag08F4Input`, `Spaces.Tag08F5Input`, `Spaces.Tag08FAInput`.

## Non-vacuity

The hypotheses are statements of AxiomMath theorems; the structures exist for every morphism of
`Sp`, which contains the base space over an affine locally Noetherian base
(`Spaces/Mates/NonVacuity.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space Functor.LaxMonoidal Functor.OplaxMonoidal

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.BaseChange RelativeFM.Spaces.BaseChangeAdjoints

section General

variable {C D E : Type*} [Category C] [Category D] [Category E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E]

/-- **Monoidality is reflected by a faithful strong monoidal functor**: if `τ : G₁ ⟶ G₂` becomes
monoidal after composing with a faithful strong monoidal `F`, then `τ` is monoidal. -/
theorem isMonoidal_of_whiskerRight {G₁ G₂ : C ⥤ D} [G₁.LaxMonoidal] [G₂.LaxMonoidal]
    (F : D ⥤ E) [F.Monoidal] [F.Faithful] (τ : G₁ ⟶ G₂)
    [NatTrans.IsMonoidal (Functor.whiskerRight τ F)] : NatTrans.IsMonoidal τ := by
  constructor
  · apply F.map_injective
    have h := NatTrans.IsMonoidal.unit (τ := Functor.whiskerRight τ F)
    simp only [LaxMonoidal.comp_ε, Functor.whiskerRight_app, Category.assoc] at h
    rw [Functor.map_comp]
    exact (cancel_epi (ε F)).1 h
  · intro X Y
    apply F.map_injective
    have h := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerRight τ F) X Y
    simp only [LaxMonoidal.comp_μ, Functor.whiskerRight_app, Category.assoc] at h
    rw [LaxMonoidal.μ_natural_assoc] at h
    rw [Functor.map_comp, Functor.map_comp]
    exact (cancel_epi (μ F _ _)).1 h

end General

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hassoc : PullTensorAssocInput B S hS) (hcomp : PullTensorCompInput B S hS)
  (hA : CompIsoAgreeInput B S hS) (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FA : Tag08FAInput B S hS) {hZ : B.Contains (⊤_ Scheme.{u})}

/-- The adjunction `Lf^* ⊣ Rf_*` of `dqcPullPushData`, typed by the functors `pullQc`, `pushQc` of
`D_qc` (so that the monoidal structures of `D_qc` apply to it). -/
abbrev adjQc {X Y : Sp B S hS hZ} (f : X ⟶ Y) :
    pullQc h08F4 f.hom ⊣ pushQc h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs :=
  (dqcPullPushData hZ h08F4 h08FA).adj f

include hcomp hA in
/-- **GL26 Lemma 2.13, monoidal (`L(𝟙)^* ≅ 𝟭`), on `D_qc`**: the unit isomorphism of
`dqcPullPushData` is monoidal for `pullQcMonoidal` and the identity functor.  By the right unit law
`pull_comp_id` at `𝟙`, `L(𝟙)^*` applied to it is `d_{𝟙,𝟙}⁻¹` followed by identifications, monoidal
by `isMonoidal_pullComp_qc`; `L(𝟙)^* ≅ 𝟭` is faithful, so `isMonoidal_of_whiskerRight` applies. -/
theorem isMonoidal_pullId_qc (Y : Sp B S hS hZ) :
    letI := monoidalDqc Y.obj h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 (𝟙 Y : Y ⟶ Y).hom
    NatTrans.IsMonoidal (F₁ := pullQc h08F4 (𝟙 Y : Y ⟶ Y).hom) (F₂ := 𝟭 _)
      ((dqcPullPushData hZ h08F4 h08FA).pullId Y).hom := by
  let := monoidalDqc Y.obj h08F5
  let := pullQcMonoidal hassoc h08F4 h08F5 (𝟙 Y : Y ⟶ Y).hom
  let := pullQcMonoidal hassoc h08F4 h08F5 (𝟙 Y ≫ 𝟙 Y : Y ⟶ Y).hom
  let F : (Dqc Y.obj).FullSubcategory ⥤ (Dqc Y.obj).FullSubcategory := pullQc h08F4
      (𝟙 Y : Y ⟶ Y).hom
  let e₁ : F ≅ 𝟭 _ := (dqcPullPushData hZ h08F4 h08FA).pullId Y
  let e₂ : pullQc h08F4 (𝟙 Y ≫ 𝟙 Y : Y ⟶ Y).hom ≅ F ⋙ F := (dqcPullPushData hZ h08F4 h08FA).pullComp
      (𝟙 Y) (𝟙 Y)
  have : F.Faithful := Functor.Faithful.of_iso e₁.symm
  have : NatTrans.IsMonoidal e₂.hom :=
    isMonoidal_pullComp_qc hassoc hcomp hA h08F4 h08F5 h08FA (𝟙 Y) (𝟙 Y)
  have hk : (𝟙 Y ≫ 𝟙 Y : Y ⟶ Y).hom = (𝟙 Y : Y ⟶ Y).hom := by rw [Category.comp_id]
  have := isMonoidal_eqToHom_pullQc hassoc h08F4 h08F5 hk
  have hlaw : Functor.whiskerRight e₁.hom F =
      e₂.inv ≫ eqToHom (congrArg (fun k => pullQc h08F4 k) hk) ≫ (Functor.leftUnitor F).inv := by
    rw [← cancel_epi e₂.hom, Iso.hom_inv_id_assoc]
    exact (dqcPullPushData hZ h08F4 h08FA).pull_comp_id (𝟙 Y)
  have : NatTrans.IsMonoidal (Functor.whiskerRight e₁.hom F) := by
    rw [hlaw]
    infer_instance
  exact isMonoidal_of_whiskerRight F e₁.hom

include hcomp hA in
/-- **GL26 Lemma 2.13, monoidal (`R(𝟙)_* ≅ 𝟭`), on `D_qc`**: the unit isomorphism of `R(-)_*` of
`dqcPullPushData` is monoidal for the lax monoidal structure of `R(𝟙)_*` as right adjoint
(`Adjunction.rightAdjointLaxMonoidal`).  Its inverse is the conjugate of `L(𝟙)^* ≅ 𝟭` (`conj_id`),
monoidal by `isMonoidal_pullId_qc`, so this is doctrinal adjunction (`isMonoidal_conjugateEquiv`).
-/
theorem isMonoidal_pushId_qc (Y : Sp B S hS hZ) :
    letI := monoidalDqc Y.obj h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 (𝟙 Y : Y ⟶ Y).hom
    letI := (adjQc h08F4 h08FA (𝟙 Y)).rightAdjointLaxMonoidal
    NatTrans.IsMonoidal
        (F₁ := pushQc h08FA (𝟙 Y : Y ⟶ Y).hom (isQcqsHom (𝟙 Y)).qc (isQcqsHom (𝟙 Y)).qs)
      (F₂ := 𝟭 _) ((dqcPullPushData hZ h08F4 h08FA).pushId Y).hom := by
  let := monoidalDqc Y.obj h08F5
  let := pullQcMonoidal hassoc h08F4 h08F5 (𝟙 Y : Y ⟶ Y).hom
  let := (adjQc h08F4 h08FA (𝟙 Y)).rightAdjointLaxMonoidal
  let e : pullQc h08F4 (𝟙 Y : Y ⟶ Y).hom ≅ 𝟭 _ := (dqcPullPushData hZ h08F4 h08FA).pullId Y
  have : NatTrans.IsMonoidal e.hom := isMonoidal_pullId_qc hassoc hcomp hA h08F4 h08F5 h08FA Y
  let c : pushQc h08FA (𝟙 Y : Y ⟶ Y).hom (isQcqsHom (𝟙 Y)).qc (isQcqsHom (𝟙 Y)).qs ≅ 𝟭 _ :=
    (dqcPullPushData hZ h08F4 h08FA).pushId Y
  have : NatTrans.IsMonoidal c.inv := by
    rw [show c.inv = conjugateEquiv Adjunction.id (adjQc h08F4 h08FA (𝟙 Y)) e.hom from
      ((dqcPullPushData hZ h08F4 h08FA).conj_id Y).symm]
    exact isMonoidal_conjugateEquiv Adjunction.id (adjQc h08F4 h08FA (𝟙 Y)) e.hom
  have : NatTrans.IsMonoidal c.symm.hom := this
  exact (inferInstance : NatTrans.IsMonoidal c.symm.inv)

include hcomp hA in
/-- **GL26 Lemma 2.13, monoidal (`c_{f,g}`), on `D_qc`**: the composition isomorphism
`R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` of `dqcPullPushData` (Stacks 0D6E) is monoidal for the lax monoidal
structures of the right adjoints (`Adjunction.rightAdjointLaxMonoidal`, whose tensorator is the
relative cup product, `pushPairing_eq_μ`).  `c_{f,g}` is the conjugate of `d_{f,g}⁻¹`
(`PullPushData.conj_comp_inv`), monoidal by `isMonoidal_pullComp_qc`, so `c_{f,g}` is monoidal by
doctrinal adjunction (`isMonoidal_conjugateEquiv`). -/
theorem isMonoidal_pushComp_qc {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := monoidalDqc X.obj h08F5; letI := monoidalDqc Y.obj h08F5
    letI := monoidalDqc Z.obj h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 f.hom
    letI := pullQcMonoidal hassoc h08F4 h08F5 g.hom
    letI := pullQcMonoidal hassoc h08F4 h08F5 (f ≫ g).hom
    letI := (adjQc h08F4 h08FA f).rightAdjointLaxMonoidal
    letI := (adjQc h08F4 h08FA g).rightAdjointLaxMonoidal
    letI := (adjQc h08F4 h08FA (f ≫ g)).rightAdjointLaxMonoidal
    NatTrans.IsMonoidal (F₁ := pushQc h08FA (f ≫ g).hom (isQcqsHom (f ≫ g)).qc
        (isQcqsHom (f ≫ g)).qs)
      (F₂ := pushQc h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs ⋙
        pushQc h08FA g.hom (isQcqsHom g).qc (isQcqsHom g).qs)
      ((dqcPullPushData hZ h08F4 h08FA).pushComp f g).hom := by
  let := monoidalDqc X.obj h08F5; let := monoidalDqc Y.obj h08F5
  let := monoidalDqc Z.obj h08F5
  let := pullQcMonoidal hassoc h08F4 h08F5 f.hom
  let := pullQcMonoidal hassoc h08F4 h08F5 g.hom
  let := pullQcMonoidal hassoc h08F4 h08F5 (f ≫ g).hom
  let := (adjQc h08F4 h08FA f).rightAdjointLaxMonoidal
  let := (adjQc h08F4 h08FA g).rightAdjointLaxMonoidal
  let := (adjQc h08F4 h08FA (f ≫ g)).rightAdjointLaxMonoidal
  let e : pullQc h08F4 (f ≫ g).hom ≅ pullQc h08F4 g.hom ⋙ pullQc h08F4 f.hom :=
    (dqcPullPushData hZ h08F4 h08FA).pullComp f g
  have : NatTrans.IsMonoidal e.hom := isMonoidal_pullComp_qc hassoc hcomp hA h08F4 h08F5 h08FA f g
  rw [← (dqcPullPushData hZ h08F4 h08FA).conj_comp_inv f g]
  exact isMonoidal_conjugateEquiv (adjQc h08F4 h08FA (f ≫ g))
    ((adjQc h08F4 h08FA g).comp (adjQc h08F4 h08FA f)) e.inv

include hcomp hA in
/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), **the monoidal pseudofunctor clauses**: for
`dqcPullPushData` on `Sp`, with `Lf^*` monoidal by Stacks 07A4 (`pullQcMonoidal`) and `Rf_*` lax
monoidal as its right adjoint (`Adjunction.rightAdjointLaxMonoidal`, tensorator the relative cup
product of Stacks 0B6C):
1. `L(𝟙)^* ≅ 𝟭` and `d_{f,g} : L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` (Stacks 0D6D) are monoidal;
2. `R(𝟙)_* ≅ 𝟭` and `c_{f,g} : R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` (Stacks 0D6E) are monoidal;
3. each adjunction `Lf^* ⊣ Rf_*` is compatible with the monoidal structures
   (`Adjunction.IsMonoidal`).
`D_qc(X)` a closed `Δ`-category is `closedDeltaCategory_dqc` (`Spaces/Mates/DeltaMonoidal.lean`);
the `Δ` clauses for `d`, `c` and the adjunctions are `Spaces/Mates/DeltaQc.lean`. -/
theorem dqcPullPushData_isMonoidal :
    (∀ Y : Sp B S hS hZ,
      letI := monoidalDqc Y.obj h08F5
      letI := pullQcMonoidal hassoc h08F4 h08F5 (𝟙 Y : Y ⟶ Y).hom
      NatTrans.IsMonoidal (F₁ := pullQc h08F4 (𝟙 Y : Y ⟶ Y).hom) (F₂ := 𝟭 _)
        ((dqcPullPushData hZ h08F4 h08FA).pullId Y).hom) ∧
    (∀ {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z),
      letI := monoidalDqc X.obj h08F5; letI := monoidalDqc Y.obj h08F5
      letI := monoidalDqc Z.obj h08F5
      letI := pullQcMonoidal hassoc h08F4 h08F5 f.hom
      letI := pullQcMonoidal hassoc h08F4 h08F5 g.hom
      letI := pullQcMonoidal hassoc h08F4 h08F5 (f ≫ g).hom
      NatTrans.IsMonoidal (F₁ := pullQc h08F4 (f ≫ g).hom)
        (F₂ := pullQc h08F4 g.hom ⋙ pullQc h08F4 f.hom)
        ((dqcPullPushData hZ h08F4 h08FA).pullComp f g).hom) ∧
    (∀ Y : Sp B S hS hZ,
      letI := monoidalDqc Y.obj h08F5
      letI := pullQcMonoidal hassoc h08F4 h08F5 (𝟙 Y : Y ⟶ Y).hom
      letI := (adjQc h08F4 h08FA (𝟙 Y)).rightAdjointLaxMonoidal
      NatTrans.IsMonoidal
          (F₁ := pushQc h08FA (𝟙 Y : Y ⟶ Y).hom (isQcqsHom (𝟙 Y)).qc (isQcqsHom (𝟙 Y)).qs)
        (F₂ := 𝟭 _) ((dqcPullPushData hZ h08F4 h08FA).pushId Y).hom) ∧
    (∀ {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z),
      letI := monoidalDqc X.obj h08F5; letI := monoidalDqc Y.obj h08F5
      letI := monoidalDqc Z.obj h08F5
      letI := pullQcMonoidal hassoc h08F4 h08F5 f.hom
      letI := pullQcMonoidal hassoc h08F4 h08F5 g.hom
      letI := pullQcMonoidal hassoc h08F4 h08F5 (f ≫ g).hom
      letI := (adjQc h08F4 h08FA f).rightAdjointLaxMonoidal
      letI := (adjQc h08F4 h08FA g).rightAdjointLaxMonoidal
      letI := (adjQc h08F4 h08FA (f ≫ g)).rightAdjointLaxMonoidal
      NatTrans.IsMonoidal (F₁ := pushQc h08FA (f ≫ g).hom (isQcqsHom (f ≫ g)).qc
          (isQcqsHom (f ≫ g)).qs)
        (F₂ := pushQc h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs ⋙
          pushQc h08FA g.hom (isQcqsHom g).qc (isQcqsHom g).qs)
        ((dqcPullPushData hZ h08F4 h08FA).pushComp f g).hom) ∧
    (∀ {X Y : Sp B S hS hZ} (f : X ⟶ Y),
      letI := monoidalDqc X.obj h08F5; letI := monoidalDqc Y.obj h08F5
      letI := pullQcMonoidal hassoc h08F4 h08F5 f.hom
      letI := (adjQc h08F4 h08FA f).rightAdjointLaxMonoidal
      (adjQc h08F4 h08FA f).IsMonoidal) :=
  ⟨isMonoidal_pullId_qc hassoc hcomp hA h08F4 h08F5 h08FA,
    isMonoidal_pullComp_qc hassoc hcomp hA h08F4 h08F5 h08FA,
    isMonoidal_pushId_qc hassoc hcomp hA h08F4 h08F5 h08FA,
    isMonoidal_pushComp_qc hassoc hcomp hA h08F4 h08F5 h08FA,
    fun {X Y} f => by
      let := monoidalDqc X.obj h08F5; let := monoidalDqc Y.obj h08F5
      let := pullQcMonoidal hassoc h08F4 h08F5 f.hom
      exact inferInstance⟩

end RelativeFM.Spaces.Mates
