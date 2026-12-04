/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChange.PullPush
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactSupport
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
import Spaces.Duality.Basic
import Spaces.Mates.Restrict

/-!
# GL26 Lemma 2.13: `Lf^* ⊣ Rf_*` on `D_qc` of quasi-compact quasi-separated algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.2
(`sec:preliminaries_stacks_lipman_hashimoto`), **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`):

> Let `Sp` be the category of quasi-compact quasi-separated algebraic spaces over a base scheme.
> For `X ∈ Sp` set `X^* = X_* = D_qc(X)`, a closed `Δ`-category with product `⊗` and internal Hom.
> For `g : W → Y`, `f : Y → X` in `Sp` write `f^* := Lf^*`, `f_* := Rf_*`, and let `d_{f,g}`,
> `c_{f,g}` be as in Stacks 0D6D and 0D6E.  In the sense of Lipman (3.6.10), this defines an
> adjoint pair `(^*, _*)` of monoidal `Δ`-pseudofunctors on `Sp`.

## What is built

* `Sp hZ`: the category of quasi-compact quasi-separated algebraic spaces, the full subcategory of
  AxiomMath's `AlgebraicSpaces B S hS` on the spaces `X` that are quasi-compact
  (`IsQuasiCompactSpace`, Stacks 03E2) and quasi-separated over `ℤ`
  (`IsAbsolutelyQuasiSeparated … hZ`, Stacks 03BS).  Every morphism of `Sp` is quasi-compact and
  quasi-separated (`isQcqsHom`; AxiomMath's `isQuasiCompact_of_isQuasiCompactSpace`, Stacks 073B
  (1), and `isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source`, Stacks 03KR, both in the
  import closure of `Spaces`).
* `dqc hZ h08F4 h08FA : PullPseudofunctor (Sp hZ)` and
  **`dqcPullPushData hZ h08F4 h08FA : PullPushData (Sp hZ)`**: the adjoint pair of pseudofunctors.

## How `dqcPullPushData` renders Lipman (3.6.10)

`PullPushData` (`FourierMukai/Prelim/BaseChangeMates.lean`) is the structure.  The item labels of
Lipman's notes below are those cited in the proof of Lemma 2.13 in the manuscript.  For
`P := dqcPullPushData hZ h08F4 h08FA`:

* `X_* = X^* = D_qc(X)` — here: `P.obj X = (Dqc X.obj).FullSubcategory` (`dqcPullPushData_obj`)
* `(-)^*` is contravariant in the sense of Lipman (3.6.5), `f^* = Lf^*` — here:
  `P.pull f = pullQc h08F4 f.hom` (`dqcPullPushData_pull`), the restriction of AxiomMath's `Lf^*`
  (Stacks 08F4)
* `d_{f,g}` of Stacks 0D6D — here: `P.pullComp f g : L(f ≫ g)^* ≅ Lf^* Lg^*`, componentwise the
  inverse of AxiomMath's canonical `DerivedPullbackComposition.canonical`
  (`dqcPullPushData_pullComp_inv_app_hom`); `P.pullId : L(𝟙)^* ≅ 𝟭`
* "`d_{1,g} = d_{f,1}` are identities" and (3.6.5.2) commutes — here: `P.pull_id_comp`,
  `P.pull_comp_id`, `P.pull_assoc`.  Here `L(𝟙)^*` is isomorphic, not equal, to the identity
  functor, by `P.pullId`; the two unit laws say that `d_{1,g}` and `d_{f,1}` are the isomorphisms
  induced by it
* `(-)_*` is covariant in the sense of Lipman (3.6.5), `f_* = Rf_*` — here:
  `P.push f = pushQc h08FA f.hom …` (`dqcPullPushData_push`), the restriction of AxiomMath's `Rf_*`
  (Stacks 08FA (1), which needs `f` quasi-compact and quasi-separated: this is why the base category
  is `Sp`)
* `c_{f,g}` of Stacks 0D6E, "`c_{1,g} = c_{f,1}` are identities", (3.6.5.1) commutes — here:
  `P.pushComp f g : R(f ≫ g)_* ≅ Rg_* Rf_*`, `P.pushId`, `P.push_assoc`, `P.push_id_comp`,
  `P.push_comp_id`
* the adjunction `f^* ⊣ f_*` (Stacks 07A6; item (5) of the proof) — here: `P.adj f`, with the unit
  and counit of AxiomMath's `smallEtaleDerivedAdjunction` (`dqcPullPushData_adj_unit_app_hom`,
  `dqcPullPushData_adj_counit_app_hom`)
* the derived versions of Lipman (3.6.2), (3.6.2)^op: `d_{f,g}` and `c_{f,g}` are conjugate (item
  (4) of the proof) — here: `P.conj_comp`, `P.conj_id` (`dqcPullPushData_conj_comp`)

As in the Stacks Project (0D6E) and in AxiomMath (`smallEtaleDerivedPushforwardCompIso`),
`c_{f,g}` is *defined* as the conjugate of `d_{f,g}`, so the last row holds by construction and
the content is that the conjugate composition law is coherent (`PullPseudofunctor.push_assoc`,
…, `Spaces/BaseChange/OfPull.lean`).

## What is not rendered here

* **`Δ`** is proved in `Spaces/Mates/Delta.lean` (on `D(𝒪)`: `d_{f,g}`, `c_{f,g}` and the unit
  isomorphisms commute with the shifts; with `delta_pull`, `delta_push`, `delta_adj` below) and
  `Spaces/Mates/DeltaQc.lean` (on `D_qc`, with Stacks 06UQ), not in this file.
* **Monoidal.**  `Spaces/Mates/Monoidal.lean`: `D(𝒪_X)` and `D_qc(X)` are symmetric monoidal
  categories with product `⊗^L` and unit `𝒪_X` (Stacks 0FPT, 08F5);
  `Spaces/Mates/MonoidalClosed.lean`: "closed", `D_qc(X)` is monoidal closed with internal Hom
  `𝐑𝓗om(E, -)` of Lemma 2.11 (`monoidalClosedDqc`, `monoidalClosedDqcOfQcqs` with Stacks 0CR4);
  `Spaces/Mates/MonoidalPull.lean`, `Spaces/Mates/BraidedPull.lean`: `Lf^*` is a symmetric monoidal
  functor (Stacks 07A4, tagged inputs); `Spaces/BaseChangeAdjoints/MonoidalBaseChange.lean`:
  `d_{f,g}` is monoidal (`isMonoidal_pullComp_qc`); `Spaces/Mates/MonoidalPseudofunctor.lean`: so
  are `L(𝟙)^* ≅ 𝟭`, `R(𝟙)_* ≅ 𝟭` and `c_{f,g}` (`dqcPullPushData_isMonoidal`) for the lax monoidal
  structure of `Rf_*` as right adjoint of `Lf^*` (`Adjunction.rightAdjointLaxMonoidal`), whose
  tensorator is the relative cup product (Stacks 0B6C, `BaseChangeAdjoints.pushPairing_eq_μ`); the
  projection maps are invertible (Stacks 08IN,
  `BaseChangeAdjoints.isIso_projectionFormulaMap_dqcPullPushData`).
  `Spaces/Mates/DeltaMonoidal.lean`: `D_qc(X)` is a closed `Δ`-category in the sense of Lipman
  (3.6.7)(c) (`closedDeltaCategory_dqc`).

So this file proves the part of Lemma 2.13 that GL26 §7 uses (footnote `fn:lipman_is_formal`:
Lemmas 7.12, 7.13, 7.17, 7.21 are formal consequences of it): an adjoint pair of pseudofunctors
with conjugate structure isomorphisms.

## Assumptions

`Spaces.Tag08F4Input` (Stacks 08F4) and `Spaces.Tag08FAInput` (Stacks 08FA (1)), AxiomMath
theorems (`Spaces/AxiomMathInputs.lean`).  Nothing else.

## Non-vacuity

`Spaces/Mates/NonVacuity.lean`: over an affine, locally Noetherian base scheme, `Sp hZ` contains
the base space (`baseSp`); `dqcPullPushData` carries no hypothesis besides its two tagged inputs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### The category `Sp` of quasi-compact quasi-separated algebraic spaces -/

/-- An algebraic space is **quasi-compact and quasi-separated** (GL26 §2.2): quasi-compact
(Stacks 03E2) and quasi-separated over `ℤ` (Stacks 03BS). -/
def IsQcqs : ObjectProperty (AlgebraicSpaces B S hS) := fun X =>
  IsQuasiCompactSpace B S hS X.1 ∧ IsAbsolutelyQuasiSeparated B S hS hZ X.1

variable (B S hS) in
/-- **`Sp`** (GL26 Lemma 2.13): the category of quasi-compact quasi-separated algebraic spaces
over the base scheme `S`, a full subcategory of AxiomMath's `AlgebraicSpaces B S hS`. -/
abbrev Sp : Type (u + 1) := (IsQcqs (B := B) (S := S) (hS := hS) hZ).FullSubcategory

variable {hZ}

/-- Every morphism of `Sp` satisfies the hypotheses of Stacks 0E55 and 08FA: it is quasi-compact
(Stacks 073B (1), AxiomMath's `isQuasiCompact_of_isQuasiCompactSpace`) and quasi-separated
(Stacks 03KR, AxiomMath's `isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source`). -/
theorem isQcqsHom {X Y : Sp B S hS hZ} (f : X ⟶ Y) : Duality.IsQcqsHom hZ f.hom :=
  ⟨X.property.1, X.property.2, Y.property.2,
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y.obj.2 Y.property.2 X.property.1 f.hom.hom,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ X.obj.2 X.property.2
      f.hom.hom⟩

/-! ### The adjoint pair of pseudofunctors on `D_qc` -/

variable (hZ) (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)

/-- `D_qc(X) ⊆ D(𝒪_X)` is preserved by `Lf^*` (Stacks 08F4) and, for morphisms of `Sp`, by `Rf_*`
(Stacks 08FA (1)): restriction data for the pullback pseudofunctor of algebraic spaces. -/
def dqcRestriction : (pullPseudofunctor B S hS).Restriction (IsQcqs hZ) where
  prop X := Dqc X
  pull_mem f E hE := h08F4 f.hom E hE
  push_mem f E hE := h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs E hE

/-- The pullback pseudofunctor with adjunctions `X ↦ D_qc(X)`, `f ↦ Lf^* ⊣ Rf_*` on `Sp`: the
restriction of `pullPseudofunctor B S hS` (`Spaces/BaseChange/PullPush.lean`). -/
abbrev dqc : PullPseudofunctor (Sp B S hS hZ) := (dqcRestriction hZ h08F4 h08FA).restrict

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the adjoint pair of pseudofunctors: on the
category `Sp` of quasi-compact quasi-separated algebraic spaces, `X ↦ D_qc(X)` with
`f ↦ Lf^*` (contravariant, composition isomorphisms `d_{f,g}` of Stacks 0D6D), `f ↦ Rf_*`
(covariant, composition isomorphisms `c_{f,g}` of Stacks 0D6E), the adjunctions `Lf^* ⊣ Rf_*`
(Stacks 07A6), and the conjugacy of `d` and `c` (Lipman (3.6.2)), is a `PullPushData`: the
abstract setting of GL26 §7.2.

This renders the pseudofunctor and adjunction part of Lipman (3.6.10); the table in the module
docstring gives the correspondence field by field.  The `Δ` part is in `Spaces/Mates/DeltaQc.lean`.
The monoidal part is in `Spaces/Mates/Monoidal.lean`, `MonoidalClosed.lean`, `MonoidalPull.lean`,
`BraidedPull.lean` and `Spaces/BaseChangeAdjoints/MonoidalBaseChange.lean`; see the module
docstring.  Inputs: Stacks 08F4, 08FA (1). -/
abbrev dqcPullPushData : PullPushData (Sp B S hS hZ) := (dqc hZ h08F4 h08FA).toPullPushData

section Fields

variable {hZ h08F4 h08FA}

/-- Lemma 2.13: the value at `X` is `D_qc(X)`. -/
theorem dqcPullPushData_obj (X : Sp B S hS hZ) :
    (dqcPullPushData hZ h08F4 h08FA).obj X = (Dqc X.obj).FullSubcategory := rfl

/-- Lemma 2.13: `f^*` is `Lf^* : D_qc(Y) ⥤ D_qc(X)` (`Spaces.pullQc`). -/
theorem dqcPullPushData_pull {X Y : Sp B S hS hZ} (f : X ⟶ Y) :
    (dqcPullPushData hZ h08F4 h08FA).pull f = pullQc h08F4 f.hom := rfl

/-- Lemma 2.13: `f_*` is `Rf_* : D_qc(X) ⥤ D_qc(Y)` (`Spaces.pushQc`). -/
theorem dqcPullPushData_push {X Y : Sp B S hS hZ} (f : X ⟶ Y) :
    (dqcPullPushData hZ h08F4 h08FA).push f =
      pushQc h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs := rfl

/-- Lemma 2.13: the unit of `f^* ⊣ f_*` is the unit of AxiomMath's `Lf^* ⊣ Rf_*`
(Stacks 07A6). -/
theorem dqcPullPushData_adj_unit_app_hom {X Y : Sp B S hS hZ} (f : X ⟶ Y)
    (E : (Dqc Y.obj).FullSubcategory) :
    (((dqcPullPushData hZ h08F4 h08FA).adj f).unit.app E).hom =
      (pullPushAdj f.hom).unit.app E.obj := rfl

/-- Lemma 2.13: the counit of `f^* ⊣ f_*` is the counit of AxiomMath's `Lf^* ⊣ Rf_*`
(Stacks 07A6). -/
theorem dqcPullPushData_adj_counit_app_hom {X Y : Sp B S hS hZ} (f : X ⟶ Y)
    (E : (Dqc X.obj).FullSubcategory) :
    (((dqcPullPushData hZ h08F4 h08FA).adj f).counit.app E).hom =
      (pullPushAdj f.hom).counit.app E.obj := rfl

/-- Lemma 2.13: `d_{f,g}` is AxiomMath's canonical isomorphism `Lf^* Lg^* ≅ L(g ∘ f)^*` of
Stacks 0D6D (`DerivedPullbackComposition.canonical`); `pullComp f g` is its inverse. -/
theorem dqcPullPushData_pullComp_inv_app_hom {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : (Dqc Z.obj).FullSubcategory) :
    (((dqcPullPushData hZ h08F4 h08FA).pullComp f g).inv.app E).hom =
      ((DerivedPullbackComposition.canonical B S hS).iso f.hom g.hom (f.hom ≫ g.hom) rfl).hom.app
        E.obj := rfl

/-- Lemma 2.13, Lipman (3.6.2): the composition isomorphisms `d_{f,g}` of `(-)^*` and `c_{f,g}`
of `(-)_*` are conjugate with respect to `L(f ≫ g)^* ⊣ R(f ≫ g)_*` and the composite
adjunction. -/
theorem dqcPullPushData_conj_comp {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (((dqcPullPushData hZ h08F4 h08FA).adj g).comp ((dqcPullPushData hZ h08F4
        h08FA).adj f))
        ((dqcPullPushData hZ h08F4 h08FA).adj (f ≫ g))
        ((dqcPullPushData hZ h08F4 h08FA).pullComp f g).hom =
      ((dqcPullPushData hZ h08F4 h08FA).pushComp f g).inv :=
  (dqcPullPushData hZ h08F4 h08FA).conj_comp f g

end Fields

/-! ### The `Δ`-structure of `Lf^*`, `Rf_*` and of the adjunction, on `D(𝒪)` -/

section Delta

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- `Rf_*` commutes with the shifts, as a total right derived functor (AxiomMath). -/
instance push_commShift : (push f).CommShift ℤ :=
  inferInstanceAs ((smallEtaleDerivedModulePushforward B S hS f).CommShift ℤ)

/-- Lemma 2.13, `Δ`: `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` is a triangulated functor (Stacks 06YY, AxiomMath's
`isTriangulated_smallEtaleDerivedModulePullback`), for the commutation with shifts it carries as
a total left derived functor (`commShift_smallEtaleDerivedModulePullback`). -/
theorem delta_pull : (pull f).IsTriangulated :=
  isTriangulated_smallEtaleDerivedModulePullback B S hS f

/-- Lemma 2.13, `Δ`: the adjunction `Lf^* ⊣ Rf_*` is compatible with the shifts of `D(𝒪_Y)` and
`D(𝒪_X)`, i.e. its unit and counit are morphisms of `Δ`-functors (AxiomMath's
`smallEtaleDerivedModuleAdjunction_commShift`). -/
theorem delta_adj : (pullPushAdj f).CommShift ℤ :=
  smallEtaleDerivedModuleAdjunction_commShift B S hS f

/-- Lemma 2.13, `Δ`: `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` is a triangulated functor: it is the right adjoint
of the triangulated functor `Lf^*`, the adjunction being compatible with the shifts. -/
theorem delta_push : (push f).IsTriangulated :=
  haveI := delta_adj f
  haveI := delta_pull f
  (pullPushAdj f).isTriangulated_rightAdjoint

end Delta

/-! ### The right adjoints `f^×` -/

variable {hZ} (h0E55 : Duality.Tag0E55Input B S hS)

/-- `f^× : D_qc(Y) ⥤ D_qc(X)` for a morphism `f : X ⟶ Y` of `Sp` (`Duality.upperTimes`,
Stacks 0E55). -/
abbrev upperTimes {X Y : Sp B S hS hZ} (f : X ⟶ Y) :
    (Dqc Y.obj).FullSubcategory ⥤ (Dqc X.obj).FullSubcategory :=
  Duality.upperTimes h08FA h0E55 f.hom (isQcqsHom f)

/-- The adjunction `Rf_* ⊣ f^×` on `D_qc` for a morphism of `Sp` (`Duality.upperTimesAdj`, Stacks
0E55), as an adjunction of the functors of `dqcPullPushData`. -/
def upperTimesAdj {X Y : Sp B S hS hZ} (f : X ⟶ Y) :
    (dqcPullPushData hZ h08F4 h08FA).push f ⊣ upperTimes h08FA h0E55 f :=
  Duality.upperTimesAdj h08FA h0E55 f.hom (isQcqsHom f)

end RelativeFM.Spaces.Mates
