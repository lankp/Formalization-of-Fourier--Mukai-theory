/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.UpperTimes
import Spaces.InternalHom.Pullback
import Spaces.BoxGeneration.Lemma54
import Spaces.QuasiPerfectRest.StructureQc

/-!
# GL26 Lemma 9.2 (`lem:base_change_relative_dualizing_complex`): base change for relative duals

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`), **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`):
for a fibered square of Noetherian algebraic spaces `g' : X' ⟶ X`, `f' : X' ⟶ S'`, `f : X ⟶ S`,
`g : S' ⟶ S` with `f` proper and flat, `g` quasi-affine and `E ∈ D^b_coh(X)` `f`-perfect, the
canonical morphism

`θ_E : L(g')^* 𝐑𝓗om(E, f^!𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, L(g')^* f^!𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, (f')^!𝒪_{S'})`

(the pullback–Hom morphism of Stacks 08JF, then `𝐑𝓗om(1, β_{f,g}(𝒪_S))`) is an isomorphism.
(In this file the spaces are named as in `UpperTimes.lean`: `f : Y ⟶ X`, `g : X' ⟶ X`.)

## What is proved

* `relativeDualBaseChange … E`, **the morphism `θ_E`**, for a fibered square of quasi-compact
  quasi-separated spaces with invertible `θ_□`, coherators of `Y`, `Y'` (GL26 Lemma 2.11:
  `𝐑𝓗om = qcHom`) and any `E ∈ D_qc(Y)`: GL26's composite, with `f^× ≅ f^!` (Lemma 2.22), the
  first morphism `InternalHom.qcHomPullbackMap` (GL26 Lemma 2.16) and the second
  `𝐑𝓗om(1, -)` of `betaStructure`, i.e. of `β_{f,g}(𝒪_S)` (`upperTimesBeta`) followed by
  `(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`.
* `RelativeDualBaseChangeStatement`: **Lemma 9.2**, the statement, proved as
  `isIso_relativeDualBaseChange_of_pullbackCompactGenerator` (`Lemma92.lean`).

## The general case

Lemma 9.2 for `E ∈ D^b_coh` `f`-perfect and `g` quasi-affine is `RelativeDualBaseChangeStatement`,
proved in
`Lemma92.lean` (`isIso_relativeDualBaseChange_of_pullbackCompactGenerator`) from Lemma A.7 and Lemma
5.7, by GL26's argument through the
duality of Stacks 0GG5 and the compatibilities of `θ_□`, `β_□` with the cup products and the traces
(Stacks 0H9A, 0E5L).  That proof does not use Lemma 9.1.

## Inputs

Those of `UpperTimes.lean`.

## Non-vacuity

`Spaces/BaseChangeAdjoints/NonVacuity.lean` (`isIso_relativeDualBaseChange_nonVacuity`): the
hypotheses of
`RelativeDualBaseChangeStatement` hold on the identity square of the base space; coherators exist
for
quasi-compact quasi-separated spaces (Stacks 0CR4, `coheratorAdj`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Kernels
  RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable (h08F4 : Tag08F4Input B S hS)

/-- `Lg^*𝒪_X ≅ 𝒪_{X'}` in `D_qc(X')` (AxiomMath's `derivedPullbackUnitIsoGeneral`). -/
def pullStructureQcIso {X' X : AlgebraicSpaces B S hS} (g : X' ⟶ X) :
    (pullQc h08F4 g).obj (structureQcObj X) ≅ structureQcObj X' :=
  ObjectProperty.isoMk _ (pullUnitIso g)

variable (h08FA : Tag08FAInput B S hS) (h0E55 : Duality.Tag0E55Input B S hS)

variable {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (sq : IsPullback g'.hom f'.hom f.hom g.hom)
  (hθ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
  {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
  {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')

/-- `L(g')^* f^×𝒪_S ⟶ (f')^×𝒪_{S'}`: the base change morphism `β_{f,g}(𝒪_S)` of Lemma 9.1
(`upperTimesBeta`) followed by `(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`. -/
def betaStructure :
    (pullQc h08F4 g'.hom).obj ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj)) ⟶
      (upperTimes h08FA h0E55 f').obj (structureQcObj X'.obj) :=
  (upperTimesBeta h08F4 h08FA h0E55 sq hθ).app (structureQcObj X.obj) ≫
    (upperTimes h08FA h0E55 f').map (pullStructureQcIso h08F4 g.hom).hom

/-- **The morphism `θ_E` of Lemma 9.2** (`lem:base_change_relative_dualizing_complex`,
`eq:base_change_relative_dual`): `L(g')^* 𝐑𝓗om(E, f^×𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, (f')^×𝒪_{S'})`, the
pullback–Hom morphism of GL26 Lemma 2.16 (`qcHomPullbackMap`, Stacks 08JF) followed by
`𝐑𝓗om(L(g')^*E, -)` of `betaStructure`.  (`f^× ≅ f^!` for proper `f`, Lemma 2.22.) -/
def relativeDualBaseChange (E : (Dqc Y.obj).FullSubcategory) :
    (pullQc h08F4 g'.hom).obj
        ((qcHom adjY E).obj ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj))) ⟶
      (qcHom adjY' ((pullQc h08F4 g'.hom).obj E)).obj
        ((upperTimes h08FA h0E55 f').obj (structureQcObj X'.obj)) :=
  qcHomPullbackMap h08F4 g'.hom adjY adjY' E
      ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj)) ≫
    (qcHom adjY' ((pullQc h08F4 g'.hom).obj E)).map (betaStructure h08F4 h08FA h0E55 sq hθ)

/-- **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`), the statement: for a fibered
square `g' : Y' ⟶ Y`, `f' : Y' ⟶ X'` of `f : Y ⟶ X` and `g : X' ⟶ X` of Noetherian algebraic
spaces with `f` proper and flat and `g` quasi-affine, and `E ∈ D^b_coh(Y)` `f`-perfect, the
canonical morphism `θ_E : L(g')^* 𝐑𝓗om(E, f^!𝒪_X) ⟶ 𝐑𝓗om(L(g')^*E, (f')^!𝒪_{X'})`
(`relativeDualBaseChange`) is an isomorphism.  The spaces are named as in this file (GL26:
`X ⟶ S`, `S' ⟶ S`); `f^! = f^×` (Lemma 2.22); the morphism is defined for every invertible `θ_□`
(flat base change, which holds here since `f` is flat) and every pair of coherators, and the
statement quantifies over them.  Proved from Lemmas A.7 and 5.7, without Lemma 9.1
(`isIso_relativeDualBaseChange_of_pullbackCompactGenerator`, `Lemma92.lean`).  A premise of GL26
Proposition 10.11
(`DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat_fullyFaithful`). -/
def RelativeDualBaseChangeStatement (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
    (h0E55 : Duality.Tag0E55Input B S hS) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g'.hom f'.hom f.hom g.hom),
    Statements.IsNoetherianSpace hZ X.obj → Statements.IsNoetherianSpace hZ Y.obj →
    Statements.IsNoetherianSpace hZ X'.obj → Statements.IsNoetherianSpace hZ Y'.obj →
    Statements.IsProperHom f.hom → Statements.IsFlatHom f.hom →
    Statements.IsQuasiAffineHom g.hom →
    ∀ (hθ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
      {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
      {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')
      (E : (Dqc Y.obj).FullSubcategory), DbCoh Y.obj E.obj → IsRelativelyPerfect f.hom E.obj →
      IsIso (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' E)

end RelativeFM.Spaces.BaseChangeAdjoints
