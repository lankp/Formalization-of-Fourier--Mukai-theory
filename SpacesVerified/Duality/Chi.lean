/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Duality.Basic
import SpacesVerified.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsCompactGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.DualityPullbackComparisonPerfectDual

/-!
# GL26 Lemma 2.24 (`lem:neeman189`), the map `χ(f,E,G)` for `f^×`, over algebraic spaces

Guisado Villalgordo–Lank (GL26), **Lemma 2.24** (`lem:neeman189`; Neeman 2023, Theorem 1.8.9),
first half: for `f : Y ⟶ X` and `E, G ∈ D_qc(X)` there is a morphism
`χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)`, bifunctorial in `(E, G)`, which is an isomorphism
if `E` is perfect.  (The second half, `σ` for `f^!`, is `SpacesVerified/Duality/Sigma.lean`.)

## Main results

* `tag0E55` proves the tagged input `Spaces.Duality.Tag0E55Input` (Stacks 0E55) by AxiomMath's
  `AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`, so `f^×`
  (`Spaces.Duality.upperTimes`, the right adjoint of `Rf_*` on `D_qc`) and `f^!`
  (`Spaces.Duality.upperShriek`) are defined unconditionally (`upperTimes`, `upperShriek` here).
* `chi f hf E G` is AxiomMath's two-variable map of Stacks 0E5P
  (`PullbackComparisonData.compareWithPullbackTensor`), for the data of `f` on `D_qc`
  (`quasicoherentPullbackComparisonData`) and the adjunction `Rf_* ⊣ f^×` of the tree
  (`Spaces.Duality.upperTimesAdj`): the map adjoint to the inverse of the projection formula
  `Rf_*(Lf^*E ⊗^L f^×G) ≅ E ⊗^L Rf_*f^×G` (Stacks 08IN) followed by `E ⊗^L` the trace
  `Rf_*f^×G ⟶ G`.  This is Neeman's `χ` (Neeman 2023, (1.8.9); Lipman's map (4.7.3)).
* `chi_naturality`: bifunctoriality (AxiomMath's `compareWithPullbackTensor_naturality`).
* `isIso_chi_of_perf`: **`χ(f,E,G)` is an isomorphism for `E` perfect** (Stacks 0E5Q, AxiomMath's
  `isIso_quasicoherentDerivedCompareWithPullbackTensor_of_isPerfect`).  The tree's `f^×` is, by
  definition, AxiomMath's right adjoint `quasicoherentDerivedRightAdjoint` (both are
  `Functor.rightAdjoint` of the same functor; the `IsLeftAdjoint` instances are proofs, equal by
  proof irrelevance), so AxiomMath's theorem applies verbatim.

`isIso_chi_of_perf` is GL26's statement (`f : Y ⟶ X` with `Y` quasi-compact quasi-separated and `X`
quasi-separated, `IsQcqsHom`, the hypotheses of Stacks 0E55); `isIso_chi_of_perf_of_isNoethSepFpHom`
is its case
for 1-morphisms of `(Sp/S)_{Noeth,sep,fp}` (`IsNoethSepFpHom.isQcqsHom`).

## Rendering

`⊗^L` on `D_qc` is AxiomMath's `quasicoherentDerivedTensor` (the restriction of the tree's
`Spaces.tensor`; its value at `E` is the tree's `Spaces.tensorQc E` by definition,
`tensorQcBi_obj`).

## Assumptions

None: every input is proved (`SpacesVerified/Discharge.lean`, `tag0E55` here).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0E55**, proved: for `f : X ⟶ Y` with `X` quasi-compact and quasi-separated and `Y`
quasi-separated, `Rf_* : D_qc(X) ⥤ D_qc(Y)` is a left adjoint.  AxiomMath:
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`. -/
theorem tag0E55 : Tag0E55Input B S hS := fun hZ {_ _} f hXqc hXqs hYqs _ =>
  isLeftAdjoint_quasicoherentDerivedPushforward hZ f hXqc hXqs hYqs

variable {B S hS} {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **`f^× : D_qc(Y) ⥤ D_qc(X)`**, unconditionally: the right adjoint of `Rf_*` on `D_qc`
(`Spaces.Duality.upperTimes` with the inputs proved). -/
abbrev upperTimes {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom hZ f) :
    (Spaces.Dqc Y).FullSubcategory ⥤ (Spaces.Dqc X).FullSubcategory :=
  Spaces.Duality.upperTimes (tag08FA B S hS) (tag0E55 B S hS) f hf

/-- The adjunction `Rf_* ⊣ f^×` on `D_qc`, unconditionally. -/
abbrev upperTimesAdj {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom hZ f) :
    pushQc f hf.qc hf.qs ⊣ upperTimes f hf :=
  Spaces.Duality.upperTimesAdj (tag08FA B S hS) (tag0E55 B S hS) f hf

variable (B S hS) in
/-- `⊗^L : D_qc(X) × D_qc(X) ⥤ D_qc(X)` as a curried bifunctor: AxiomMath's
`quasicoherentDerivedTensor`, the restriction of `- ⊗^L -` (Stacks 08F5). -/
abbrev tensorQcBi (X : AlgebraicSpaces B S hS) :
    (Spaces.Dqc X).FullSubcategory ⥤ (Spaces.Dqc X).FullSubcategory ⥤
      (Spaces.Dqc X).FullSubcategory :=
  quasicoherentDerivedTensor B S hS X

/-- The bifunctor `tensorQcBi` at `E` is the tree's `E ⊗^L - : D_qc(X) ⥤ D_qc(X)`. -/
theorem tensorQcBi_obj {X : AlgebraicSpaces B S hS} (E : (Spaces.Dqc X).FullSubcategory) :
    (tensorQcBi B S hS X).obj E = tensorQc E :=
  rfl

/-- The data of Stacks 0E5P for `f` on `D_qc`: the tensor products of `D_qc(X)` and `D_qc(Y)`,
`Lf^* ⊣ Rf_*` on `D_qc`, and Stacks 07A4 (AxiomMath's `quasicoherentPullbackComparisonData`). -/
abbrev chiData {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom hZ f) :
    PullbackComparisonData B S hS f :=
  quasicoherentPullbackComparisonData f hf.qc hf.qs

/-- **The map `χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)`** (GL26 `lem:neeman189`, Neeman 2023
(1.8.9); Stacks 0E5P, two-variable form), for `f : X ⟶ Y` satisfying the hypotheses of Stacks
0E55 and `E, G ∈ D_qc(Y)`: the map adjoint (for `Rf_* ⊣ f^×`) to the inverse of the projection
formula `Rf_*(Lf^*E ⊗^L f^×G) ≅ E ⊗^L Rf_*f^×G` followed by `E ⊗^L` the trace map. -/
def chi {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom hZ f)
    (E G : (Spaces.Dqc Y).FullSubcategory) :
    ((tensorQcBi B S hS X).obj ((pullQc f).obj E)).obj ((upperTimes f hf).obj G) ⟶
      (upperTimes f hf).obj (((tensorQcBi B S hS Y).obj E).obj G) :=
  (chiData f hf).compareWithPullbackTensor (upperTimesAdj f hf) E G

/-- **`χ` is bifunctorial** (GL26 `lem:neeman189`): natural in `E` and in `G` jointly
(AxiomMath's `PullbackComparisonData.compareWithPullbackTensor_naturality`, Stacks 0E5P). -/
theorem chi_naturality {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom hZ f)
    {E E' G G' : (Spaces.Dqc Y).FullSubcategory} (h : E ⟶ E') (g : G ⟶ G') :
    ((tensorQcBi B S hS X).map ((pullQc f).map h)).app ((upperTimes f hf).obj G) ≫
        ((tensorQcBi B S hS X).obj ((pullQc f).obj E')).map ((upperTimes f hf).map g) ≫
          chi f hf E' G' =
      chi f hf E G ≫
        (upperTimes f hf).map (((tensorQcBi B S hS Y).map h).app G ≫
          ((tensorQcBi B S hS Y).obj E').map g) :=
  (chiData f hf).compareWithPullbackTensor_naturality (upperTimesAdj f hf) h g

/-- **Lemma 2.24** (`lem:neeman189`), the map `χ`, as a natural transformation of bifunctors
`D_qc(Y) × D_qc(Y) ⥤ D_qc(X)`: `(E, G) ↦ (Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G))`. -/
@[paper GL26 "lem:neeman189" "(χ, bifunctorial)"]
def chiNat {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom hZ f) :
    (pullQc f).prod (upperTimes f hf) ⋙ Functor.uncurry.obj (tensorQcBi B S hS X) ⟶
      Functor.uncurry.obj (tensorQcBi B S hS Y) ⋙ upperTimes f hf where
  app K := chi f hf K.1 K.2
  naturality {_ _} g := (Category.assoc _ _ _).trans (chi_naturality f hf g.1 g.2)

/-- `χ(f,E,G)` is AxiomMath's map of Stacks 0E5P for its right adjoint
`quasicoherentDerivedRightAdjoint` (the two right adjoints of `Rf_*` coincide by definition). -/
theorem chi_eq {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom hZ f)
    (E G : (Spaces.Dqc Y).FullSubcategory) :
    chi f hf E G =
      quasicoherentDerivedCompareWithPullbackTensor hZ f hf.srcQc hf.srcQs hf.tgtQs E G :=
  rfl

/-- **Lemma 2.24, `χ`** (`lem:neeman189`): for `f : X ⟶ Y` satisfying the hypotheses of Stacks
0E55 and `E, G ∈ D_qc(Y)` with `E` perfect, `χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)` is an
isomorphism (Stacks 0E5Q). -/
@[paper GL26 "lem:neeman189" "(χ, E perfect)"]
theorem isIso_chi_of_perf {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom hZ f)
    (E G : (Spaces.Dqc Y).FullSubcategory) (hE : Spaces.Perf Y E.obj) : IsIso (chi f hf E G) :=
  isIso_quasicoherentDerivedCompareWithPullbackTensor_of_isPerfect hZ f hf.srcQc hf.srcQs
    hf.tgtQs E hE G

/-- **Lemma 2.24, `χ`, for 1-morphisms of `(Sp/S)_{Noeth,sep,fp}`** (`lem:neeman189`): for
`f : Y ⟶ X` a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` and `E, G ∈ D_qc(X)`, the bifunctorial map
`χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)` is an isomorphism if `E` is perfect. -/
theorem isIso_chi_of_perf_of_isNoethSepFpHom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsNoethSepFpHom hZ f) (E G : (Spaces.Dqc X).FullSubcategory) (hE : Spaces.Perf X E.obj) :
    IsIso (chi f hf.isQcqsHom E G) :=
  isIso_chi_of_perf f hf.isQcqsHom E G hE

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.tag0E55
#print axioms RelativeFM.SpacesVerified.Duality.chi_naturality
#print axioms RelativeFM.SpacesVerified.Duality.isIso_chi_of_perf
#print axioms RelativeFM.SpacesVerified.Duality.isIso_chi_of_perf_of_isNoethSepFpHom
