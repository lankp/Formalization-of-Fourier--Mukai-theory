/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.TensorComparison
import Spaces.QuasiPerfect.Neeman53
import Spaces.Mates.BraidedPull
import Spaces.Mates.Dualizable

/-!
# GL26 Proposition 5.12 for perfect `B`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`), **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`): for a morphism
`f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect,
there is an isomorphism, for all `G, B ∈ D_qc(X)`,

`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))`.

GL26's proof has two parts: (I) the canonical morphism is an isomorphism for `B` perfect (for
every `E ∈ D_qc(Y)`); (II) for `E` `f`-quasi-perfect both sides commute with coproducts in `B`,
so the `B` for which it is an isomorphism form a localizing subcategory containing the compact
generators.  **This file is part (I)**; part (II) is not in this file.

## What is proved

For `f : Y ⟶ X` satisfying the hypotheses of Stacks 0E55 (`IsQcqsHom`: `Y` quasi-compact and
quasi-separated, `X` quasi-separated, `f` quasi-compact and quasi-separated), a coherator
`adjY : i ⊣ Q` of `Y` (so that `𝐑𝓗om(E, -) = qcHom adjY E`, GL26 Lemma 2.11), `E ∈ D_qc(Y)` and
`G, B ∈ D_qc(X)`:

* `tensorComparisonQc … E G B : 𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))`, **the canonical
  morphism**, a morphism of `D_qc(Y)`: `TensorComparison.lean`'s `tensorComparison` for the
  symmetric monoidal categories `D_qc(X)`, `D_qc(Y)` (`Mates.monoidalDqc`, `symmetricDqc`), the
  symmetric monoidal functor `Lf^*` (`Mates.pullQcBraided`), the adjunctions `Lf^* ⊣ Rf_*`
  (`QuasiPerfect.pullQcPushQcAdj`), `Rf_* ⊣ f^×` (`Duality.upperTimesAdj`) and
  `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` (`tensorQcRightQcHomAdj`).  It is defined for all `G`, `B`: the
  projection maps are invertible on `D_qc` by Stacks 08IN (`isIso_projectionMapRight`).
* `tensorComparisonQcNatTrans`: it is natural in `B`, a morphism of functors
  `D_qc(X) ⥤ D_qc(Y)`; `tensorComparisonQc_naturality_left`: it is natural in `G`.
* **`isIso_tensorComparisonQc_of_perf`: for `B` perfect, the canonical morphism is an isomorphism**
  (`tensorComparisonQcIsoOfPerf`: the isomorphism).  `B` is dualizable in `D_qc(X)` with dual
  `R𝓗om(B, 𝒪_X)` (`Mates.exactPairingDqc`, Stacks 0FPV), and `isIso_tensorComparison` applies.

## Relation to GL26

* The hypothesis "`E` is `f`-quasi-perfect" is not used in part (I), and is not assumed.
* `X` is quasi-separated, not necessarily quasi-compact (`IsQcqsHom`).
* The canonical morphism is written as a composite of the canonical maps of the two adjunctions
  `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` and `Rf_* ⊣ f^×`; `homEquiv_symm_tensorComparison`
  (`TensorComparison.lean`, which applies as stated since `tensorComparisonQc` is `tensorComparison`
  for these adjunctions) identifies its adjoint for `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))`
  (`pushTensorQcHomAdj`, the composite adjunction) with GL26's composite of the inverse of the
  projection formula and the counit tensored with `B`.  GL26 writes `E` on the left
  (`Rf_*(E ⊗^L -)`); here it is on the right, as in the adjunction of Lemma 5.11.
* The morphism is shown to be natural in `B`; its compatibility with the shifts (needed by part
  (II)) is not proved here.

## Inputs

AxiomMath theorems: `Mates.PullTensorAssocInput`, `Mates.PullTensorBraidingInput` (07A4 with the
constraints of 0FPT), `Mates.TensorHomDiagonalPerfectInput` (0E4Q (1)), `Spaces.Tag08F4Input`,
`Spaces.Tag08F5Input`, `Spaces.Tag08FAInput`, `BaseChange.Tag08INInput`, `Duality.Tag0E55Input`,
`Spaces.Tag0A8AInput`.

## Non-vacuity

`Spaces/QuasiPerfectRest/Prop512NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Mates RelativeFM.Spaces.QuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (hassoc : PullTensorAssocInput B S hS) (hbraid : PullTensorBraidingInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h08IN : Tag08INInput B S hS)

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- The adjunction `Lf^* ⊣ Rf_*` on `D_qc` (`pullQcPushQcAdj`) has the Hom-set bijections of the
adjunction on `D(𝒪)`. -/
theorem pullQcPushQcAdj_homEquiv_hom (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (A : (Dqc X).FullSubcategory)
    (M : (Dqc Y).FullSubcategory) (φ : (pullQc h08F4 f).obj A ⟶ M) :
    ((pullQcPushQcAdj h08F4 h08FA f hfqc hfqs).homEquiv A M φ).hom =
      (pullPushAdj f).homEquiv A.obj M.obj φ.hom := by
  have h := Adjunction.restrictFullyFaithful_homEquiv_apply (pullPushAdj f)
    (Dqc X).fullyFaithfulι (Dqc Y).fullyFaithfulι
    (ObjectProperty.liftCompιIso _ _ fun E => h08F4 f E.obj E.property).symm
    (ObjectProperty.liftCompιIso _ _ fun E => h08FA f hfqc hfqs E.obj E.property).symm φ
  refine (congrArg (fun ψ : A ⟶ (pushQc h08FA f hfqc hfqs).obj M => ψ.hom) h).trans ?_
  refine Eq.trans ?_ (Adjunction.homEquiv_unit (pullPushAdj f) _ _ _).symm
  change (pullPushAdj f).unit.app A.obj ≫ (push f).map (𝟙 _) ≫ (push f).map φ.hom ≫ 𝟙 _ = _
  exact congrArg (fun ψ => (pullPushAdj f).unit.app A.obj ≫ ψ)
    ((congrArg (fun ψ => ψ ≫ (push f).map φ.hom ≫ 𝟙 _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _)))

/-- The counit of `Lf^* ⊣ Rf_*` on `D_qc` (`pullQcPushQcAdj`) is the counit on `D(𝒪)`. -/
theorem pullQcPushQcAdj_counit_app_hom (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (M : (Dqc Y).FullSubcategory) :
    ((pullQcPushQcAdj h08F4 h08FA f hfqc hfqs).counit.app M).hom =
      (pullPushAdj f).counit.app M.obj := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (pullPushAdj f)
    (Dqc X).fullyFaithfulι (Dqc Y).fullyFaithfulι
    (ObjectProperty.liftCompιIso _ _ fun E => h08F4 f E.obj E.property).symm
    (ObjectProperty.liftCompιIso _ _ fun E => h08FA f hfqc hfqs E.obj E.property).symm M
  refine h.trans ?_
  simp [ObjectProperty.liftCompιIso]

/-- On `D_qc`, the projection map with the pulled back factor on the right
(`projectionMapRight`, for the monoidal functor `Lf^*` and the adjunction `Lf^* ⊣ Rf_*`) is the
projection map `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` of Stacks 08IN
(`BaseChange.projectionFormulaMap`, the body of AxiomMath's `smallEtaleProjectionFormulaMap`). -/
theorem projectionMapRight_hom (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (E : (Dqc Y).FullSubcategory)
    (K : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X h08F5
    letI := monoidalDqc Y h08F5
    letI := (symmetricDqc X h08F5).toBraidedCategory
    letI := (symmetricDqc Y h08F5).toBraidedCategory
    letI := pullQcBraided hassoc hbraid h08F4 h08F5 f
    (projectionMapRight (pullQcPushQcAdj h08F4 h08FA f hfqc hfqs) E K).hom =
      projectionFormulaMap f E.obj K.obj := by
  let _ := monoidalDqc X h08F5
  let _ := monoidalDqc Y h08F5
  let _ := (symmetricDqc X h08F5).toBraidedCategory
  let _ := (symmetricDqc Y h08F5).toBraidedCategory
  let _ := pullQcBraided hassoc hbraid h08F4 h08F5 f
  refine (pullQcPushQcAdj_homEquiv_hom h08F4 h08FA f hfqc hfqs _ _ _).trans ?_
  unfold projectionFormulaMap
  congr 1
  refine Eq.trans (b := (smallEtaleDerivedPullbackTensorIso f).hom.app
      ((push f).obj E.obj, K.obj) ≫ ((tensor Y).map
        ((pullQcPushQcAdj h08F4 h08FA f hfqc hfqs).counit.app E).hom).app ((pull f).obj K.obj))
    rfl ?_
  rw [pullQcPushQcAdj_counit_app_hom, Functor.uncurry_obj_map]
  refine congrArg (fun φ => (smallEtaleDerivedPullbackTensorIso f).hom.app
    ((push f).obj E.obj, K.obj) ≫ φ) ?_
  exact ((congrArg (fun ψ => ((tensor Y).map ((pullPushAdj f).counit.app E.obj)).app
    ((pull f).obj K.obj) ≫ ψ) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _)).symm

include h08IN in
/-- **Stacks 08IN on `D_qc`**, in the form of `projectionMapRight`: for `f` quasi-compact and
quasi-separated, the projection maps `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` of the monoidal functor
`Lf^* : D_qc(X) ⥤ D_qc(Y)` are invertible. -/
theorem isIso_projectionMapRight (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (E : (Dqc Y).FullSubcategory)
    (K : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X h08F5
    letI := monoidalDqc Y h08F5
    letI := (symmetricDqc X h08F5).toBraidedCategory
    letI := (symmetricDqc Y h08F5).toBraidedCategory
    letI := pullQcBraided hassoc hbraid h08F4 h08F5 f
    IsIso (projectionMapRight (pullQcPushQcAdj h08F4 h08FA f hfqc hfqs) E K) := by
  have h := h08IN f hfqc hfqs E.obj E.property K.obj K.property
  rw [← projectionMapRight_hom hassoc hbraid h08F4 h08F5 h08FA f hfqc hfqs E K] at h
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ (ObjectProperty.fullyFaithfulι (Dqc X))
    _ _ _ h

variable (hZ : B.Contains (⊤_ Scheme.{u})) (h0E55 : Tag0E55Input B S hS)

variable {hZ} in
/-- **The canonical morphism of Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`):
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` in `D_qc(Y)`, for `f : Y ⟶ X` satisfying the
hypotheses of Stacks 0E55, a coherator `adjY` of `Y`, `E ∈ D_qc(Y)` and `G, B ∈ D_qc(X)`.  It is
`tensorComparison` (`TensorComparison.lean`) for the symmetric monoidal functor `Lf^*` and the
adjunctions `Lf^* ⊣ Rf_* ⊣ f^×` and `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` on `D_qc`: the symmetry of `⊗^L`, the
tensor–Hom diagonal `Lf^*B ⊗^L 𝐑𝓗om(E, f^×G) ⟶ 𝐑𝓗om(E, Lf^*B ⊗^L f^×G)`, and `𝐑𝓗om(E, -)` of the
comparison `Lf^*B ⊗^L f^×G ⟶ f^×(B ⊗^L G)` (the adjoint of the inverse of the projection formula,
Stacks 08IN, followed by the counit of `Rf_* ⊣ f^×`) and of the symmetry. -/
def tensorComparisonQc (hf : IsQcqsHom hZ f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (G₀ K : (Dqc X).FullSubcategory) :
    (tensorQc h08F5 ((qcHom adjY E).obj ((upperTimes h08FA h0E55 f hf).obj G₀))).obj
        ((pullQc h08F4 f).obj K) ⟶
      (qcHom adjY E).obj ((upperTimes h08FA h0E55 f hf).obj ((tensorQc h08F5 G₀).obj K)) :=
  letI := monoidalDqc X h08F5
  letI := monoidalDqc Y h08F5
  letI := (symmetricDqc X h08F5).toBraidedCategory
  letI := (symmetricDqc Y h08F5).toBraidedCategory
  letI := pullQcBraided hassoc hbraid h08F4 h08F5 f
  haveI : ∀ (E : (Dqc Y).FullSubcategory) (K : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs) E K) :=
    isIso_projectionMapRight hassoc hbraid h08F4 h08F5 h08FA h08IN f hf.qc hf.qs
  tensorComparison (pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs) (upperTimesAdj h08FA h0E55 f hf)
    (tensorQcRightQcHomAdj h08F5 adjY E) G₀ K

variable {hZ} in
/-- The canonical morphism of Proposition 5.12 as a morphism of functors of `B`:
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*(-) ⟶ 𝐑𝓗om(E, f^×(G ⊗^L -))`, functors `D_qc(X) ⥤ D_qc(Y)`. -/
def tensorComparisonQcNatTrans (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (G₀ : (Dqc X).FullSubcategory) :
    pullQc h08F4 f ⋙
        tensorQc h08F5 ((qcHom adjY E).obj ((upperTimes h08FA h0E55 f hf).obj G₀)) ⟶
      tensorQc h08F5 G₀ ⋙ upperTimes h08FA h0E55 f hf ⋙ qcHom adjY E :=
  letI := monoidalDqc X h08F5
  letI := monoidalDqc Y h08F5
  letI := (symmetricDqc X h08F5).toBraidedCategory
  letI := (symmetricDqc Y h08F5).toBraidedCategory
  letI := pullQcBraided hassoc hbraid h08F4 h08F5 f
  haveI : ∀ (E : (Dqc Y).FullSubcategory) (K : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs) E K) :=
    isIso_projectionMapRight hassoc hbraid h08F4 h08F5 h08FA h08IN f hf.qc hf.qs
  tensorComparisonNatTrans (pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs)
    (upperTimesAdj h08FA h0E55 f hf) (tensorQcRightQcHomAdj h08F5 adjY E) G₀

variable {hZ} in
/-- The components of `tensorComparisonQcNatTrans` are the morphisms `tensorComparisonQc`. -/
theorem tensorComparisonQcNatTrans_app (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (G₀ K : (Dqc X).FullSubcategory) :
    (tensorComparisonQcNatTrans hassoc hbraid h08F4 h08F5 h08FA h08IN f h0E55 hf adjY E G₀).app K =
      tensorComparisonQc hassoc hbraid h08F4 h08F5 h08FA h08IN f h0E55 hf adjY E G₀ K :=
  rfl

variable {hZ} in
/-- The canonical morphism of Proposition 5.12 is natural in `G`: for `g : G ⟶ G'` in `D_qc(X)`,
`𝐑𝓗om(E, f^×g) ⊗^L Lf^*B` followed by the canonical morphism at `G'` is the canonical morphism
at `G` followed by `𝐑𝓗om(E, f^×(g ⊗^L B))` (`tensorComparison_naturality_left`). -/
theorem tensorComparisonQc_naturality_left (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) {G₀ G₀' : (Dqc X).FullSubcategory} (g : G₀ ⟶ G₀')
    (K : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X h08F5
    letI := monoidalDqc Y h08F5
    (qcHom adjY E).map ((upperTimes h08FA h0E55 f hf).map g) ▷ (pullQc h08F4 f).obj K ≫
        tensorComparisonQc hassoc hbraid h08F4 h08F5 h08FA h08IN f h0E55 hf adjY E G₀' K =
      tensorComparisonQc hassoc hbraid h08F4 h08F5 h08FA h08IN f h0E55 hf adjY E G₀ K ≫
        (qcHom adjY E).map ((upperTimes h08FA h0E55 f hf).map (g ▷ K)) :=
  letI := monoidalDqc X h08F5
  letI := monoidalDqc Y h08F5
  letI := (symmetricDqc X h08F5).toBraidedCategory
  letI := (symmetricDqc Y h08F5).toBraidedCategory
  letI := pullQcBraided hassoc hbraid h08F4 h08F5 f
  haveI : ∀ (E : (Dqc Y).FullSubcategory) (K : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs) E K) :=
    isIso_projectionMapRight hassoc hbraid h08F4 h08F5 h08FA h08IN f hf.qc hf.qs
  tensorComparison_naturality_left (pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs)
    (upperTimesAdj h08FA h0E55 f hf) (tensorQcRightQcHomAdj h08F5 adjY E) g K

variable (hT : TensorHomDiagonalPerfectInput B S hS) (h0A8A : Tag0A8AInput B S hS)

variable {hZ} in
include hT h0A8A in
/-- **Proposition 5.12 for perfect `B`**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`, part (I) of its
proof).  Let `f : Y ⟶ X` be a morphism of algebraic spaces satisfying the hypotheses of
Stacks 0E55 (`IsQcqsHom`; in particular a morphism of quasi-compact quasi-separated algebraic
spaces), `adjY` a coherator of `Y`, `E ∈ D_qc(Y)` and `G, B ∈ D_qc(X)` with `B` perfect.  Then the
canonical morphism `𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` is an isomorphism.  GL26
assumes `E` `f`-quasi-perfect, which this part of the proof does not use. -/
theorem isIso_tensorComparisonQc_of_perf (hf : IsQcqsHom hZ f) {Q : D B S hS Y ⥤ (Dqc
    Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (G₀ K : (Dqc X).FullSubcategory)
    (hK : Perf X K.obj) :
    IsIso (tensorComparisonQc hassoc hbraid h08F4 h08F5 h08FA h08IN f h0E55 hf adjY E G₀ K) := by
  let _ := monoidalDqc X h08F5
  let _ := monoidalDqc Y h08F5
  let _ := (symmetricDqc X h08F5).toBraidedCategory
  let _ := (symmetricDqc Y h08F5).toBraidedCategory
  let _ := pullQcBraided hassoc hbraid h08F4 h08F5 f
  have : ∀ (E : (Dqc Y).FullSubcategory) (K : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs) E K) :=
    isIso_projectionMapRight hassoc hbraid h08F4 h08F5 h08FA h08IN f hf.qc hf.qs
  let _ := exactPairingDqc hT h08F5 h0A8A K hK
  exact isIso_tensorComparison (pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs)
    (upperTimesAdj h08FA h0E55 f hf) (tensorQcRightQcHomAdj h08F5 adjY E) G₀ K
    (dualQc h0A8A K hK)

variable {hZ} in
/-- **Proposition 5.12 for perfect `B`**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), as an isomorphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ≅ 𝐑𝓗om(E, f^×(G ⊗^L B))` of `D_qc(Y)` (`isIso_tensorComparisonQc_of_perf`).
-/
def tensorComparisonQcIsoOfPerf (hf : IsQcqsHom hZ f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (G₀ K : (Dqc X).FullSubcategory)
    (hK : Perf X K.obj) :
    (tensorQc h08F5 ((qcHom adjY E).obj ((upperTimes h08FA h0E55 f hf).obj G₀))).obj
        ((pullQc h08F4 f).obj K) ≅
      (qcHom adjY E).obj ((upperTimes h08FA h0E55 f hf).obj ((tensorQc h08F5 G₀).obj K)) :=
  @asIso _ _ _ _ (tensorComparisonQc hassoc hbraid h08F4 h08F5 h08FA h08IN f h0E55 hf adjY E G₀ K)
    (isIso_tensorComparisonQc_of_perf hassoc hbraid h08F4 h08F5 h08FA h08IN f h0E55 hT h0A8A hf adjY
        E G₀ K hK)

end RelativeFM.Spaces.QuasiPerfectRest
