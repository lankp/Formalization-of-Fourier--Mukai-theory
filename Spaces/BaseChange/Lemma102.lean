/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChange.Cube
import Spaces.Mates.BaseChange
import Spaces.Mates.MateRestrict

/-!
# GL26 Lemma 10.2 for algebraic spaces, on `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10,
**Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`): in Setup 2.20
(`setup:fm_cube_pullback`), for `K ∈ D_qc(Y₁ ×_S Y₂)`, the isomorphisms

* `α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` of Lemma 6.11
  (`lem:fm_cube_flat_base_change_natural_isomorphism`) and
* `β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` of Lemma 10.1
  (`lem:fm_cube_pullback_natural_isomorphism`)

are left and right mates under the square of categories `D_qc(Y₁)`, `D_qc(Y₂)`, `D_qc(Y₁ ×_S T)`,
`D_qc(Y₂ ×_S T)` with horizontal functors `Φ_K`, `Φ_{L(t')^*K}` and the adjunctions
`L t_i^* ⊣ R(t_i)_*`.

`Spaces/BaseChange/Cube.lean` has the 2-cells `α^K`, `β^K` (`FMCube.alpha`, `FMCube.beta` for
`tensorPullPushData B S hS`) as natural transformations of functors on `D(𝒪)`, their invertibility
at the objects of `D_qc` (`isIso_alpha_app_of_flatBaseChangeRightQc`,
`isIso_beta_app_of_projectionFormulaQc`) and
`BaseChange.mateEquiv_alpha_eq_beta_tensorPullPushData`: `β^K` is the right mate of `α^K` on `D(𝒪)`.
Here the statement is made **on `D_qc`, as in the manuscript**:

* `PhiQc`, `PhiTQc`: `Φ_K`, `Φ_{L(t')^*K}` as functors between the full subcategories `D_qc`;
  `pullQcP`, `pushQcP`, `adjQc`: `L t^*`, `R t_*` and `L t^* ⊣ R t_*` on `D_qc`;
* `alphaQc`, `betaQc`: `α^K`, `β^K` as natural transformations of functors between the `D_qc`
  (same components);
* **`mateEquiv_alphaQc_eq_betaQc`**: `β^K` is the right mate of `α^K` with respect to
  `L t₁^* ⊣ R(t₁)_*`, `L t₂^* ⊣ R(t₂)_*` on `D_qc` (no flatness needed);
* `isIso_alphaQc`, `isIso_betaQc`: they are isomorphisms (Lemmas 6.11 and 10.1);
* **`isIso_alphaQc_betaQc_and_mateEquiv_eq`**: both are isomorphisms and they are mates;
  `counitSquare_alphaQc_betaQc`, `unitSquare_alphaQc_betaQc`: the equivalent conditions (2), (3) of
  Lemma 7.4 (`lem:morph_adj`),
  the first being the square the paper's proof verifies;
* **`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat`**: the same from AxiomMath's theorems only
  (tagged inputs), with the
  hypotheses on the cube used for Lemmas 6.11 and 10.1.

## Proof

Not the paper's diagram chase.  The abstract `FMCube.mateEquiv_alpha_eq_beta` gives the mate
equation on
`D(𝒪)` (the mate of a pasting is the pasting of the mates, Mathlib's `mateEquiv_vcomp`;
Lemma 7.13), and mates commute with restriction to full subcategories
(`Mates.mateEquiv_resTwoCell`).  The paper's commutative square is then condition (2) of
Lemma 7.4.

## Hypotheses and differences from GL26

* `PushQcqs C`: the four morphisms `f'₁`, `g'₁`, `t₁`, `t₂` of the cube along which `R(-)_*` is
  taken are quasi-compact and quasi-separated, so that `Φ_K`, `Φ_{L(t')^*K}`, `R(t_i)_*` preserve
  `D_qc` (Stacks 08FA (1)).  In Setup 2.20 all spaces are Noetherian and this holds; that
  implication is not formalized, as for Lemmas 6.11 and 10.1.
* Invertibility: `isIso_alphaQc_betaQc_and_mateEquiv_eq` takes the hypotheses of
  `isIso_alpha_app_of_flatBaseChangeRightQc` and `isIso_beta_app_of_projectionFormulaQc` of
  `Cube.lean` (flat base change on `D_qc` for the two faces, projection formula on `D_qc` for `t'`).
  `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat` derives them from `f'₁`, `f'₂` flat and `t'`
  quasi-compact quasi-separated: `flatBaseChangeRightQc_of_isFlat`,
  `Mates.isIso_theta_app_of_isFlat` (Stacks 08IR), `projectionFormulaQc_of` (Stacks 08IN).
* The functors on `D_qc` are restrictions (`ObjectProperty.lift`) of those of
  `tensorPullPushData B S hS`; `pullQcP f` is `Spaces.pullQc h4 f` and `pushQcP f` is
  `Spaces.pushQc hFA f _ _` up to the spelling `(tensorPullPushData B S hS).pull f` of
  `Spaces.pull f`.
* Mathlib conventions as in `FourierMukai/Scheme/FMCube.lean`.

## Inputs (AxiomMath theorems only)

Stacks 08F4, 08F5, 08FA (1) (`Spaces/AxiomMathInputs.lean`); for
`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat` also
0A1K/08IR, 0D6D, 08IN (`Spaces/BaseChange/Inputs.lean`) and 08IR, "flat ⟹ Tor independent" and
its symmetry (`Spaces/Mates/Inputs.lean`).

## Non-vacuity

The identity cube on a quasi-compact quasi-separated algebraic space, at a zero kernel
(`pushQcqs_constFMCube`, `isIso_alphaQc_betaQc_and_mateEquiv_eq_id`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates RelativeFM.FMCube

namespace RelativeFM.Spaces.BaseChange

open RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D_qc` is preserved -/

section Preserve

variable (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS) (hFA : Tag08FAInput B S hS)

include h4 in
/-- `Lf^*` preserves `D_qc` (Stacks 08F4), for the functor of `tensorPullPushData`. -/
lemma dqc_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ∀ E : (tensorPullPushData B S hS).obj Y, Dqc Y E →
      Dqc X (((tensorPullPushData B S hS).pull f).obj E) :=
  fun E hE => h4 f E hE

include hFA in
/-- `Rf_*` preserves `D_qc` for `f` quasi-compact and quasi-separated (Stacks 08FA (1)), for the
functor of `tensorPullPushData`. -/
lemma dqc_push {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) :
    ∀ E : (tensorPullPushData B S hS).obj X, Dqc X E →
      Dqc Y (((tensorPullPushData B S hS).push f).obj E) :=
  fun E hE => hFA f hqc hqs E hE

include h4 h5 hFA in
/-- The integral transform `Φ_K = R(p₂)_*(L(p₁)^*(-) ⊗^L K)` preserves `D_qc` for `K ∈ D_qc` and
`p₂` quasi-compact and quasi-separated (Stacks 08F4, 08F5, 08FA (1)). -/
lemma dqc_transform {X Y₁ Y₂ : AlgebraicSpaces B S hS} (p₁ : X ⟶ Y₁) (p₂ : X ⟶ Y₂)
    (hqc : IsQuasiCompact B S hS p₂.hom) (hqs : IsQuasiSeparated B S hS p₂.hom)
    {K : D B S hS X} (hK : Dqc X K) :
    ∀ E : (tensorPullPushData B S hS).obj Y₁, Dqc Y₁ E →
      Dqc Y₂ (((tensorPullPushData B S hS).transform p₁ p₂ K).obj E) :=
  fun E hE => hFA p₂ hqc hqs _ (h5 X _ _ (h4 p₁ E hE) hK)

end Preserve

/-! ### The functors and 2-cells on `D_qc` -/

variable (C : FMCube (AlgebraicSpaces B S hS))

/-- The morphisms `f'₁`, `g'₁`, `t₁`, `t₂` of the cube, along which `R(-)_*` is taken in
Lemma 10.2, are quasi-compact and quasi-separated. -/
structure PushQcqs : Prop where
  qc_f'₁ : IsQuasiCompact B S hS C.f'₁.hom
  qs_f'₁ : IsQuasiSeparated B S hS C.f'₁.hom
  qc_g'₁ : IsQuasiCompact B S hS C.g'₁.hom
  qs_g'₁ : IsQuasiSeparated B S hS C.g'₁.hom
  qc_t₁ : IsQuasiCompact B S hS C.t₁.hom
  qs_t₁ : IsQuasiSeparated B S hS C.t₁.hom
  qc_t₂ : IsQuasiCompact B S hS C.t₂.hom
  qs_t₂ : IsQuasiSeparated B S hS C.t₂.hom

variable (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS) (hFA : Tag08FAInput B S hS)
variable {C} (hC : PushQcqs C) {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K)

/-- `Lf^* : D_qc(Y) ⥤ D_qc(X)` (the restriction of `(tensorPullPushData B S hS).pull f`). -/
abbrev pullQcP {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (Dqc Y).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  resFunctor ((tensorPullPushData B S hS).pull f) (dqc_pull h4 f)

/-- `Rf_* : D_qc(X) ⥤ D_qc(Y)` for `f` quasi-compact and quasi-separated (the restriction of
`(tensorPullPushData B S hS).push f`). -/
abbrev pushQcP {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) : (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  resFunctor ((tensorPullPushData B S hS).push f) (dqc_push hFA f hqc hqs)

/-- `Lf^* ⊣ Rf_*` on `D_qc`, with the unit and counit of the adjunction on `D(𝒪)`. -/
abbrev adjQc {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) : pullQcP h4 f ⊣ pushQcP hFA f hqc hqs :=
  resAdj ((tensorPullPushData B S hS).adj f) (dqc_pull h4 f) (dqc_push hFA f hqc hqs)

/-- **`Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)`** (GL26 Setup 2.20), for `K ∈ D_qc(Y₁ ×_S Y₂)`: the restriction
of `FMCube.Φ`. -/
abbrev PhiQc : (Dqc C.Y₁).FullSubcategory ⥤ (Dqc C.Y₂).FullSubcategory :=
  resFunctor (C.Φ (tensorPullPushData B S hS) K)
    (dqc_transform h4 h5 hFA C.f'₂ C.f'₁ hC.qc_f'₁ hC.qs_f'₁ hK)

/-- **`Φ_{L(t')^*K} : D_qc(Y₁ ×_S T) ⥤ D_qc(Y₂ ×_S T)`** (GL26 Setup 2.20): the restriction of
`FMCube.ΦT`. -/
abbrev PhiTQc : (Dqc C.Y₁T).FullSubcategory ⥤ (Dqc C.Y₂T).FullSubcategory :=
  resFunctor (C.ΦT (tensorPullPushData B S hS) K)
    (dqc_transform h4 h5 hFA C.g'₂ C.g'₁ hC.qc_g'₁ hC.qs_g'₁ (h4 C.t' K hK))

/-- **`α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*`** of Lemma 6.11, as a natural transformation
of functors `D_qc(Y₁) ⥤ D_qc(Y₂ ×_S T)`: the restriction of `FMCube.alpha`. -/
abbrev alphaQc :
    PhiQc h4 h5 hFA hC hK ⋙ pullQcP h4 C.t₂ ⟶ pullQcP h4 C.t₁ ⋙ PhiTQc h4 h5 hFA hC hK :=
  resTwoCell (C.alpha (tensorPullPushData B S hS) K) _ _ _ _

/-- **`β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}`** of Lemma 10.1, as a natural
transformation of functors `D_qc(Y₁ ×_S T) ⥤ D_qc(Y₂)`: the restriction of `FMCube.beta`. -/
abbrev betaQc :
    pushQcP hFA C.t₁ hC.qc_t₁ hC.qs_t₁ ⋙ PhiQc h4 h5 hFA hC hK ⟶
      PhiTQc h4 h5 hFA hC hK ⋙ pushQcP hFA C.t₂ hC.qc_t₂ hC.qs_t₂ :=
  resTwoCell (C.beta (tensorPullPushData B S hS) K) _ _ _ _

/-! ### Lemma 10.2 -/

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`), the mate equation on
`D_qc`: for a cube of algebraic spaces (Setup 2.20) and `K ∈ D_qc(Y₁ ×_S Y₂)`, the natural
transformation `β^K` of functors on `D_qc` is the right mate of `α^K` with respect to the
adjunctions `L t₁^* ⊣ R(t₁)_*` and `L t₂^* ⊣ R(t₂)_*` on `D_qc`.  No flatness is needed for the
equation.  Inputs: Stacks 08F4, 08F5, 08FA (1) (to restrict the functors to `D_qc`). -/
theorem mateEquiv_alphaQc_eq_betaQc :
    mateEquiv (adjQc h4 hFA C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc h4 hFA C.t₂ hC.qc_t₂ hC.qs_t₂)
        (alphaQc h4 h5 hFA hC hK) =
      betaQc h4 h5 hFA hC hK :=
  (mateEquiv_resTwoCell ((tensorPullPushData B S hS).adj C.t₁)
    ((tensorPullPushData B S hS).adj C.t₂) (C.alpha (tensorPullPushData B S hS) K) _ _ _ _ _
      _).trans
    (congrArg (fun b => resTwoCell b _ _ _ _) (C.mateEquiv_alpha_eq_beta (tensorPullPushData B S hS)
        K))

/-- **Lemma 6.11 on `D_qc`**: `α^K` is an isomorphism of functors `D_qc(Y₁) ⥤ D_qc(Y₂ ×_S T)`, under
the hypothesis of `isIso_alpha_app_of_flatBaseChangeRightQc` (flat base change on `D_qc` for the
face `Y₁₂T = Y₁₂ ×_{Y₂} Y₂T`). -/
theorem isIso_alphaQc (h : ∀ E : D B S hS C.Y₁₂, Dqc C.Y₁₂ E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₂).app E)) :
    IsIso (alphaQc h4 h5 hFA hC hK) :=
  (isIso_resTwoCell_iff _ _ _ _ _).2 (isIso_alpha_app_of_flatBaseChangeRightQc C h h4 h5 hK)

/-- **Lemma 10.1 on `D_qc`**: `β^K` is an isomorphism of functors `D_qc(Y₁ ×_S T) ⥤ D_qc(Y₂)`,
under the hypotheses of `isIso_beta_app_of_projectionFormulaQc` (flat base change on `D_qc` for the
face
`Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`, projection formula on `D_qc` for `t'`). -/
theorem isIso_betaQc (h : ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E))
    (hp : ∀ K : D B S hS C.Y₁₂, Dqc C.Y₁₂ K → ∀ E : D B S hS C.Y₁₂T, Dqc C.Y₁₂T E →
      IsIso (((tensorPullPushData B S hS).projMap C.t' K).app E)) :
    IsIso (betaQc h4 h5 hFA hC hK) :=
  (isIso_resTwoCell_iff _ _ _ _ _).2 (isIso_beta_app_of_projectionFormulaQc C h hp h4 hK)

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) for algebraic spaces: in a
cube of algebraic spaces (Setup 2.20) in which `f'₁`, `g'₁`, `t₁`, `t₂` are quasi-compact and
quasi-separated, for `K ∈ D_qc(Y₁ ×_S Y₂)`, the natural transformations
`α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` (Lemma 6.11) and
`β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` (Lemma 10.1) of functors between the categories
`D_qc` are isomorphisms, and `β^K` is the right mate of `α^K` (so `α^K` is the left mate of
`β^K`) with respect to `L t₁^* ⊣ R(t₁)_*` and `L t₂^* ⊣ R(t₂)_*`.

Hypotheses `h₂`, `h₁`, `hp`: those of `isIso_alpha_app_of_flatBaseChangeRightQc` and
`isIso_beta_app_of_projectionFormulaQc` (flat base change on `D_qc` for the two faces of the cube,
projection formula on `D_qc` for `t'`); `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat` derives
them from AxiomMath's theorems. -/
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq (h₂ : ∀ E : D B S hS C.Y₁₂, Dqc C.Y₁₂ E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₂).app E))
    (h₁ : ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E))
    (hp : ∀ K : D B S hS C.Y₁₂, Dqc C.Y₁₂ K → ∀ E : D B S hS C.Y₁₂T, Dqc C.Y₁₂T E →
      IsIso (((tensorPullPushData B S hS).projMap C.t' K).app E)) :
    IsIso (alphaQc h4 h5 hFA hC hK) ∧ IsIso (betaQc h4 h5 hFA hC hK) ∧
      mateEquiv (adjQc h4 hFA C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc h4 hFA C.t₂ hC.qc_t₂ hC.qs_t₂)
        (alphaQc h4 h5 hFA hC hK) = betaQc h4 h5 hFA hC hK :=
  ⟨isIso_alphaQc h4 h5 hFA hC hK h₂, isIso_betaQc h4 h5 hFA hC hK h₁ hp,
    mateEquiv_alphaQc_eq_betaQc h4 h5 hFA hC hK⟩

/-- **Lemma 10.2**, in the form its proof in GL26 verifies (condition (2) of Lemma 7.4,
`lem:morph_adj`): the square
`Φ_{L(t')^*K}(ξ¹) ∘ α^K R(t₁)_* = ξ²Φ_{L(t')^*K} ∘ L t₂^*(β^K)` of natural transformations
`L t₂^* Φ_K R(t₁)_* ⟶ Φ_{L(t')^*K}` on `D_qc` commutes, `ξ^i` the counit of
`L t_i^* ⊣ R(t_i)_*`. -/
theorem counitSquare_alphaQc_betaQc :
    CounitSquare (adjQc h4 hFA C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc h4 hFA C.t₂ hC.qc_t₂ hC.qs_t₂)
      (alphaQc h4 h5 hFA hC hK) (betaQc h4 h5 hFA hC hK) :=
  ((mate_eq_tfae _ _ _ _).out 1 2).1 (mateEquiv_alphaQc_eq_betaQc h4 h5 hFA hC hK)

/-- **Lemma 10.2**, condition (3) of Lemma 7.4 (`lem:morph_adj`): the unit square of `α^K` and
`β^K` on `D_qc` commutes. -/
theorem unitSquare_alphaQc_betaQc :
    UnitSquare (adjQc h4 hFA C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc h4 hFA C.t₂ hC.qc_t₂ hC.qs_t₂)
      (alphaQc h4 h5 hFA hC hK) (betaQc h4 h5 hFA hC hK) :=
  ((mate_eq_tfae _ _ _ _).out 1 3).1 (mateEquiv_alphaQc_eq_betaQc h4 h5 hFA hC hK)

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) for algebraic spaces, from
AxiomMath's theorems only: in a cube of algebraic spaces (Setup 2.20) with `f'₁`, `f'₂` flat and
`f'₁`, `g'₁`, `t₁`, `t₂`, `t'` quasi-compact and quasi-separated (the hypotheses on the cube used
for Lemmas 6.11 and 10.1, and those needed to restrict the functors to `D_qc`), for
`K ∈ D_qc(Y₁ ×_S Y₂)`, `α^K` and `β^K` are isomorphisms of functors between the categories `D_qc`
and are left and right mates under `L t₁^* ⊣ R(t₁)_*`, `L t₂^* ⊣ R(t₂)_*`.

Tagged inputs: Stacks 08F4, 08F5, 08FA (1), 0A1K/08IR (`FlatBaseChangeInput`, `Tag08IRInput`),
0D6D (`CompIsoAgreeInput`), "flat ⟹ Tor independent" and its symmetry, 08IN. -/
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat (hF : FlatBaseChangeInput B S hS) (hA :
    CompIsoAgreeInput B S hS)
    (h08IR : Tag08IRInput B S hS) (hTF : TorIndependentOfFlatInput B S hS)
    (hTS : TorIndependentSymmInput B S hS) (hIN : Tag08INInput B S hS)
    (hfl₁ : IsFlat B S hS C.f'₁.hom) (hfl₂ : IsFlat B S hS C.f'₂.hom)
    (hqc : IsQuasiCompact B S hS C.t'.hom) (hqs : IsQuasiSeparated B S hS C.t'.hom) :
    IsIso (alphaQc h4 h5 hFA hC hK) ∧ IsIso (betaQc h4 h5 hFA hC hK) ∧
      mateEquiv (adjQc h4 hFA C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc h4 hFA C.t₂ hC.qc_t₂ hC.qs_t₂)
        (alphaQc h4 h5 hFA hC hK) = betaQc h4 h5 hFA hC hK :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq h4 h5 hFA hC hK
    (flatBaseChangeRightQc_of_isFlat C hF hA hfl₁ hC.qc_f'₁ hC.qs_f'₁)
    (fun E hE => (congrArg IsIso (theta_app_eq_baseChangeMap hA C.sq₁ C.isPullback₁.flip.w
      E)).mpr (h08IR C.isPullback₁.flip hC.qc_t₁ hC.qs_t₁ (hTS (hTF C.f'₂ C.t₁ hfl₂)) E hE))
    (projectionFormulaQc_of C hIN hqc hqs)

/-! ### Non-vacuity -/

section NonVacuity

variable {hZ : B.Contains (⊤_ Scheme.{u})} (X : Sp B S hS hZ)

/-- In the identity cube on a quasi-compact quasi-separated algebraic space, the morphisms along
which `R(-)_*` is taken (identities) are quasi-compact and quasi-separated. -/
theorem pushQcqs_constFMCube : PushQcqs (constFMCube (AlgebraicSpaces B S hS) X.obj) :=
  ⟨(isQcqsHom (𝟙 X)).qc, (isQcqsHom (𝟙 X)).qs, (isQcqsHom (𝟙 X)).qc, (isQcqsHom (𝟙 X)).qs,
    (isQcqsHom (𝟙 X)).qc, (isQcqsHom (𝟙 X)).qs, (isQcqsHom (𝟙 X)).qc, (isQcqsHom (𝟙 X)).qs⟩

/-- **Lemma 10.2 applies**: the identity cube on a quasi-compact quasi-separated algebraic space,
at a zero kernel; all hypotheses of `isIso_alphaQc_betaQc_and_mateEquiv_eq` hold
(`constFMCube_flatBaseChangeRightQc`,
`constFMCube_flatBaseChangeLeftQc`, `constFMCube_projectionFormulaQc`). -/
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_id :
    IsIso (alphaQc h4 h5 hFA (pushQcqs_constFMCube X) (Dqc_of_isZero (isZero_zeroObj X.obj))) ∧
      IsIso (betaQc h4 h5 hFA (pushQcqs_constFMCube X)
        (Dqc_of_isZero (isZero_zeroObj X.obj))) ∧
      mateEquiv (adjQc h4 hFA _ (pushQcqs_constFMCube X).qc_t₁ (pushQcqs_constFMCube X).qs_t₁)
          (adjQc h4 hFA _ (pushQcqs_constFMCube X).qc_t₂ (pushQcqs_constFMCube X).qs_t₂)
          (alphaQc h4 h5 hFA (pushQcqs_constFMCube X) (Dqc_of_isZero (isZero_zeroObj X.obj))) =
        betaQc h4 h5 hFA (pushQcqs_constFMCube X) (Dqc_of_isZero (isZero_zeroObj X.obj)) :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq h4 h5 hFA (pushQcqs_constFMCube X) (Dqc_of_isZero
      (isZero_zeroObj X.obj))
    (constFMCube_flatBaseChangeRightQc X.obj) (constFMCube_flatBaseChangeLeftQc X.obj)
    (constFMCube_projectionFormulaQc X.obj)

end NonVacuity

end RelativeFM.Spaces.BaseChange
