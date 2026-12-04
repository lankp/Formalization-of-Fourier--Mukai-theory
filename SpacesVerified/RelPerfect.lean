/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.BoxGeneration
import SpacesVerified.Conservative
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.QuasiPerfect
import SpacesVerified.Supported
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.SelfProdAffine
import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Affine
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardAffine

/-!
# Relative perfectness over algebraic spaces, unconditional: GL26 §4

Guisado Villalgordo–Lank (GL26), §4.  The three tagged inputs of `Spaces/RelPerfect/Inputs.lean`
are proved here by the AxiomMath/Stacks declarations they name (commit `f56a316`).  Then, with
every input proved: Remark 4.2 (1), **Lemma 4.3**
(`lem:finite_coh_dim_implies_restriction_to_bounded`), **Lemma 4.4**
(`lem:quasi_affine_reflects_boundedness`) **as stated**, **Proposition 4.5**
(`prop:relative_perfect_smooth_locality_ascent`) **as stated**, **Proposition 4.6**
(`prop:relative_perfect_smooth_locality_descent`), **Corollary 4.7**
(`cor:smooth_locally_f_perfect_implies_f_perfect`), and **Theorem 4.8**
(`thm:relative_perf_iff_smooth_locally`) **as stated**, with its "Moreover" clause and the case
of `X` separated.

## Main results

* `affinePushIsLE`, `tag08GBFour`, `affineSeparated`: the three inputs, proved (table below).
* `dbqc_of_isRelativelyPerfect_unconditional`: Remark 4.2 (1), an `f`-perfect object is bounded.
* `dbqc_push_of_isQuasiCompact_of_isQuasiSeparated_unconditional`: **Lemma 4.3**.
* `quasiAffinePushReflectsBoundedStatement_unconditional :
  QuasiAffinePushReflectsBoundedStatement`: **Lemma 4.4** as stated: for `f` quasi-affine and
  qcqs, the canonical factorization `Y ⟶ \underline{Spec}_X(f_*𝒪_Y) ⟶ X` (Stacks 081X), whose
  first map is a quasi-compact open immersion (Stacks 086S, 03KS) and second map affine, and
  `Spaces.RelPerfect.pushReflectsBounded_comp_of_factorization`;
* `isRelativelyPerfect_pull_of_isQuasiAffineHom_unconditional`: **Proposition 4.5** as stated,
  from `Spaces.RelPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom`;
* `isRelativelyPerfect_of_pull_of_isPullback_unconditional`: **Proposition 4.6**;
* `isRelativelyPerfect_of_flatLocally_unconditional`: **Corollary 4.7**;
* `isRelativelyPerfect_iff_etaleLocally_unconditional`: **Theorem 4.8** as stated, from
  `Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts`;
* `isRelativelyPerfect_of_etaleLocallyRelativelyPerfect`: **Theorem 4.8**
  (`thm:relative_perf_iff_smooth_locally`), "Moreover" clause;
* `isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated_unconditional`: Theorem 4.8 for
  `X` separated;
* `isQuasiAffineHom_of_isEtale_of_isAffine`: the case of GL26's Lemma 2.19
  (`lem:quasi_affine_diagonal`) that the proof of Theorem 4.8 uses.

## Implementation notes

The inputs and the AxiomMath/Stacks declarations that prove them:

| input | Stacks | proved by (`AlgebraicGeometry.Space.`) |
|---|---|---|
| `AffinePushIsLEInput` | 08F7, 073H | `isLE_rightDerived_modulePushforward_of_isAffineHom` |
| `Tag08GBFourInput` | 08GB (4) | `isAffineHom_of_isAffineSpace_source_of_isAbsolutelySeparated` |
| `AffineSeparatedInput` | 03BS (1) | `isAbsolutelySeparated_of_isAffineSpace` |

The hypothesis `hqa` of
`Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts` (every étale
`u : U' ⟶ X` from an affine is quasi-affine) is the case of GL26's Lemma 2.19
(`lem:quasi_affine_diagonal`) that the proof uses; it is proved here by Zariski's main theorem
(Stacks 082J): `u` is separated (étale out of an affine), locally quasi-finite (étale) and
quasi-compact (Stacks 073B) (`isQuasiAffineHom_of_isEtale_of_isAffine`).

Non-vacuity: `isRelativelyPerfect_iff_etaleLocally_unconditional_nonVacuity`.

## References

* GL26 §4; Stacks Project, Tags 03BS, 03KS, 073B, 073H, 081X, 082J, 086S, 08F7, 08GB.

## Tags

relatively perfect object, quasi-affine morphism, étale locality, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] modulePushforward_additive

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `Spaces/RelPerfect/Inputs.lean` -/

/-- **Stacks 08F7, 073H**, proved: `Rg_*` along an affine morphism preserves upper bounds on
`D_qc`. -/
theorem affinePushIsLE : RelPerfect.AffinePushIsLEInput B S hS := by
  intro W Y g RF α _ hg E hqc c hE
  exact AlgebraicGeometry.Space.isLE_rightDerived_modulePushforward_of_isAffineHom B S hS g RF α hg
    E hqc c hE

/-- **Stacks 08GB (4)**, proved: a morphism from an affine space to a separated space is affine. -/
theorem tag08GBFour : RelPerfect.Tag08GBFourInput B S hS := by
  intro hZ F G f hF hG
  exact AlgebraicGeometry.Space.isAffineHom_of_isAffineSpace_source_of_isAbsolutelySeparated B S hS
    hZ f hF hG

/-- **Stacks 03BS (1)** for affine spaces, proved. -/
theorem affineSeparated : RelPerfect.AffineSeparatedInput B S hS := by
  intro hZ F hF
  exact AlgebraicGeometry.Space.isAbsolutelySeparated_of_isAffineSpace B S hS hZ hF

variable {B S hS}

/-! ### Remark 4.2, Lemma 4.3 -/

/-- **Remark 4.2 (1)**, unconditional: an `f`-perfect object is bounded. -/
theorem dbqc_of_isRelativelyPerfect_unconditional {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D
    B S hS Y}
    (hE : Spaces.IsRelativelyPerfect f E) : Dbqc Y E :=
  RelPerfect.dbqc_of_isRelativelyPerfect (structureSheafQcoh B S hS) f hE

/-- **Lemma 4.3** (`lem:finite_coh_dim_implies_restriction_to_bounded`), unconditional: for `f`
quasi-compact and quasi-separated and `X` quasi-compact, `Rf_*` carries `D^b_qc(Y)` into
`D^b_qc(X)`. -/
@[paper GL26 "lem:finite_coh_dim_implies_restriction_to_bounded"]
theorem dbqc_push_of_isQuasiCompact_of_isQuasiSeparated_unconditional {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : Dbqc Y E) :
    Dbqc X ((push f).obj E) :=
  RelPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated (tag08FA B S hS) (tag08FABound B S hS)
      f hfqc hfqs hXqc hE

/-! ### Lemma 4.4 -/

/-- **Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`), as stated in GL26, unconditional:
for a quasi-affine morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces, `Rf_*`
reflects boundedness on `D_qc(Y)` (`Spaces.RelPerfect.QuasiAffinePushReflectsBoundedStatement`).
Proof: the canonical
factorization of Stacks 081X, the first map an open immersion (086S) and quasi-compact (03KS),
the second affine; then `Spaces.RelPerfect.pushReflectsBounded_comp_of_factorization`. -/
@[paper GL26 "lem:quasi_affine_reflects_boundedness"]
theorem quasiAffinePushReflectsBoundedStatement_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) :
    RelPerfect.QuasiAffinePushReflectsBoundedStatement B S hS hZ := by
  intro Y X f hf _ hfqa
  have hfqc : IsQuasiCompact B S hS f.hom := hf.qc
  have hfqs : IsQuasiSeparated B S hS f.hom := hf.qs
  let P := directImageSpec B S hS f hfqc hfqs
  let j : Y ⟶ P.obj.left := (toDirectImageSpec B S hS f hfqc hfqs).left
  have hw : j ≫ P.obj.hom = f := Over.w (toDirectImageSpec B S hS f hfqc hfqs)
  have hp : IsAffineHom B S hS P.obj.hom.hom := P.property
  have hj : IsOpenImmersion B S hS j.hom :=
    (isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec B S hS f hfqc hfqs).1 hfqa
  have hpqs : IsQuasiSeparated B S hS P.obj.hom.hom :=
    isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isAffineHom B S hS P.obj.hom.hom P.obj.left.2 X.2 hp)
  have hcomp : IsQuasiCompact B S hS (j.hom ≫ P.obj.hom.hom) := by
    change IsQuasiCompact B S hS (j ≫ P.obj.hom).hom
    rw [hw]
    exact hfqc
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_comp_of_isQuasiSeparated B S hS j.hom P.obj.hom.hom Y.2 X.2 hcomp hpqs
  have h := RelPerfect.pushReflectsBounded_comp_of_factorization (tag06UQ B S hS) (tag08F4 B S hS)
    (tag08FA B S hS) (qcohTruncLE B S hS) (affinePushIsLE B S hS)
    (affinePushforwardConservative B S hS) (openImmersionCounit B S hS) j P.obj.hom hj hjqc hp
  rw [hw] at h
  exact h

/-! ### Proposition 4.5, 4.6, Corollary 4.7 -/

/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`), as stated in GL26,
unconditional: for `f : Y ⟶ X` a morphism of qcqs spaces, `s : U ⟶ X` flat and quasi-affine from
a qcqs space, and the fibred square `s' : W ⟶ Y`, `f' : W ⟶ U`, if `E` is `f`-perfect then
`L(s')^*E` is `f'`-perfect (`Spaces.RelPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom` with
`quasiAffinePushReflectsBoundedStatement_unconditional` and its inputs proved). -/
@[paper GL26 "prop:relative_perfect_smooth_locality_ascent"]
theorem isRelativelyPerfect_pull_of_isQuasiAffineHom_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X U W : AlgebraicSpaces B S hS} (f : Y ⟶ X) (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U}
    (sq : IsPullback s' f' f s)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ U.1)
    (hsfl : IsFlatHom s) (hsqa : Statements.IsQuasiAffineHom s) {E : D B S hS Y}
    (hE : Spaces.IsRelativelyPerfect f E) : Spaces.IsRelativelyPerfect f' ((pull s').obj E) :=
  RelPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom hZ (tag08F4 B S hS) (tag08F5 B S hS)
      (tag073B B S hS)
    (tag08FA B S hS) (tag08FABound B S hS) (flatBaseChange B S hS) (tag08IN B S hS)
    (tag073BTwo B S hS) (quasiAffinePushReflectsBoundedStatement_unconditional hZ)
        (quasiCompactSource B S hS) f s sq hYqc
    hYqs hXqc hXqs hUqc hUqs hsfl hsqa hE

/-- **Proposition 4.6** (`prop:relative_perfect_smooth_locality_descent`), unconditional: for `s : U
⟶ X` flat and surjective and the fibred square, if `L(s')^*E` is `f'`-perfect then `E` is
`f`-perfect. -/
@[paper GL26 "prop:relative_perfect_smooth_locality_descent"]
theorem isRelativelyPerfect_of_pull_of_isPullback_unconditional {Y X U W : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (s : U ⟶ X)
    {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s) (hsfl : IsFlatHom s)
    (hssurj : IsSurjective B S hS s.hom) {E : D B S hS Y} (hE : Spaces.Dqc Y E)
    (h : Spaces.IsRelativelyPerfect f' ((pull s').obj E)) : Spaces.IsRelativelyPerfect f E :=
  RelPerfect.isRelativelyPerfect_of_pull_of_isPullback (tag08F4 B S hS) (tag08F5 B S hS)
      (flatPullbackExact B S hS)
    (flatPullbackSupport B S hS) (supportEmpty B S hS) f s sq hsfl hssurj hE h

/-- **Corollary 4.7** (`cor:smooth_locally_f_perfect_implies_f_perfect`), unconditional
(`Spaces.RelPerfect.isRelativelyPerfect_of_flatLocally` with its inputs proved). -/
@[paper GL26 "cor:smooth_locally_f_perfect_implies_f_perfect"]
theorem isRelativelyPerfect_of_flatLocally_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    {E : D B S hS Y} (hE : Spaces.Dqc Y E) (h : FlatLocallyRelativelyPerfect f E) :
    Spaces.IsRelativelyPerfect f E :=
  RelPerfect.isRelativelyPerfect_of_flatLocally hZ (tag08F4 B S hS) (tag08F5 B S hS)
      (flatPullbackExact B S hS)
    (flatPullbackSupport B S hS) (supportEmpty B S hS) (tag073B B S hS)
    (quasiCompactSource B S hS) f hXqc hXqs hYqc hE h

/-! ### Theorem 4.8 -/

/-- **GL26 Lemma 2.19** (`lem:quasi_affine_diagonal`) **for étale morphisms out of an affine**:
for `X` quasi-separated, every étale `u : U' ⟶ X` from an affine object is quasi-affine.  By
Zariski's main theorem (Stacks 082J): `u` is separated (étale out of an affine,
`isSeparated_of_isEtale_of_isAffine`), locally quasi-finite (étale) and quasi-compact
(Stacks 073B).  This is the case of Lemma 2.19 that Theorem 4.8 uses; Lemma 2.19 itself (any
morphism from a quasi-affine scheme) is `Spaces.Points.isQuasiAffineHom_of_isQuasiAffine`. -/
theorem isQuasiAffineHom_of_isEtale_of_isAffine (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (U' : BigFppfOver B S hS) (u : AlgebraicGeometry.yonedaSpace B S hS U' ⟶ X)
    (hU' : IsAffine ((BigFppfOver.toScheme B S hS).obj U')) (hu : IsEtale B S hS u.hom) :
    Statements.IsQuasiAffineHom u :=
  isQuasiAffineHom_of_isQuasiFinite_isSeparated (AlgebraicGeometry.yonedaSpace B S hS U').2 X.2
    ⟨isLocallyQuasiFinite_of_isEtale B S hS X.2 hu,
      tag073B B S hS hZ X.2 hXqs (isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hU').1)
        u.hom⟩
    (isSeparated_of_isEtale_of_isAffine B S hS X.2 U' hU' u.hom hu)

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), as stated in GL26, unconditional:
let `X` be a quasi-compact quasi-separated algebraic space and `f : Y ⟶ X` a quasi-compact
quasi-separated morphism.  Then `E ∈ D_qc(Y)` is `f`-perfect iff `Lq^*E` is `g`-perfect for every
commutative square `q ≫ f = g ≫ p` with `p : U ⟶ X`, `q : V ⟶ Y` étale surjective morphisms from
quasi-compact quasi-separated schemes
(`Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts` with
`quasiAffinePushReflectsBoundedStatement_unconditional`, `isQuasiAffineHom_of_isEtale_of_isAffine`
and its inputs proved). -/
@[paper GL26 "thm:relative_perf_iff_smooth_locally" "(main claim)"]
theorem isRelativelyPerfect_iff_etaleLocally_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) {E : D B S hS Y} (hE : Spaces.Dqc Y E) :
    Spaces.IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E :=
  RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts hZ (tag08F4 B S hS) (tag08F5
      B S hS) (flatPullbackExact B S hS)
    (flatPullbackSupport B S hS) (supportEmpty B S hS) (tag073B B S hS) (tag08FA B S hS)
    (tag08FABound B S hS) (flatBaseChange B S hS) (tag08IN B S hS) (tag073BTwo B S hS)
    (affineQuasiSeparatedYoneda B S hS) (quasiAffinePushReflectsBoundedStatement_unconditional hZ)
        (quasiCompactSource B S hS)
    f hXqc hXqs hfqc hfqs (isQuasiAffineHom_of_isEtale_of_isAffine hZ hXqs) hE

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), "Moreover" clause, unconditional:
let `f : Y ⟶ X` be a morphism of algebraic spaces with `X` quasi-compact quasi-separated and `Y`
quasi-compact, and `E ∈ D_qc(Y)`.  If `Lq^*E` is `g`-perfect for every commutative square
`q ≫ f = g ≫ p` with `p`, `q` étale surjective morphisms from quasi-compact quasi-separated
schemes, then `E` is `f`-perfect (`Spaces.RelPerfect.isRelativelyPerfect_of_etaleLocally` with its
inputs proved). -/
@[paper GL26 "thm:relative_perf_iff_smooth_locally" "(moreover)"]
theorem isRelativelyPerfect_of_etaleLocallyRelativelyPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    {E : D B S hS Y} (hE : Spaces.Dqc Y E) (h : EtaleLocallyRelativelyPerfect f E) :
    Spaces.IsRelativelyPerfect f E :=
  RelPerfect.isRelativelyPerfect_of_etaleLocally hZ (tag08F4 B S hS) (tag08F5 B S hS)
    (flatPullbackExact B S hS) (flatPullbackSupport B S hS) (supportEmpty B S hS)
    (tag073B B S hS) (quasiCompactSource B S hS) f hXqc hXqs hYqc hE h

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`) for `X` separated, unconditional
(`Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated` with its inputs
proved). -/
theorem isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated_unconditional (hZ : B.Contains
    (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXsep : IsAbsolutelySeparated B S hS hZ X.1) (hfqc : IsQuasiCompact B S hS f.hom)
    {E : D B S hS Y} (hE : Spaces.Dqc Y E) :
    Spaces.IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E :=
  RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated hZ (tag08F4 B S hS)
      (tag08F5 B S hS)
    (flatPullbackExact B S hS) (flatPullbackSupport B S hS) (supportEmpty B S hS)
    (tag073B B S hS) (tag08FA B S hS) (tag08FABound B S hS) (flatBaseChange B S hS)
    (tag08IN B S hS) (tag073BTwo B S hS) (affineQuasiSeparatedYoneda B S hS) (tag06UQ B S hS)
    (qcohTruncLE B S hS) (affinePushIsLE B S hS) (affinePushforwardConservative B S hS)
    (tag08GBFour B S hS) (quasiCompactSource B S hS) f hXqc hXsep hfqc hE

/-! ### Non-vacuity -/

/-- **Non-vacuity of §4**, unconditional (`Spaces.RelPerfect.nonVacuity_section_4` with its
inputs proved): on an affine object of the site every hypothesis of Lemmas 4.3, 4.4,
Propositions 4.5, 4.6, Corollary 4.7 and Theorem 4.8 is met. -/
theorem isRelativelyPerfect_iff_etaleLocally_unconditional_nonVacuity (hZ : B.Contains (⊤_
    Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (AlgebraicGeometry.yonedaSpace B S hS T₀).1 ∧
      IsQcqsScheme T₀ ∧
      Dbqc (AlgebraicGeometry.yonedaSpace B S hS T₀)
        ((push (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))).obj 0) ∧
      PushReflectsBounded
        (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀) ≫
          𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀)) ∧
      Spaces.IsRelativelyPerfect
        (pullback.snd (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
          (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀) ≫
            𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀)))
        ((pull (pullback.fst (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
          (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀) ≫
            𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀)))).obj 0) ∧
      Spaces.IsRelativelyPerfect (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
        (0 : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀)) ∧
      FlatLocallyRelativelyPerfect (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
        (0 : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀)) ∧
      (Spaces.IsRelativelyPerfect (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
          (0 : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀)) ↔
        EtaleLocallyRelativelyPerfect (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
          (0 : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀))) :=
  RelPerfect.nonVacuity_section_4 (tag06UQ B S hS) (tag08F4 B S hS) (tag08F5 B S hS)
    (tag08FA B S hS) (tag08FABound B S hS) (affinePushIsLE B S hS) (qcohTruncLE B S hS)
    (affinePushforwardConservative B S hS) (openImmersionCounit B S hS) (flatBaseChange B S hS)
    (tag08IN B S hS) (flatPullbackExact B S hS) (flatPullbackSupport B S hS) (supportEmpty B S hS)
    (tag073B B S hS) (tag073BTwo B S hS) (quasiCompactSource B S hS)
    (affineQuasiSeparatedYoneda B S hS) (tag08GBFour B S hS) (affineSeparated B S hS) hZ T₀ hT₀

end RelativeFM.SpacesVerified
