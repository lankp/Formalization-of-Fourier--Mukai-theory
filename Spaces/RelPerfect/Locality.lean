/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.RelPerfect.QuasiAffine
import Spaces.Kernels.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants

/-!
# GL26 Propositions 4.5, 4.6, Corollary 4.7 and Theorem 4.8 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §4
(`sec:relative_perfect`): relative perfectness (Definition 4.1, `Spaces.IsRelativelyPerfect`) is
local for the flat and for the étale topology.

* **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`): for a cartesian square
  `s' : W ⟶ Y`, `f' : W ⟶ U` over `f : Y ⟶ X`, `s : U ⟶ X` with `s` flat and quasi-affine, if `E` is
  `f`-perfect then `L(s')^*E` is `f'`-perfect.  **Proved with "`R(s')_*` reflects boundedness on
  `D_qc(W)`" in place of "`s` quasi-affine"** (`isRelativelyPerfect_pull_of_pushReflectsBounded`),
  and for `s` given with a factorization into a quasi-compact open immersion and an affine morphism
  (`isRelativelyPerfect_pull_of_factorization`); the statement as printed is
  `SpacesVerified.isRelativelyPerfect_pull_of_isQuasiAffineHom_unconditional` (see "Proposition 4.5
  and Theorem 4.8 as stated").
* **Proposition 4.6** (`prop:relative_perfect_smooth_locality_descent`): in a cartesian square with
  `s` flat and surjective, if `L(s')^*E` is `f'`-perfect (`E ∈ D_qc(Y)`) then `E` is `f`-perfect.
  Proved as stated (`isRelativelyPerfect_of_pull_of_isPullback`), from the more general
  `isRelativelyPerfect_of_pull` for a *commutative* square.
* **Corollary 4.7** (`cor:smooth_locally_f_perfect_implies_f_perfect`): if `Lq^*E` is `g`-perfect
  for every commutative square `q ≫ f = g ≫ p` with `p`, `q` flat surjective morphisms from
  quasi-compact quasi-separated schemes, then `E` is `f`-perfect.  Proved as stated
  (`isRelativelyPerfect_of_flatLocally`).
* **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`): `E` is `f`-perfect if and only if
  `Lq^*E` is `g`-perfect for every such square with `p`, `q` étale surjective.  The implication "⇐",
  with its "Moreover" clause, is proved as stated (`isRelativelyPerfect_of_etaleLocally`); "⇒" is
  proved from Lemma 4.4 for the base changes to `Y` of the étale morphisms `U' ⟶ X` from affine
  schemes (`etaleLocally_of_isRelativelyPerfect`), and the equivalence under that hypothesis is
  `isRelativelyPerfect_iff_etaleLocally_of_pushReflectsBounded`; the statement as printed is
  `SpacesVerified.isRelativelyPerfect_iff_etaleLocally_unconditional` (see "Proposition 4.5 and
  Theorem 4.8 as stated").  **For
  `X` separated the theorem is proved unconditionally**
  (`isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated`; more generally when the étale
  charts of `X` from affine schemes are affine morphisms,
  `isRelativelyPerfect_iff_etaleLocally_of_affine_charts`).

## Proposition 4.5 and Theorem 4.8 as stated

Both use GL26 Lemma 4.4 (`lem:quasi_affine_reflects_boundedness`) for a quasi-affine morphism that
is not given with a factorization (`Spaces/RelPerfect/QuasiAffine.lean`, "Lemma 4.4 as stated":
Stacks 081X/086S are outside the `Spaces` closure; proved in `SpacesVerified`,
`quasiAffinePushReflectsBoundedStatement_unconditional`), and Theorem 4.8 uses GL26 Lemma 2.19
(`lem:quasi_affine_diagonal`: a
morphism from an affine scheme to a quasi-separated algebraic space is quasi-affine;
`Points.isQuasiAffineHom_of_isQuasiAffine`).  Precisely:

* Proposition 4.5 as stated follows from `QuasiAffinePushReflectsBoundedStatement`:
  `isRelativelyPerfect_pull_of_isQuasiAffineHom` (the base change `s'` is quasi-affine, Stacks 03WO,
  AxiomMath's `IsQuasiAffineHom.of_isPullback`, in the import closure).
* Theorem 4.8 as stated follows from `QuasiAffinePushReflectsBoundedStatement` and Lemma 2.19 for
  `X`: `isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts` (its hypothesis `hqa` is the
  conclusion of Lemma 2.19 for the étale charts of `X`).

## Proofs

*Proposition 4.5*, as in GL26: `Rs_*A ∈ D^b_qc(X)` for `A ∈ D^b_qc(U)` (Lemma 4.3); so
`E ⊗^L Lf^*Rs_*A ∈ D^b_qc(Y)`; flat base change `Lf^*Rs_*A ≅ R(s')_*L(f')^*A`
(`BaseChange.FlatBaseChangeInput`, Stacks 08IR for `s` flat); the projection formula
`R(s')_*L(f')^*A ⊗^L E ≅ R(s')_*(L(f')^*A ⊗^L L(s')^*E)` (Stacks 08IN, `BaseChange.Tag08INInput`);
and `R(s')_*` reflects boundedness.  The symmetry of `⊗^L` is `Spaces.tensorBraiding`.

*`isRelativelyPerfect_of_pull`* (GL26's argument for 4.6 and 4.7): for a commutative square
`q ≫ f = g ≫ p` with `p` flat and `q` flat surjective and `A ∈ D^b_qc(X)`, `Lp^*A ∈ D^b_qc(U)`, so
`Lq^*E ⊗^L Lg^*Lp^*A ≅ Lq^*(E ⊗^L Lf^*A)` is in `D^b_qc(V)`, and `E ⊗^L Lf^*A ∈ D^b_qc(Y)` by
GL26 Lemma 2.15 (`dbqc_of_dbqc_pull`).

*Corollary 4.7 and Theorem 4.8 "⇐"*: an affine étale chart `p : U ⟶ X` (Stacks 03H6), an affine
étale chart `t : V ⟶ Y ×_X U` (`Y ×_X U` is quasi-compact: Stacks 073B), `q = t ≫ p'`,
`g = t ≫ f'`, and `isRelativelyPerfect_of_pull`.

*Theorem 4.8 "⇒"*, GL26's proof: given the square
`(U, V, p, q, g)`, take an affine étale chart `s : U' ⟶ U`, `u = s ≫ p`.  By Proposition 4.5,
`L(pr₁)^*E` is `pr₂`-perfect on `Y ×_X U'`.  Put `V' = V ×_U U'` with projections `v`, `g'`; the
morphism `k = (v ≫ q, g') : V' ⟶ Y ×_X U'` is étale (Stacks 05W3), hence flat, so
`Lk^*L(pr₁)^*E ≅ Lv^*Lq^*E` is `g'`-perfect (`isRelativelyPerfect_pull_comp`); and `v` is étale
surjective, so `Lq^*E` is `g`-perfect by `isRelativelyPerfect_of_pull`.

## Rendering

* **Schemes.**  A "quasi-compact quasi-separated scheme" is an object `U` of the site
  (`BigFppfOver B S hS`) whose underlying scheme is quasi-compact and quasi-separated
  (`IsQcqsScheme U`), with its representable algebraic space `yonedaSpace B S hS U` (Stacks 025Z).
  The conditions of Corollary 4.7 and Theorem 4.8 are `FlatLocallyRelativelyPerfect f E` and
  `EtaleLocallyRelativelyPerfect f E`.
* In a tor-independent square with `s` flat the tor-independence is automatic and is not a
  hypothesis.  The variants of Proposition 4.5 with weaker hypotheses
  (`isRelativelyPerfect_pull_of_pushReflectsBounded`, `isRelativelyPerfect_pull_of_factorization`)
  are steps; Proposition 4.5 is proved as stated (`isRelativelyPerfect_pull_of_isQuasiAffineHom`).

## Assumptions

AxiomMath theorems only, as tagged inputs (listed in `Spaces/RelPerfect/Inputs.lean`):
`Tag06UQInput`, `Tag08F4Input`, `Tag08F5Input`, `Tag08FAInput`, `LP26.Tag08FABoundInput`,
`AffinePushIsLEInput`, `BaseChange.FlatBaseChangeInput`, `BaseChange.Tag08INInput`,
`Conservative.FlatPullbackExactInput`, `Conservative.FlatPullbackSupportInput`,
`Conservative.AffinePushforwardConservativeInput`, `LP26.SupportEmptyInput`,
`LP26.OpenImmersionCounitInput`, `LP26.Tag073BInput`, `LP26.Tag073BTwoInput`,
`LP26.QuasiCompactSourceInput`, `QuasiPerfect.QcohTruncLEInput`,
`Supported.AffineQuasiSeparatedInput`, `Tag08GBFourInput`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.RelPerfect

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Relative perfectness and isomorphisms, flat pullback -/

/-- `f`-perfectness is invariant under isomorphism. -/
theorem isRelativelyPerfect_of_iso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    {E F : D B S hS Y} (e : E ≅ F) (h : IsRelativelyPerfect f E) : IsRelativelyPerfect f F :=
  ⟨fun n => SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e) (h.1 n),
    fun A hA => Perfectness.dbqc_of_iso (((tensor Y).mapIso e).app ((pull f).obj A)) (h.2 A hA)⟩

section Descent

variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)

include h08F4 hex in
/-- **Flat pullback and composition**: if `M` is `g₀`-perfect and `k` is flat, then `Lk^*M` is
`(k ≫ g₀)`-perfect (`Lk^*(M ⊗^L Lg₀^*A) ≅ Lk^*M ⊗^L L(k ≫ g₀)^*A`, and flat pullback preserves
`D^b_qc`).  Used in GL26's proof of Theorem 4.8 ("because `h` is étale"). -/
theorem isRelativelyPerfect_pull_comp {V W U : AlgebraicSpaces B S hS} (k : V ⟶ W) (g₀ : W ⟶ U)
    (hk : IsFlatHom k) {M : D B S hS W} (hM : IsRelativelyPerfect g₀ M) :
    IsRelativelyPerfect (k ≫ g₀) ((pull k).obj M) :=
  ⟨h08F4 k M hM.1, fun A hA =>
    Perfectness.dbqc_of_iso
      (pullTensorIso k M ((pull g₀).obj A) ≪≫
        ((tensor V).obj ((pull k).obj M)).mapIso ((BaseChange.pullComp B S hS k g₀).app A).symm)
      (dbqc_pull_of_isFlat h08F4 hex k hk (hM.2 A hA))⟩

variable (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)

include h08F4 h08F5 hex hsupp hempty in
/-- **Descent of relative perfectness along a commutative square** (the argument of GL26
Proposition 4.6 and Corollary 4.7): let `q ≫ f = g ≫ p` with `p : U ⟶ X` flat and `q : V ⟶ Y` flat
and surjective.  If `E ∈ D_qc(Y)` and `Lq^*E` is `g`-perfect, then `E` is `f`-perfect. -/
theorem isRelativelyPerfect_of_pull {V U Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (p : U ⟶ X)
    (q : V ⟶ Y) (g : V ⟶ U) (w : q ≫ f = g ≫ p) (hp : IsFlatHom p) (hq : IsFlatHom q)
    (hqs : IsSurjective B S hS q.hom) {E : D B S hS Y} (hE : Dqc Y E)
    (h : IsRelativelyPerfect g ((pull q).obj E)) : IsRelativelyPerfect f E := by
  refine ⟨hE, fun A hA => ?_⟩
  refine dbqc_of_dbqc_pull hex hsupp hempty q hq hqs (h08F5 Y _ _ hE (h08F4 f A hA.2)) ?_
  exact Perfectness.dbqc_of_iso (pullTensorSquareIso w E A).symm
    (h.2 _ (dbqc_pull_of_isFlat h08F4 hex p hp hA))

include h08F4 h08F5 hex hsupp hempty in
/-- **Proposition 4.6** (`prop:relative_perfect_smooth_locality_descent`): let `f : Y ⟶ X` and
`s : U ⟶ X` be morphisms of algebraic spaces with `s` flat and surjective, and
`s' : W ⟶ Y`, `f' : W ⟶ U` the fibered square.  If `E ∈ D_qc(Y)` and `L(s')^*E` is `f'`-perfect,
then `E` is `f`-perfect. -/
theorem isRelativelyPerfect_of_pull_of_isPullback {Y X U W : AlgebraicSpaces B S hS} (f : Y ⟶ X) (s
    : U ⟶ X) {s' : W ⟶ Y}
    {f' : W ⟶ U} (sq : IsPullback s' f' f s) (hsfl : IsFlatHom s)
    (hssurj : IsSurjective B S hS s.hom) {E : D B S hS Y} (hE : Dqc Y E)
    (h : IsRelativelyPerfect f' ((pull s').obj E)) : IsRelativelyPerfect f E :=
  isRelativelyPerfect_of_pull h08F4 h08F5 hex hsupp hempty f s s' f' sq.w hsfl
    (Kernels.isFlat_of_isPullback' sq.flip hsfl)
    (isSurjective_of_isPullback B S hS sq.flip hssurj) hE h

end Descent

/-! ### Proposition 4.5 -/

section Ascent

variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (hF : BaseChange.FlatBaseChangeInput B S hS)
  (hIN : BaseChange.Tag08INInput B S hS)

include h08F4 h08F5 h08FA h08FAb hIN in
/-- **The argument of Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`), **with
the base change isomorphism as hypothesis**: let `s' : W ⟶ Y`, `f' : W ⟶ U` be the fibered square
of `f : Y ⟶ X` and `s : U ⟶ X`, with `s` quasi-compact and quasi-separated and `X` quasi-compact.
Suppose `Lf^*Rs_*A ≅ R(s')_*L(f')^*A` for every `A ∈ D_qc(U)` (`hbc`) and that `R(s')_*` reflects
boundedness on `D_qc(W)`.  If `E` is `f`-perfect, then `L(s')^*E` is `f'`-perfect.

GL26's proof of Proposition 4.5; `hbc` holds for `s` flat
(`isRelativelyPerfect_pull_of_pushReflectsBounded`) and, more generally, for `s`, `f` Tor
independent (Stacks 08IR; `Dbcoh.isRelativelyPerfect_pull_of_torIndependent`). -/
theorem isRelativelyPerfect_pull_of_baseChangeIso {Y X U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hsqc : IsQuasiCompact B S hS s.hom) (hsqs : IsQuasiSeparated B S hS s.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hbc : ∀ A : D B S hS U, Dqc U A →
      Nonempty ((pull f).obj ((push s).obj A) ≅ (push s').obj ((pull f').obj A)))
    (hrefl : PushReflectsBounded s') {E : D B S hS Y} (hE : IsRelativelyPerfect f E) :
    IsRelativelyPerfect f' ((pull s').obj E) := by
  have hE' : Dqc W ((pull s').obj E) := h08F4 s' E hE.1
  refine ⟨hE', fun A hA => ?_⟩
  have sq' := AlgebraicSpaces.isPullback_hom B S hS sq.flip
  have hs'qc : IsQuasiCompact B S hS s'.hom := isQuasiCompact_of_isPullback B S hS sq' hsqc
  have hs'qs : IsQuasiSeparated B S hS s'.hom := isQuasiSeparated_of_isPullback B S hS sq' hsqs
  have hG : Dqc W ((pull f').obj A) := h08F4 f' A hA.2
  -- `E ⊗^L Lf^* Rs_* A ∈ D^b_qc(Y)` (Lemma 4.3)
  have h₁ := hE.2 _ (dbqc_push_of_isQuasiCompact_of_isQuasiSeparated h08FA h08FAb s hsqc hsqs hXqc
      hA)
  -- base change: `Lf^* Rs_* A ≅ R(s')_* L(f')^* A`
  obtain ⟨ebc⟩ := hbc A hA.2
  have h₂ : Dbqc Y (tensorObj E ((push s').obj ((pull f').obj A))) :=
    Perfectness.dbqc_of_iso (((tensor Y).obj E).mapIso ebc) h₁
  -- the symmetry of `⊗^L` and the projection formula
  have h₃ : Dbqc Y (tensorObj ((push s').obj ((pull f').obj A)) E) :=
    Perfectness.dbqc_of_iso (((tensorBraiding Y).app E).app _) h₂
  have hpf := hIN s' hs'qc hs'qs _ hG E hE.1
  have h₄ : Dbqc Y ((push s').obj (tensorObj ((pull f').obj A) ((pull s').obj E))) :=
    Perfectness.dbqc_of_iso (@asIso _ _ _ _ _ hpf) h₃
  -- `R(s')_*` reflects boundedness
  have h₅ := hrefl _ (h08F5 W _ _ hG hE') h₄
  exact Perfectness.dbqc_of_iso
      (((tensorBraiding W).app ((pull f').obj A)).app ((pull s').obj E)) h₅

include h08F4 h08F5 h08FA h08FAb hF hIN in
/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`), **with the conclusion of
Lemma 4.4 for `s'` as hypothesis**: let `f : Y ⟶ X` and `s : U ⟶ X` be morphisms of algebraic
spaces, `s` flat, quasi-compact and quasi-separated, `X` quasi-compact, and `s' : W ⟶ Y`,
`f' : W ⟶ U` the fibered square.  If `R(s')_*` reflects boundedness on `D_qc(W)` and `E` is
`f`-perfect, then `L(s')^*E` is `f'`-perfect.

GL26 assumes `s` quasi-affine (and `Y`, `X`, `U` quasi-compact quasi-separated) and obtains the
hypothesis on `s'` from Lemma 4.4, `s'` being quasi-affine by base change; Lemma 4.4 is proved here
only for a morphism given with a factorization (`isRelativelyPerfect_pull_of_factorization`).  The
flat case of `isRelativelyPerfect_pull_of_baseChangeIso` (flat base change,
`BaseChange.FlatBaseChangeInput`). -/
theorem isRelativelyPerfect_pull_of_pushReflectsBounded {Y X U W : AlgebraicSpaces B S hS} (f : Y ⟶
    X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hsqc : IsQuasiCompact B S hS s.hom) (hsqs : IsQuasiSeparated B S hS s.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hsfl : IsFlatHom s)
    (hrefl : PushReflectsBounded s') {E : D B S hS Y} (hE : IsRelativelyPerfect f E) :
    IsRelativelyPerfect f' ((pull s').obj E) :=
  isRelativelyPerfect_pull_of_baseChangeIso h08F4 h08F5 h08FA h08FAb hIN f s sq hsqc hsqs hXqc
    (fun A hA => ⟨@asIso _ _ _ _ _ (hF sq.flip hsqc hsqs hsfl A hA)⟩) hrefl hE

variable (h06UQ : Tag06UQInput B S hS) (htr : QuasiPerfect.QcohTruncLEInput B S hS)
  (hle : AffinePushIsLEInput B S hS)
  (haff : Conservative.AffinePushforwardConservativeInput B S hS)
  (hcounit : LP26.OpenImmersionCounitInput B S hS)

include h08F4 h08F5 h08FA h08FAb hF hIN h06UQ htr hle haff hcounit in
/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`) **for `s` given with a
factorization** `s = j ≫ p` into a quasi-compact open immersion `j : U ⟶ P` and an affine morphism
`p : P ⟶ X`, with `j ≫ p` flat, quasi-compact and quasi-separated and `X` quasi-compact: if `E` is
`f`-perfect, then `L(s')^*E` is `f'`-perfect.  The base change `s'` factors as the base changes of
`j` and `p`, and `pushReflectsBounded_comp_of_factorization` applies.  For `s` quasi-affine such a
factorization is Stacks 081X/086S. -/
theorem isRelativelyPerfect_pull_of_factorization {Y X U P W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (j : U ⟶ P)
    (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hp : IsAffineHom B S hS p.hom) {s' : W ⟶ Y} {f' : W ⟶ U}
    (sq : IsPullback s' f' f (j ≫ p)) (hsqc : IsQuasiCompact B S hS (j ≫ p).hom)
    (hsqs : IsQuasiSeparated B S hS (j ≫ p).hom) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hsfl : IsFlatHom (j ≫ p)) {E : D B S hS Y} (hE : IsRelativelyPerfect f E) :
    IsRelativelyPerfect f' ((pull s').obj E) := by
  refine isRelativelyPerfect_pull_of_pushReflectsBounded h08F4 h08F5 h08FA h08FAb hF hIN f (j ≫ p)
      sq hsqc
    hsqs hXqc hsfl ?_ hE
  -- `s' = j' ≫ p'`, with `j'` and `p'` the base changes of `j` and `p` along `f`.
  let j' : W ⟶ pullback f p :=
    pullback.lift s' (f' ≫ j) (by rw [Category.assoc]; exact sq.w)
  have hfac : j' ≫ pullback.fst f p = s' := pullback.lift_fst _ _ _
  have sqj : IsPullback j' f' (pullback.snd f p) j := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f p)
    rw [hfac]
    exact sq
  have hj' : IsOpenImmersion B S hS j'.hom := isOpenImmersion_of_isPullback B S hS sqj.flip hj
  have hj'qc : IsQuasiCompact B S hS j'.hom :=
    isQuasiCompact_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sqj.flip) hjqc
  have hp' : IsAffineHom B S hS (pullback.fst f p).hom :=
    isAffineHom_of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f p).flip) hp
  rw [← hfac]
  exact pushReflectsBounded_comp_of_factorization h06UQ h08F4 h08FA htr hle haff hcounit j'
    (pullback.fst f p) hj' hj'qc hp'

end Ascent

/-! ### Squares of schemes over `f` -/

/-- A **quasi-compact quasi-separated scheme** of the site: an object of `BigFppfOver B S hS`
whose underlying scheme is quasi-compact and quasi-separated. -/
def IsQcqsScheme (U : BigFppfOver B S hS) : Prop :=
  CompactSpace ((BigFppfOver.toScheme B S hS).obj U) ∧
    QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U)

/-- An affine scheme of the site is quasi-compact and quasi-separated. -/
theorem isQcqsScheme_of_isAffine {U : BigFppfOver B S hS}
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)) : IsQcqsScheme U :=
  ⟨inferInstance, inferInstance⟩

/-- **The hypothesis of Corollary 4.7** (`cor:smooth_locally_f_perfect_implies_f_perfect`):
`Lq^*E` is `g`-perfect for every commutative square `q ≫ f = g ≫ p` in which `p : U ⟶ X` and
`q : V ⟶ Y` are flat surjective morphisms from quasi-compact quasi-separated schemes. -/
def FlatLocallyRelativelyPerfect {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y) :
    Prop :=
  ∀ (U V : BigFppfOver B S hS) (p : yonedaSpace B S hS U ⟶ X) (q : yonedaSpace B S hS V ⟶ Y)
    (g : yonedaSpace B S hS V ⟶ yonedaSpace B S hS U), q ≫ f = g ≫ p →
    IsQcqsScheme U → IsQcqsScheme V → IsFlatHom p → IsSurjective B S hS p.hom → IsFlatHom q →
    IsSurjective B S hS q.hom → IsRelativelyPerfect g ((pull q).obj E)

/-- **The condition of Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`): `Lq^*E` is
`g`-perfect for every commutative square `q ≫ f = g ≫ p` in which `p : U ⟶ X` and `q : V ⟶ Y` are
étale surjective morphisms from quasi-compact quasi-separated schemes. -/
def EtaleLocallyRelativelyPerfect {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y) :
    Prop :=
  ∀ (U V : BigFppfOver B S hS) (p : yonedaSpace B S hS U ⟶ X) (q : yonedaSpace B S hS V ⟶ Y)
    (g : yonedaSpace B S hS V ⟶ yonedaSpace B S hS U), q ≫ f = g ≫ p →
    IsQcqsScheme U → IsQcqsScheme V → IsEtale B S hS p.hom → IsSurjective B S hS p.hom →
    IsEtale B S hS q.hom → IsSurjective B S hS q.hom → IsRelativelyPerfect g ((pull q).obj E)

/-- The condition of Corollary 4.7 implies that of Theorem 4.8: étale morphisms are flat. -/
theorem etaleLocally_of_flatLocally {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    {E : D B S hS Y} (h : FlatLocallyRelativelyPerfect f E) :
    EtaleLocallyRelativelyPerfect f E :=
  fun U V p q g w hU hV hp hps hq hqs =>
    h U V p q g w hU hV (isFlat_of_isEtale B S hS hp) hps (isFlat_of_isEtale B S hS hq) hqs

/-- **Stacks 03H6**: a quasi-compact algebraic space has an étale surjective chart from an affine
scheme of the site (AxiomMath's `isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`
and `presheafSurjective_iff_isSurjective_yoneda`, in the import closure). -/
theorem exists_affine_etale_chart (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) :
    ∃ (U : BigFppfOver B S hS) (p : yonedaSpace B S hS U ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧ IsEtale B S hS p.hom ∧
        IsSurjective B S hS p.hom := by
  obtain ⟨U, p, hU, hsurj, hét⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hXqc
  exact ⟨U, ObjectProperty.homMk p, hU, hét,
    (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U p).1 hsurj⟩

/-- The algebraic space of an affine scheme of the site is quasi-compact. -/
theorem isQuasiCompactSpace_yonedaSpace {U : BigFppfOver B S hS}
    (hU : CompactSpace ((BigFppfOver.toScheme B S hS).obj U)) :
    IsQuasiCompactSpace B S hS (yonedaSpace B S hS U).1 :=
  isQuasiCompact_yoneda_of_compact B S hS U hU

/-! ### Corollary 4.7 and Theorem 4.8 -/

section Local

variable (hZ : B.Contains (⊤_ Scheme.{u}))
variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (h073B : LP26.Tag073BInput B S hS)

include hZ h08F4 h08F5 hex hsupp hempty h073B in
/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), **"⇐"**, "Moreover" clause: let
`f : Y ⟶ X` be a morphism of algebraic spaces with `X` quasi-compact quasi-separated and `Y`
quasi-compact, and `E ∈ D_qc(Y)`.  If `Lq^*E` is `g`-perfect for every commutative square
`q ≫ f = g ≫ p` with `p`, `q` étale surjective morphisms from quasi-compact quasi-separated
schemes, then `E` is `f`-perfect.  It contains "⇐" for `f` quasi-compact quasi-separated; its
proof is that of Corollary 4.7. -/
theorem isRelativelyPerfect_of_etaleLocally (hsrc : LP26.QuasiCompactSourceInput B S hS)
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    {E : D B S hS Y} (hE : Dqc Y E) (h : EtaleLocallyRelativelyPerfect f E) :
    IsRelativelyPerfect f E := by
  -- an affine étale chart `p : U ⟶ X`
  obtain ⟨U, p, hU, hp, hpsurj⟩ := exists_affine_etale_chart X hXqc
  have hUqc := isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hU).1
  have sq := IsPullback.of_hasPullback f p
  have hp' : IsEtale B S hS (pullback.fst f p).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sq.flip hp
  have hp'surj : IsSurjective B S hS (pullback.fst f p).hom :=
    isSurjective_of_isPullback B S hS sq.flip hpsurj
  -- `Y ×_X U` is quasi-compact; an affine étale chart `t : V ⟶ Y ×_X U`
  have hWqc : IsQuasiCompactSpace B S hS (pullback f p).1 :=
    hsrc Y.2 hYqc _ (isQuasiCompact_of_isPullback B S hS
      (AlgebraicSpaces.isPullback_hom B S hS sq.flip) (h073B hZ X.2 hXqs hUqc p.hom))
  obtain ⟨V, t, hV, ht, htsurj⟩ := exists_affine_etale_chart (pullback f p) hWqc
  have hq : IsEtale B S hS (t ≫ pullback.fst f p).hom := isEtale_comp B S hS ht hp'
  have hqsurj : IsSurjective B S hS (t ≫ pullback.fst f p).hom :=
    isSurjective_comp B S hS htsurj hp'surj
  have w : (t ≫ pullback.fst f p) ≫ f = (t ≫ pullback.snd f p) ≫ p := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  exact isRelativelyPerfect_of_pull h08F4 h08F5 hex hsupp hempty f p _ _ w
    (isFlat_of_isEtale B S hS hp) (isFlat_of_isEtale B S hS hq) hqsurj hE
    (h U V p _ _ w (isQcqsScheme_of_isAffine hU) (isQcqsScheme_of_isAffine hV) hp hpsurj hq
      hqsurj)

include hZ h08F4 h08F5 hex hsupp hempty h073B in
/-- **Corollary 4.7** (`cor:smooth_locally_f_perfect_implies_f_perfect`): let `f : Y ⟶ X` be a
morphism of algebraic spaces with `X` quasi-compact quasi-separated and `Y` quasi-compact, and
`E ∈ D_qc(Y)`.  If `Lq^*E` is `g`-perfect for every commutative square `q ≫ f = g ≫ p` where
`p : U ⟶ X` and `q : V ⟶ Y` are flat surjective morphisms from quasi-compact quasi-separated
schemes, then `E` is `f`-perfect. -/
theorem isRelativelyPerfect_of_flatLocally (hsrc : LP26.QuasiCompactSourceInput B S hS) {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    {E : D B S hS Y} (hE : Dqc Y E) (h : FlatLocallyRelativelyPerfect f E) :
    IsRelativelyPerfect f E :=
  isRelativelyPerfect_of_etaleLocally hZ h08F4 h08F5 hex hsupp hempty h073B hsrc f hXqc hXqs
    hYqc hE (etaleLocally_of_flatLocally f h)

variable (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (hF : BaseChange.FlatBaseChangeInput B S hS)
  (hIN : BaseChange.Tag08INInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (haffqs : Supported.AffineQuasiSeparatedInput B S hS)

include hZ h08F4 h08F5 hex hsupp hempty h073B h08FA h08FAb hF hIN h073B2 haffqs in
/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), **"⇒", from Lemma 4.4 for the
étale charts of `X`**: let `f : Y ⟶ X` be a morphism of algebraic spaces with `X` quasi-compact
quasi-separated, such that for every étale morphism `u : U' ⟶ X` from an affine scheme the
derived direct image along the base change `Y ×_X U' ⟶ Y` reflects boundedness on `D_qc`
(`hrefl`).  If `E` is `f`-perfect, then `Lq^*E` is `g`-perfect for every commutative square
`q ≫ f = g ≫ p` with `p`, `q` étale morphisms from quasi-compact quasi-separated schemes.

`hrefl` is what GL26's proof takes from Lemma 2.19 (`u` is quasi-affine) and Lemma 4.4 (for its
base change); neither is available in `Spaces` in that generality (module docstring). -/
theorem etaleLocally_of_isRelativelyPerfect {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hrefl : ∀ (U' : BigFppfOver B S hS) (u : yonedaSpace B S hS U' ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U') → IsEtale B S hS u.hom →
      PushReflectsBounded (pullback.fst f u))
    {E : D B S hS Y} (hE : IsRelativelyPerfect f E) : EtaleLocallyRelativelyPerfect f E := by
  intro U V p q g w hU _ hp _ hq _
  -- an affine étale chart `s : U' ⟶ U`, and `u = s ≫ p`
  obtain ⟨U', s, hU', hs, hssurj⟩ :=
    exists_affine_etale_chart (yonedaSpace B S hS U) (isQuasiCompactSpace_yonedaSpace hU.1)
  have hu : IsEtale B S hS (s ≫ p).hom := isEtale_comp B S hS hs hp
  have hU'qc := isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hU').1
  have hU'qs : IsAbsolutelyQuasiSeparated B S hS hZ (yonedaSpace B S hS U').1 :=
    haffqs hZ U' hU'
  -- Proposition 4.5 for `u`
  have hM := isRelativelyPerfect_pull_of_pushReflectsBounded h08F4 h08F5 h08FA h08FAb hF hIN f (s ≫
      p)
    (IsPullback.of_hasPullback f (s ≫ p)) (h073B hZ X.2 hXqs hU'qc (s ≫ p).hom)
    (h073B2 hZ (yonedaSpace B S hS U').2 hU'qs (s ≫ p).hom) hXqc (isFlat_of_isEtale B S hS hu)
    (hrefl U' (s ≫ p) hU' hu) hE
  -- `V' = V ×_U U'`, with `v : V' ⟶ V` étale surjective and `g' : V' ⟶ U'`
  have hv : IsEtale B S hS (pullback.fst g s).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ (IsPullback.of_hasPullback g s).flip hs
  have hvsurj : IsSurjective B S hS (pullback.fst g s).hom :=
    isSurjective_of_isPullback B S hS (IsPullback.of_hasPullback g s).flip hssurj
  -- `k : V' ⟶ Y ×_X U'` is étale (Stacks 05W3), hence flat
  have hcond : (pullback.fst g s ≫ q) ≫ f = pullback.snd g s ≫ s ≫ p := by
    rw [Category.assoc, w, ← Category.assoc, pullback.condition, Category.assoc]
  have hk₁ : pullback.lift (pullback.fst g s ≫ q) (pullback.snd g s) hcond ≫
      pullback.fst f (s ≫ p) = pullback.fst g s ≫ q := pullback.lift_fst _ _ _
  have hk₂ : pullback.lift (pullback.fst g s ≫ q) (pullback.snd g s) hcond ≫
      pullback.snd f (s ≫ p) = pullback.snd g s := pullback.lift_snd _ _ _
  have hfst : IsEtale B S hS (pullback.fst f (s ≫ p)).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ (IsPullback.of_hasPullback f (s ≫ p)).flip hu
  have hk : IsEtale B S hS
      (pullback.lift (pullback.fst g s ≫ q) (pullback.snd g s) hcond).hom :=
    isEtale_of_isEtale_over B S hS (pullback g s).2 (pullback f (s ≫ p)).2 Y.2 _
      (pullback.fst g s ≫ q).hom (pullback.fst f (s ≫ p)).hom (isEtale_comp B S hS hv hq) hfst
      (congrArg (fun k => k.hom) hk₁)
  have h₁ := isRelativelyPerfect_pull_comp h08F4 hex _ (pullback.snd f (s ≫ p))
    (isFlat_of_isEtale B S hS hk) hM
  rw [hk₂] at h₁
  -- `Lk^* L(pr₁)^* E ≅ Lv^* Lq^* E`, and descent along `v`
  have h₂ : IsRelativelyPerfect (pullback.snd g s)
      ((pull (pullback.fst g s)).obj ((pull q).obj E)) :=
    isRelativelyPerfect_of_iso (pullSquareIso hk₁ E) h₁
  exact isRelativelyPerfect_of_pull h08F4 h08F5 hex hsupp hempty g s (pullback.fst g s)
    (pullback.snd g s) pullback.condition (isFlat_of_isEtale B S hS hs)
    (isFlat_of_isEtale B S hS hv) hvsurj (h08F4 q E hE.1) h₂

include hZ h08F4 h08F5 hex hsupp hempty h073B h08FA h08FAb hF hIN h073B2 haffqs in
/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), **from Lemma 4.4 for the étale
charts of `X`**: let `X` be a quasi-compact quasi-separated algebraic space and `f : Y ⟶ X` a
quasi-compact morphism of algebraic spaces such that, for every étale morphism `u : U' ⟶ X` from
an affine scheme, the derived direct image along `Y ×_X U' ⟶ Y` reflects boundedness on `D_qc`
(`hrefl`: GL26 Lemmas 2.19 and 4.4).  Then `E ∈ D_qc(Y)` is `f`-perfect if and only if `Lq^*E` is
`g`-perfect for every commutative square `q ≫ f = g ≫ p` with `p : U ⟶ X`, `q : V ⟶ Y` étale
surjective morphisms from quasi-compact quasi-separated schemes.

GL26 assumes `f` quasi-compact and quasi-separated; quasi-separatedness is not needed.  Without
`hrefl`: "⇐" is `isRelativelyPerfect_of_etaleLocally`. -/
theorem isRelativelyPerfect_iff_etaleLocally_of_pushReflectsBounded (hsrc :
    LP26.QuasiCompactSourceInput B S hS)
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (hrefl : ∀ (U' : BigFppfOver B S hS) (u : yonedaSpace B S hS U' ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U') → IsEtale B S hS u.hom →
      PushReflectsBounded (pullback.fst f u))
    {E : D B S hS Y} (hE : Dqc Y E) :
    IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E :=
  ⟨etaleLocally_of_isRelativelyPerfect hZ h08F4 h08F5 hex hsupp hempty h073B h08FA h08FAb hF
      hIN h073B2 haffqs f hXqc hXqs hrefl,
    isRelativelyPerfect_of_etaleLocally hZ h08F4 h08F5 hex hsupp hempty h073B hsrc f hXqc hXqs
      (hsrc X.2 hXqc f.hom hfqc) hE⟩

include hZ h08F4 h08F5 h073B h08FA h08FAb hF hIN h073B2 in
/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`), **as stated in GL26, from
Lemma 4.4** (`QuasiAffinePushReflectsBoundedStatement`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces, `s : U ⟶ X` a flat quasi-affine morphism from a
quasi-compact quasi-separated algebraic space, and `s' : W ⟶ Y`, `f' : W ⟶ U` the fibered square.
If `E` is `f`-perfect, then `L(s')^*E` is `f'`-perfect.  The base change `s'` is quasi-affine
(Stacks 03WO) and a morphism of quasi-compact quasi-separated spaces, so Lemma 4.4 applies to it. -/
theorem isRelativelyPerfect_pull_of_isQuasiAffineHom
    (h44 : QuasiAffinePushReflectsBoundedStatement B S hS hZ)
    (hsrc : LP26.QuasiCompactSourceInput B S hS) {Y X U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ U.1)
    (hsfl : IsFlatHom s) (hsqa : Statements.IsQuasiAffineHom s) {E : D B S hS Y}
    (hE : IsRelativelyPerfect f E) : IsRelativelyPerfect f' ((pull s').obj E) := by
  have hsqc := h073B hZ X.2 hXqs hUqc s.hom
  have hsqs := h073B2 hZ U.2 hUqs s.hom
  have sq' := AlgebraicSpaces.isPullback_hom B S hS sq.flip
  have hs'qc : IsQuasiCompact B S hS s'.hom := isQuasiCompact_of_isPullback B S hS sq' hsqc
  have hs'qs : IsQuasiSeparated B S hS s'.hom := isQuasiSeparated_of_isPullback B S hS sq' hsqs
  have hs'qa : Statements.IsQuasiAffineHom s' := IsQuasiAffineHom.of_isPullback sq' hsqa
  exact isRelativelyPerfect_pull_of_pushReflectsBounded h08F4 h08F5 h08FA h08FAb hF hIN f s sq hsqc
      hsqs
    hXqc hsfl
    (h44 s' ⟨hsrc Y.2 hYqc _ hs'qc,
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ W.2 hYqs hs'qs, hYqs, hs'qc,
      hs'qs⟩ hYqc hs'qa) hE

include hZ h08F4 h08F5 hex hsupp hempty h073B h08FA h08FAb hF hIN h073B2 haffqs in
/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), **as stated in GL26, from Lemma 4.4**
(`QuasiAffinePushReflectsBoundedStatement`) **and Lemma 2.19 for `X`** (`hqa`: every étale morphism
`U' ⟶ X` from an affine scheme is quasi-affine): let `X` be a quasi-compact quasi-separated
algebraic space and `f : Y ⟶ X` a quasi-compact quasi-separated morphism of algebraic spaces.  Then
`E ∈ D_qc(Y)` is `f`-perfect if and only if `Lq^*E` is `g`-perfect for every commutative square
`q ≫ f = g ≫ p` with `p : U ⟶ X`, `q : V ⟶ Y` étale surjective morphisms from quasi-compact
quasi-separated schemes. -/
theorem isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts
    (h44 : QuasiAffinePushReflectsBoundedStatement B S hS
    hZ)
    (hsrc : LP26.QuasiCompactSourceInput B S hS) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hqa : ∀ (U' : BigFppfOver B S hS) (u : yonedaSpace B S hS U' ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U') → IsEtale B S hS u.hom →
      Statements.IsQuasiAffineHom u)
    {E : D B S hS Y} (hE : Dqc Y E) :
    IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E := by
  have hYqc := hsrc X.2 hXqc f.hom hfqc
  have hYqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ Y.2 hXqs hfqs
  refine isRelativelyPerfect_iff_etaleLocally_of_pushReflectsBounded hZ h08F4 h08F5 hex hsupp hempty
      h073B h08FA h08FAb
    hF hIN h073B2 haffqs hsrc f hXqc hXqs hfqc (fun U' u hU' hu => ?_) hE
  have hU'qc := isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hU').1
  have sq' := AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f u).flip
  have h₁ : IsQuasiCompact B S hS (pullback.fst f u).hom :=
    isQuasiCompact_of_isPullback B S hS sq' (h073B hZ X.2 hXqs hU'qc u.hom)
  have h₂ : IsQuasiSeparated B S hS (pullback.fst f u).hom :=
    isQuasiSeparated_of_isPullback B S hS sq'
      (h073B2 hZ (yonedaSpace B S hS U').2 (haffqs hZ U' hU') u.hom)
  exact h44 _ ⟨hsrc Y.2 hYqc _ h₁,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ (pullback f u).2 hYqs h₂, hYqs, h₁,
    h₂⟩ hYqc (IsQuasiAffineHom.of_isPullback sq' (hqa U' u hU' hu))

variable (h06UQ : Tag06UQInput B S hS) (htr : QuasiPerfect.QcohTruncLEInput B S hS)
  (hle : AffinePushIsLEInput B S hS)
  (haff : Conservative.AffinePushforwardConservativeInput B S hS)

include hZ h08F4 h08F5 hex hsupp hempty h073B h08FA h08FAb hF hIN h073B2 haffqs h06UQ htr hle
  haff in
/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`) **when the étale charts of `X` are
affine morphisms**, unconditionally (AxiomMath inputs only): let `X` be a quasi-compact
quasi-separated algebraic space such that every étale morphism `U' ⟶ X` from an affine scheme is
affine (`haffu`; for instance `X` separated,
`isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated`), and `f : Y ⟶ X` a quasi-compact
morphism.  Then `E ∈ D_qc(Y)` is `f`-perfect if and only if `Lq^*E` is `g`-perfect for every
commutative square `q ≫ f = g ≫ p` with `p`, `q` étale surjective morphisms from quasi-compact
quasi-separated schemes.  Lemma 4.4 is then needed only for affine morphisms
(`pushReflectsBounded_of_isAffineHom`). -/
theorem isRelativelyPerfect_iff_etaleLocally_of_affine_charts (hsrc : LP26.QuasiCompactSourceInput B
    S hS)
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (haffu : ∀ (U' : BigFppfOver B S hS) (u : yonedaSpace B S hS U' ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U') → IsEtale B S hS u.hom →
      IsAffineHom B S hS u.hom)
    {E : D B S hS Y} (hE : Dqc Y E) :
    IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E :=
  isRelativelyPerfect_iff_etaleLocally_of_pushReflectsBounded hZ h08F4 h08F5 hex hsupp hempty h073B
      h08FA h08FAb hF hIN
    h073B2 haffqs hsrc f hXqc hXqs hfqc
    (fun U' u hU' hu => pushReflectsBounded_of_isAffineHom h06UQ htr hle haff _
      (isAffineHom_of_isPullback
        (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f u).flip)
        (haffu U' u hU' hu))) hE

include hZ h08F4 h08F5 hex hsupp hempty h073B h08FA h08FAb hF hIN h073B2 haffqs h06UQ htr hle
  haff in
/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`) **for `X` separated**,
unconditionally (AxiomMath inputs only): let `X` be a quasi-compact separated algebraic space
(separated in the absolute sense of Stacks 03BS; then `X` is quasi-separated) and `f : Y ⟶ X` a
quasi-compact morphism of algebraic spaces.  Then `E ∈ D_qc(Y)` is `f`-perfect if and only if
`Lq^*E` is `g`-perfect for every commutative square `q ≫ f = g ≫ p` with `p : U ⟶ X`, `q : V ⟶ Y`
étale surjective morphisms from quasi-compact quasi-separated schemes.  A morphism from an affine
scheme to a separated space is affine (Stacks 08GB (4), `Tag08GBFourInput`).

GL26 states the theorem for `X` quasi-compact quasi-separated; the general case needs Lemmas 2.19
and 4.4 (`isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts`). -/
theorem isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated (h08GB : Tag08GBFourInput B S
    hS)
    (hsrc : LP26.QuasiCompactSourceInput B S hS) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXsep : IsAbsolutelySeparated B S hS hZ X.1)
    (hfqc : IsQuasiCompact B S hS f.hom) {E : D B S hS Y} (hE : Dqc Y E) :
    IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E :=
  isRelativelyPerfect_iff_etaleLocally_of_affine_charts hZ h08F4 h08F5 hex hsupp hempty h073B h08FA
      h08FAb hF hIN h073B2
    haffqs h06UQ htr hle haff hsrc f hXqc
    (isAbsolutelyQuasiSeparated_of_isAbsolutelySeparated B S hS hZ X.1 hXsep) hfqc
    (fun U' u hU' _ => h08GB hZ u.hom ⟨U', hU', ⟨Iso.refl _⟩⟩ hXsep) hE

end Local

end RelativeFM.Spaces.RelPerfect
