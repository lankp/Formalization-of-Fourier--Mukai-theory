/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.PerfectLocality.Inputs

/-!
# GL26 Lemma 3.8: the derived fibre is bounded at one representative iff at all

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26):

* **Lemma 3.8** (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`): let `X` be an
  algebraic space, `p ∈ |X|` and `E` a pseudo-coherent complex on `X`.  Then `Li^*E ∈ D^b_coh(k)`
  for *some* `i : Spec(k) ⟶ X` representing `p` iff `Lt^*E ∈ D^b_coh(L)` for *every*
  `t : Spec(L) ⟶ X` representing `p` (`exists_dbCoh_pull_iff_forall_dbCoh_pull`).

## Proof

Two representatives of the same point have a common extension (Stacks 03BU, AxiomMath's
`FieldValuedPoint.class_eq_class_iff`): a representative `r : Spec(ℓ) ⟶ X` with `r = i ∘ c` and
`r = t ∘ c'` for morphisms `c : Spec(ℓ) ⟶ Spec(k)`, `c' : Spec(ℓ) ⟶ Spec(L)`
(`hom_eq_of_dominates`).  So it suffices to compare a representative `x` with one `r = x ∘ c`
dominating it (`dbCoh_pull_iff_of_dominates`).  A morphism of field spectra is flat and surjective
(Stacks 06QV, AxiomMath's `isFlat_of_fieldCover`, `isSurjective_of_fieldCover`, applied with the
identity of `Spec(k)` as the cover; the identity is smooth, hence flat,
`Conservative.FlatOfSmoothInput`).  Then `Lr^*E ≅ Lc^*(Lx^*E)` (Stacks 0D6D, `BaseChange.pullComp`),
`Hⁿ(Lc^*M) ≅ c^*Hⁿ(M)` for flat `c` (`Conservative.homologyPullIsoOfIsFlat`), and `c^*` detects zero
on quasi-coherent modules because `c` is faithfully flat (GL26 Lemma 2.15,
`Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective`): `Lx^*E` is
bounded iff `Lr^*E` is.  Pseudo-coherence and quasi-coherence of `Lx^*E` hold for every
representative (Stacks 08H4 for spaces, 08JL, 08F4), so `D^b_coh` membership is boundedness.  GL26
argues in the same way, through Lemmas 2.15 and 3.7.

## Rendering

* A representative of `p` is a `Representative X` (AxiomMath's field-valued point, a field `k`
  with `Spec(k)` in the site and a section of `X` over it; `Spaces/Statements/Notions.lean`),
  `x.hom : Spec(k) ⟶ X` its morphism and `x.Represents p` that its class is `p`.
  `D^b_coh(k)` is `DbCoh` of the space `Spec(k)` (bounded, pseudo-coherent, quasi-coherent
  cohomology; GL26 §2.2).

## Lemma 3.9

**Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`) is
`SpacesVerified.Lemma39.exists_dbCoh_pull_iff_forall_generalization`; its chart comparison of
derived fibres is
outside the `Spaces` closure.

## Assumptions

The tagged AxiomMath inputs `PseudoCoherentPullbackInput`, `Tag08JLInput` (this directory),
`Spaces.Tag08F4Input`, `Conservative.FlatPullbackExactInput`,
`Conservative.FlatPullbackSupportInput`, `Conservative.FlatOfSmoothInput`, `LP26.SupportEmptyInput`;
nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.PerfectLocality

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Dominating representatives -/

section Dominates

variable {X : AlgebraicSpaces B S hS}

/-- The morphism `Spec(ℓ) ⟶ Spec(k)` of representable spaces induced by a morphism
`c : r.siteObject ⟶ x.siteObject` of the site. -/
abbrev domHom {r x : Representative X}
    (c : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) : r.space ⟶ x.space :=
  ObjectProperty.homMk (yoneda.map c)

/-- If `r` dominates `x` through `c` (AxiomMath's `Dominates`: `X(c)(x) = r`), then
`r = x ∘ c` as morphisms `Spec(ℓ) ⟶ X`. -/
theorem hom_eq_of_dominates {r x : Representative X}
    (c : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1)
    (hc : X.1.map c.op x.value = r.value) : r.hom = domHom c ≫ x.hom := by
  apply ObjectProperty.hom_ext
  change yonedaEquiv.symm r.value = yoneda.map c ≫ yonedaEquiv.symm x.value
  rw [← hc, yonedaEquiv_symm_map]
  rfl

variable (hsm : Conservative.FlatOfSmoothInput B S hS)

/-- The identity of `Spec(k)` is surjective on points. -/
theorem isSurjective_id_space (x : Representative X) :
    IsSurjective B S hS (𝟙 x.space : x.space ⟶ x.space).hom := by
  change Function.Surjective (pointsMap B S hS x.space.1 (𝟙 x.space.1))
  rw [pointsMap_id]
  exact Function.surjective_id

include hsm in
/-- **A morphism of field spectra is flat** (Stacks 06QV, AxiomMath's `isFlat_of_fieldCover`, with
the identity of `Spec(k)`, smooth hence flat, as the surjective flat cover). -/
theorem isFlat_domHom {r x : Representative X}
    (c : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) : IsFlatHom (domHom c) :=
  isFlat_of_fieldCover B S hS (yoneda.obj (x.siteObject B S hS X.1))
    (isAlgebraicSpace_yoneda B S hS _) x.carrier x.contained x.toBase
    (𝟙 _) (isSurjective_id_space x) (hsm _ (isSmooth_id B S hS (isAlgebraicSpace_yoneda B S hS _)))
    r.carrier r.contained r.toBase (yoneda.map c)

/-- **A morphism of field spectra is surjective** (Stacks 06QV, AxiomMath's
`isSurjective_of_fieldCover`). -/
theorem isSurjective_domHom {r x : Representative X}
    (c : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) :
    IsSurjective B S hS (domHom c).hom :=
  isSurjective_of_fieldCover B S hS (yoneda.obj (x.siteObject B S hS X.1)) x.carrier x.contained
    x.toBase (𝟙 _) (isSurjective_id_space x) r.carrier r.contained r.toBase (yoneda.map c)

end Dominates

/-! ### Boundedness along a dominating representative -/

section Bounded

/-- Boundedness of an object of a derived category is invariant under isomorphism. -/
theorem isBounded_of_iso {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {M N : DerivedCategory A} (h : DerivedCategoryB.IsBounded M) (e : M ≅ N) :
    DerivedCategoryB.IsBounded N :=
  ⟨let ⟨n₀, hn⟩ := h.1; ⟨n₀, fun n hn' => (hn n hn').of_iso
      ((DerivedCategory.homologyFunctor A n).mapIso e).symm⟩,
    let ⟨n₀, hn⟩ := h.2; ⟨n₀, fun n hn' => (hn n hn').of_iso
      ((DerivedCategory.homologyFunctor A n).mapIso e).symm⟩⟩

variable (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (hsm : Conservative.FlatOfSmoothInput B S hS)

include hex hsupp hempty in
/-- **Boundedness is invariant under faithfully flat pullback** of objects of `D_qc`: for `g`
flat and surjective and `M ∈ D_qc`, `Lg^*M` is bounded iff `M` is (GL26 Lemma 2.15 and
`Hⁿ(Lg^*M) ≅ g^*Hⁿ(M)`). -/
theorem isBounded_pull_iff_of_isFlat_of_isSurjective {Y Z : AlgebraicSpaces B S hS} (g : Y ⟶ Z)
    (hg : IsFlatHom g) (hs : IsSurjective B S hS g.hom) (M : D B S hS Z) (hM : Dqc Z M) :
    DerivedCategoryB.IsBounded ((pull g).obj M) ↔ DerivedCategoryB.IsBounded M := by
  have hzero : ∀ n, IsZero ((DerivedCategory.homologyFunctor _ n).obj ((pull g).obj M)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ n).obj M) := fun n =>
    ⟨fun h => Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective hex
        hsupp hempty g hg hs M n (hM n) h,
      fun h => ((modulePullback B S hS g).map_isZero h).of_iso
        (Conservative.homologyPullIsoOfIsFlat hex g hg n M)⟩
  simp only [DerivedCategoryB.IsBounded, DerivedCategoryB.IsBoundedBelow,
    DerivedCategoryB.IsBoundedAbove, hzero]

variable (h08F4 : Tag08F4Input B S hS)

include hex hsupp hempty hsm h08F4 in
/-- **Lemma 3.8, the step** (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`):
if the representative `r` dominates `x`, then for `E ∈ D_qc(X)`, `Lr^*E` is bounded iff `Lx^*E`
is. -/
theorem isBounded_pull_iff_of_dominates {X : AlgebraicSpaces B S hS} {r x : Representative X}
    (c : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1)
    (hc : X.1.map c.op x.value = r.value) (E : D B S hS X) (hE : Dqc X E) :
    DerivedCategoryB.IsBounded ((pull r.hom).obj E) ↔
      DerivedCategoryB.IsBounded ((pull x.hom).obj E) := by
  have e : (pull r.hom).obj E ≅ (pull (domHom c)).obj ((pull x.hom).obj E) :=
    eqToIso (by rw [hom_eq_of_dominates c hc]) ≪≫
        (BaseChange.pullComp B S hS (domHom c) x.hom).app E
  rw [show DerivedCategoryB.IsBounded ((pull r.hom).obj E) ↔
      DerivedCategoryB.IsBounded ((pull (domHom c)).obj ((pull x.hom).obj E)) from
    ⟨fun h => isBounded_of_iso h e, fun h => isBounded_of_iso h e.symm⟩]
  exact isBounded_pull_iff_of_isFlat_of_isSurjective hex hsupp hempty (domHom c)
    (isFlat_domHom hsm c) (isSurjective_domHom c) _ (h08F4 x.hom E hE)

end Bounded

/-! ### Lemma 3.8 -/

variable (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (hsm : Conservative.FlatOfSmoothInput B S hS) (h08F4 : Tag08F4Input B S hS)
  (h08H4 : PseudoCoherentPullbackInput B S hS) (h08JL : Tag08JLInput B S hS)

include h08F4 h08H4 h08JL in
/-- For `E` pseudo-coherent, `Lx^*E ∈ D^b_coh` iff `Lx^*E` is bounded: pseudo-coherence and
quasi-coherence of `Lx^*E` are automatic (Stacks 08H4, 08JL, 08F4). -/
theorem dbCoh_pull_iff_isBounded {X : AlgebraicSpaces B S hS} (x : Representative X)
    (E : D B S hS X) (hE : IsPseudoCoherent X E) :
    DbCoh x.space ((pull x.hom).obj E) ↔ DerivedCategoryB.IsBounded ((pull x.hom).obj E) :=
  ⟨fun h => h.1.1, fun h => ⟨⟨h, h08F4 x.hom E (h08JL X.1 X.2 E hE)⟩, h08H4 x.hom E hE⟩⟩

include hex hsupp hempty hsm h08F4 h08H4 h08JL in
/-- **Lemma 3.8** (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`): for
`p ∈ |X|` and `E` pseudo-coherent on `X`, the following are equivalent:
1. `Li^*E ∈ D^b_coh(k)` for some `i : Spec(k) ⟶ X` representing `p`;
2. `Lt^*E ∈ D^b_coh(L)` for every `t : Spec(L) ⟶ X` representing `p`. -/
theorem exists_dbCoh_pull_iff_forall_dbCoh_pull {X : AlgebraicSpaces B S hS} (p : Pts X) (E : D B S
    hS X)
    (hE : IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ t : Representative X, t.Represents p → DbCoh t.space ((pull t.hom).obj E) := by
  have hqc : Dqc X E := h08JL X.1 X.2 E hE
  constructor
  · rintro ⟨i, rfl, hi⟩ t ht
    obtain ⟨r, ⟨c, hc⟩, ⟨c', hc'⟩⟩ :=
      (FieldValuedPoint.class_eq_class_iff B S hS X.1 i t).1 ht.symm
    rw [dbCoh_pull_iff_isBounded h08F4 h08H4 h08JL t E hE,
      ← isBounded_pull_iff_of_dominates hex hsupp hempty hsm h08F4 c' hc' E hqc,
      isBounded_pull_iff_of_dominates hex hsupp hempty hsm h08F4 c hc E hqc,
      ← dbCoh_pull_iff_isBounded h08F4 h08H4 h08JL i E hE]
    exact hi
  · intro h
    obtain ⟨i, rfl⟩ := Quot.exists_rep p
    exact ⟨i, rfl, h i rfl⟩

end RelativeFM.Spaces.PerfectLocality
