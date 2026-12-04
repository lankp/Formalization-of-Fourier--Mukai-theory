/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Points.Residual
import Spaces.Conservative.Flat
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Cancellation

/-!
# GL26 Lemma 2.9: derived fibres and support (independence of the representative)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.2
(`sec:preliminaries_stacks_support`):

* **Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`): let `X` be a
  Noetherian algebraic space and `E ∈ D_qc(X)` with coherent cohomology.  Then `Supp(E)` is the
  set of `p ∈ |X|` with `Li^*E ≇ 0` for a representative `i` of `p`; "in fact, this is
  independent of the representative".

**What is proved** is the last clause, the independence of the representative, and for every
`E ∈ D_qc(X)` on every algebraic space (`isZero_pull_iff_of_point_eq`): if `x` and `y` represent the
same point, `Lx^*E ≅ 0` iff `Ly^*E ≅ 0`.  Hence the set of `p` with `Li^*E ≇ 0` for *some*
representative `i` of `p` is the set of `p` with `Li^*E ≇ 0` for *every* representative
(`derivedFibreSupport_eq`), the set GL26's statement refers to.

**The equality** `Supp(E) = {p : Li^*E ≇ 0}` itself is stated here
(`SuppEqDerivedFibreSupportStatement`) and proved, by GL26's argument on an affine étale chart, in
`SpacesVerified` (`supp_eq_derivedFibreSupport_unconditional`): GL26's proof uses
Iyengar–Lipman–Neeman, Lemma A.1 (on
a Noetherian ring, a prime lies in the support of a complex with finitely generated cohomology iff
the derived fibre there is nonzero), which is formalized in `Spaces/Points/DerivedNakayama.lean`
(`isZero_extendScalars_residueField_iff`); AxiomMath has the derived Nakayama lemma only for
pseudo-coherent complexes (Stacks 068U, 068V), and GL26's `E` is not assumed bounded above.

## Proof of the independence (GL26's argument)

If `x : Spec k ⟶ X` and `y : Spec l ⟶ X` represent the same point, they have a common extension
`r : Spec K ⟶ X`, `r = a ≫ x = b ≫ y` (Stacks 03BU, AxiomMath's `class_eq_class_iff`).  Then
`Lr^*E ≅ La^*(Lx^*E)` (Stacks 0D6D), and `a : Spec K ⟶ Spec k` is flat (Mathlib: every morphism to
the spectrum of a field is flat) and surjective (`Spec k` has one point), so `La^*` is conservative
on `D_qc(Spec k)` (**GL26 Lemma 2.14**,
`Conservative.isZero_of_isZero_pull_of_isFlat_of_isSurjective`, already proved over algebraic
spaces), and `Lx^*E ∈ D_qc` (Stacks 08F4).  So `Lx^*E ≅ 0` iff `Lr^*E ≅ 0` iff `Ly^*E ≅ 0`.  GL26
argues the same way, citing its Lemma 2.15 (`lem:zero_object_via_covers`).

## Rendering

* `Supp(E)` is `Spaces.supp X E` (`Spaces/Categories.lean`); representatives, `|X|` and
  "Noetherian" are those of `Spaces/Statements/Notions.lean`; `Li^*` is `Spaces.pull`.
* "Coherent cohomology" is: every `Hʲ(E)` is coherent (`Spaces.coh`).

## Assumptions

`Conservative.FlatPullbackExactInput`, `Conservative.FlatPullbackSupportInput`,
`LP26.SupportEmptyInput` (through Lemma 2.14) and `Spaces.Tag08F4Input`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Points

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Morphisms of field spectra -/

section FieldMaps

variable {X : AlgebraicSpaces B S hS}

/-- A morphism `a : r ⟶ x` of the site between the field spectra of two representatives, as a
morphism of algebraic spaces `Spec K ⟶ Spec k`. -/
abbrev siteMap {x r : Representative X} (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) :
    r.space ⟶ x.space :=
  ObjectProperty.homMk (yoneda.map a)

/-- If `r` dominates `x` along `a`, then `r = a ≫ x` as morphisms of algebraic spaces. -/
theorem hom_eq_siteMap_comp {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1)
    (ha : X.1.map a.op x.value = r.value) : r.hom = siteMap a ≫ x.hom := by
  apply ObjectProperty.hom_ext
  change yonedaEquiv.symm r.value = yoneda.map a ≫ yonedaEquiv.symm x.value
  rw [← ha]
  exact (yonedaEquiv_symm_map a.op x.value)

/-- A morphism between spectra of fields is flat. -/
theorem isFlatHom_siteMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) : IsFlatHom (siteMap a) :=
  holdsOnEveryEtaleChart_yoneda_map B S hS AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget a
    (inferInstanceAs (Flat (_ : Spec (.of r.carrier) ⟶ Spec (.of x.carrier))))

/-- A morphism between spectra of fields is surjective. -/
theorem isSurjective_siteMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) :
    IsSurjective B S hS (siteMap a).hom :=
  ptsMap_fieldSpace_surjective (hk := x.contained) (σ := x.toBase) (siteMap a)

end FieldMaps

/-! ### Independence of the representative -/

section Independence

variable (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS) (h08F4 : Tag08F4Input B S hS)

include hex hsupp hempty h08F4 in
/-- If `r` dominates `x`, then `Lx^*E ≅ 0` iff `Lr^*E ≅ 0`, for `E ∈ D_qc(X)`. -/
theorem isZero_pull_iff_of_dominates {X : AlgebraicSpaces B S hS} (E : D B S hS X)
    (hE : Dqc X E) {x r : Representative X}
    (h : FieldValuedPoint.Dominates B S hS X.1 r x) :
    IsZero ((pull x.hom).obj E) ↔ IsZero ((pull r.hom).obj E) := by
  obtain ⟨a, ha⟩ := h
  have e : (pull r.hom).obj E ≅ (pull (siteMap a)).obj ((pull x.hom).obj E) := by
    rw [hom_eq_siteMap_comp a ha]
    exact ((smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS (siteMap a) x.hom).app E).symm
  constructor
  · intro hx
    exact (isZero_pull_obj (siteMap a) hx).of_iso e
  · intro hr
    exact Conservative.isZero_of_isZero_pull_of_isFlat_of_isSurjective hex hsupp hempty (siteMap a)
        (isFlatHom_siteMap a)
      (isSurjective_siteMap a) _ (h08F4 x.hom E hE) (hr.of_iso e.symm)

include hex hsupp hempty h08F4 in
/-- **Lemma 2.9, independence of the representative**
(`lem:support_is_cohomological_for_finite_type_cohomology`, last clause): if `x` and `y`
represent the same point of `|X|`, then `Lx^*E ≅ 0` iff `Ly^*E ≅ 0`, for every `E ∈ D_qc(X)`.
GL26 states it for `X` Noetherian and `E` with coherent cohomology; neither is needed. -/
theorem isZero_pull_iff_of_point_eq {X : AlgebraicSpaces B S hS} (E : D B S hS X) (hE : Dqc X E)
    {x y : Representative X} (hxy : x.point = y.point) :
    IsZero ((pull x.hom).obj E) ↔ IsZero ((pull y.hom).obj E) := by
  obtain ⟨r, hrx, hry⟩ := (FieldValuedPoint.class_eq_class_iff B S hS X.1 x y).1 hxy
  exact (isZero_pull_iff_of_dominates hex hsupp hempty h08F4 E hE hrx).trans
    (isZero_pull_iff_of_dominates hex hsupp hempty h08F4 E hE hry).symm

/-! ### The derived-fibre support -/

/-- The points `p ∈ |X|` with `Li^*E ≇ 0` for some representative `i` of `p`. -/
def derivedFibreSupport (X : AlgebraicSpaces B S hS) (E : D B S hS X) : Set (Pts X) :=
  {p | ∃ x : Representative X, x.Represents p ∧ ¬ IsZero ((pull x.hom).obj E)}

/-- Every point of `|X|` has a representative. -/
theorem exists_represents {X : AlgebraicSpaces B S hS} (p : Pts X) :
    ∃ x : Representative X, x.Represents p :=
  Quot.exists_rep p

include hex hsupp hempty h08F4 in
/-- For `E ∈ D_qc(X)`, "`Li^*E ≇ 0` for some representative" and "for every representative" of `p`
agree (from `isZero_pull_iff_of_point_eq`). -/
theorem derivedFibreSupport_eq {X : AlgebraicSpaces B S hS} (E : D B S hS X) (hE : Dqc X E) :
    derivedFibreSupport X E =
      {p | ∀ x : Representative X, x.Represents p → ¬ IsZero ((pull x.hom).obj E)} := by
  ext p
  constructor
  · rintro ⟨x, hx, hne⟩ y hy hz
    exact hne ((isZero_pull_iff_of_point_eq hex hsupp hempty h08F4 E hE (hx.trans hy.symm)).2 hz)
  · intro h
    obtain ⟨x, hx⟩ := exists_represents p
    exact ⟨x, hx, h x hx⟩

end Independence

/-- **Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`), the statement (proved
in `SpacesVerified`, `supp_eq_derivedFibreSupport_unconditional`; module docstring): for a
Noetherian algebraic space
`X` and `E ∈ D_qc(X)` all of whose cohomology sheaves are coherent, `Supp(E)` is the set of points
`p` with `Li^*E ≇ 0` for a representative `i` of `p`. The independence of the representative is
`isZero_pull_iff_of_point_eq` / `derivedFibreSupport_eq`. -/
def SuppEqDerivedFibreSupportStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS), IsNoetherianSpace hZ X →
    ∀ E : D B S hS X, Dqc X E →
      (∀ j : ℤ,
        coh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E)) →
      supp X E = derivedFibreSupport X E

end RelativeFM.Spaces.Points
