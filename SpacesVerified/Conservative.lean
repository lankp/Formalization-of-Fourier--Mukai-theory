/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.Supported
import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Separated
import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageSpecFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackFlatExact
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackFlatReflection
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineCanonicalFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineComposition
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardAffineConservative
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothFlat

/-!
# Conservativity over algebraic spaces, unconditional: GL26 Lemmas 2.14, 2.15, 2.18, 3.2

Guisado Villalgordo–Lank (GL26).  The five tagged inputs of `Spaces/Conservative/Inputs.lean` are
proved here by the AxiomMath/Stacks declarations they name (commit `f56a316`), each applied to the
input's binders, so that it typechecks is the check that the input is AxiomMath's statement (up
to unfolding the abbreviations `QcohDerived` and `derivedModulePushforward`, which the input writes
out by their bodies):

| input | Stacks | proved by (`AlgebraicGeometry.Space.`) |
|---|---|---|
| `FlatPullbackExactInput` | 05VQ, 03LU | `preservesFiniteLimits_modulePullback_of_isFlat_hom` |
| `FlatPullbackSupportInput` | 07TZ (3), 03MK | `supportOfSheaf_modulePullback_eq_of_isFlat` |
| `FlatOfSmoothInput` | 04TA | `isFlat_of_isSmooth` |
| `QuasiAffineCompInput` | 03WN | `IsQuasiAffineHom.comp` |
| `AffinePushforwardConservativeInput` | (0E4R) |
`isZero_of_isZero_derivedModulePushforward_of_isAffineHom` |

Then the headline results of `Spaces/Conservative/` with every input proved:

* **Lemma 2.14** (`lem:faithfully_flat_is_conservative`):
  `isZero_of_isZero_pull_of_isFlat_of_isSurjective_unconditional`,
  `isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional`;
* **Lemma 2.15** (`lem:zero_object_via_covers`): `tfae_isZero_pull_unconditional`,
  `isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective_unconditional`;
* **Lemma 2.18** (`lem:quasi-affine_via_diagonal`):
  `isQuasiAffineHom_of_comp_of_diagonal_unconditional`;
* **Lemma 3.2** (`lem:quasi-affine_is_conservative`) **as stated in GL26**, for every
  quasi-affine morphism with `Y` quasi-compact quasi-separated and `X` quasi-separated:
  `isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`.  `Spaces/Conservative/QuasiAffine.lean`
  proves it only for a
  morphism given with a factorization; here the factorization is GL26's: the canonical
  factorization `Y ⟶ \underline{Spec}_X(f_*𝒪_Y) ⟶ X` of Stacks 081X (AxiomMath's
  `toDirectImageSpec`, `directImageSpec`), whose first map is an open immersion by Stacks 086S
  (`isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec`) and quasi-compact by Stacks 03KS
  (`isQuasiCompact_of_comp_of_isQuasiSeparated`, the second map being affine, hence separated,
  `isSeparated_of_isAffineHom`, 03KK), and whose second map is affine.  `f` is quasi-compact and
  quasi-separated by Stacks 073B (`tag073B`, `tag073BTwo`).

Lemma 3.2: the quasi-compactness of `X` is not a hypothesis (recorded at
`Spaces.Conservative.QuasiAffinePushConservativeStatement`); the statement is otherwise GL26's.

Non-vacuity: `isZero_of_isZero_push_of_isQuasiAffineHom_nonVacuity` (the identity of an affine
space, which is
quasi-compact and quasi-separated), `nonVacuity_faithfullyFlat_unconditional`.

## Main results

* `flatPullbackExact`: Stacks 05VQ, 03LU.
* `flatPullbackSupport`: Stacks 07TZ (3), 03MK.
* `flatOfSmooth`: Stacks 04TA.
* `affinePushforwardConservative`: The derived direct image along an affine morphism is conservative
  on `D_QCoh` (GL26 cites Stacks 0E4R).
* `isZero_of_isZero_pull_of_isFlat_of_isSurjective_unconditional`: Lemma 2.14
  (`lem:faithfully_flat_is_conservative`).
* `isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional`: Lemma 2.14
  (`lem:faithfully_flat_is_conservative`).
* `isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective_unconditional`: Lemma 2.15,
  last clause (`lem:zero_object_via_covers`).
* `tfae_isZero_pull_unconditional`: Lemma 2.15 (`lem:zero_object_via_covers`).
* `isQuasiAffineHom_of_comp_of_diagonal_unconditional`: Lemma 2.18
  (`lem:quasi-affine_via_diagonal`).
* `isZero_of_isZero_push_of_factorization_unconditional`: Lemma 3.2 for a given factorization.
* `isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`: Lemma 3.2
  (`lem:quasi-affine_is_conservative`).
* `nonVacuity_faithfullyFlat_unconditional`: Non-vacuity of Lemmas 2.14 and 2.15.
* `isZero_of_isZero_push_of_isQuasiAffineHom_nonVacuity`: Non-vacuity of Lemma 3.2.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `Spaces/Conservative/Inputs.lean` -/

/-- **Stacks 05VQ, 03LU**, proved: the inverse image of modules along a flat morphism of
algebraic spaces is left exact. -/
theorem flatPullbackExact : Conservative.FlatPullbackExactInput B S hS := fun g hg =>
  AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g hg

/-- **Stacks 07TZ (3), 03MK**, proved: `Supp(g^*F) = |g|⁻¹ Supp(F)` for `g` flat and `F`
quasi-coherent. -/
theorem flatPullbackSupport : Conservative.FlatPullbackSupportInput B S hS := fun g hg F hqc =>
  AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat B S hS g hg F hqc

/-- **Stacks 04TA**, proved: a smooth morphism of algebraic spaces is flat. -/
theorem flatOfSmooth : Conservative.FlatOfSmoothInput B S hS := fun f hf =>
  AlgebraicGeometry.Space.isFlat_of_isSmooth B S hS f hf

/-- **The derived direct image along an affine morphism is conservative on `D_QCoh`** (GL26 cites
Stacks 0E4R), proved. -/
theorem affinePushforwardConservative :
    Conservative.AffinePushforwardConservativeInput B S hS := fun g hg E hE h =>
  AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom B S hS g hg E
    hE h

variable {B S hS}

/-! ### Lemmas 2.14 and 2.15 -/

/-- **Lemma 2.14** (`lem:faithfully_flat_is_conservative`), unconditional: for `f : Y ⟶ X`
flat and surjective and `E ∈ D_qc(X)`, `Lf^*E ≅ 0` implies `E ≅ 0`
(`Spaces.Conservative.isZero_of_isZero_pull_of_isFlat_of_isSurjective` with its inputs proved). -/
@[paper GL26 "lem:faithfully_flat_is_conservative" "zero-object form"]
theorem isZero_of_isZero_pull_of_isFlat_of_isSurjective_unconditional {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X)
    (hf : Statements.IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X)
    (hE : Spaces.Dqc X E) (h : IsZero ((pull f).obj E)) : IsZero E :=
  Conservative.isZero_of_isZero_pull_of_isFlat_of_isSurjective (flatPullbackExact B S hS)
      (flatPullbackSupport B S hS)
    (supportEmpty B S hS) f hf hs E hE h

/-- **Lemma 2.14** (`lem:faithfully_flat_is_conservative`), as reflection of isomorphisms,
unconditional (`Spaces.Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective` with its
inputs proved). -/
@[paper GL26 "lem:faithfully_flat_is_conservative"]
theorem isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional {X Y : AlgebraicSpaces B S
    hS} (f : Y ⟶ X)
    (hf : Statements.IsFlatHom f) (hs : IsSurjective B S hS f.hom) {E F : D B S hS X}
    (φ : E ⟶ F) (hE : Spaces.Dqc X E) (hF : Spaces.Dqc X F) (h : IsIso ((pull f).map φ)) :
    IsIso φ :=
  Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective (flatPullbackExact B S hS)
      (flatPullbackSupport B S hS)
    (supportEmpty B S hS) (tag06UQ B S hS) f hf hs φ hE hF h

/-- **Lemma 2.15, last clause** (`lem:zero_object_via_covers`), unconditional: for `f` flat and
surjective and `Hʲ(E)` quasi-coherent, `Hʲ(Lf^*E) ≅ 0` implies `Hʲ(E) ≅ 0`
(`Spaces.Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective` with its
inputs proved). -/
@[paper GL26 "lem:zero_object_via_covers" "(last claim)"]
theorem isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective_unconditional {X Y :
    AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : Statements.IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (j : ℤ)
    (hE : qcoh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E))
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
      ((pull f).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E) :=
  Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective (flatPullbackExact
      B S hS) (flatPullbackSupport B S hS)
    (supportEmpty B S hS) f hf hs E j hE h

/-- **Lemma 2.15** (`lem:zero_object_via_covers`), unconditional: for `E ∈ D_qc(X)`, `E ≅ 0`
iff `Lf^*E ≅ 0` for every flat `f`, iff for some smooth surjective `f`, iff for some flat
surjective `f` (`Spaces.Conservative.tfae_isZero_pull` with its inputs proved). -/
@[paper GL26 "lem:zero_object_via_covers" "(1)-(4)"]
theorem tfae_isZero_pull_unconditional {X : AlgebraicSpaces B S hS} (E : D B S hS X)
    (hE : Spaces.Dqc X E) :
    List.TFAE
      [IsZero E,
        ∀ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X), Statements.IsFlatHom f →
          IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          IsSmooth B S hS f.hom ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          Statements.IsFlatHom f ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E)] :=
  Conservative.tfae_isZero_pull (flatPullbackExact B S hS) (flatPullbackSupport B S hS)
    (supportEmpty B S hS) (flatOfSmooth B S hS) E hE

/-! ### Lemma 2.18 -/

/-- **Lemma 2.18** (`lem:quasi-affine_via_diagonal`), unconditional: if `g ≫ f = h` with `h`
and `Δ_f` quasi-affine then `g` is quasi-affine
(`Spaces.Conservative.isQuasiAffineHom_of_comp_of_diagonal` with Stacks
03WN proved). -/
@[paper GL26 "lem:quasi-affine_via_diagonal"]
theorem isQuasiAffineHom_of_comp_of_diagonal_unconditional {X Y Z : AlgebraicSpaces B S hS} (g : Z ⟶
    Y) (h : Z ⟶ X)
    (f : Y ⟶ X) (w : g ≫ f = h) (hh : Statements.IsQuasiAffineHom h)
    (hΔ : Statements.IsQuasiAffineHom (pullback.diagonal f)) :
    Statements.IsQuasiAffineHom g :=
  Conservative.isQuasiAffineHom_of_comp_of_diagonal (Spaces.Conservative.quasiAffineComp) g h f w hh
      hΔ

/-! ### Lemma 3.2 -/

/-- **Lemma 3.2 for a given factorization**, unconditional: `f = j ≫ p` with `j` a quasi-compact
open immersion and `p` affine (`Spaces.Conservative.isZero_of_isZero_push_of_factorization` with its
inputs
proved). -/
theorem isZero_of_isZero_push_of_factorization_unconditional {Y P X : AlgebraicSpaces B S hS}
    (j : Y ⟶ P) (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom) (E : D B S hS Y)
    (hE : Spaces.Dqc Y E) (h : IsZero ((push (j ≫ p)).obj E)) : IsZero E :=
  Conservative.isZero_of_isZero_push_of_factorization (tag08FA B S hS) (openImmersionCounit B S hS)
    (affinePushforwardConservative B S hS) j p hj hjqc hp E hE h

/-- **Lemma 3.2** (`lem:quasi-affine_is_conservative`): let `f : Y ⟶ X` be a quasi-affine
morphism of algebraic spaces with `Y` quasi-compact quasi-separated and `X` quasi-separated.  Then
`Rf_*` is conservative on
`D_qc(Y)`: for `E ∈ D_qc(Y)`, `Rf_*E ≅ 0` implies `E ≅ 0`.

GL26's proof: the canonical factorization `Y ⟶ \underline{Spec}_X(f_*𝒪_Y) ⟶ X` (Stacks 081X),
whose first map is an open immersion (Stacks 086S) and quasi-compact (Stacks 03KS), and whose
second map is affine; then `isZero_of_isZero_push_of_factorization_unconditional`. -/
@[paper GL26 "lem:quasi-affine_is_conservative"]
theorem isZero_of_isZero_push_of_isQuasiAffineHom_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : Statements.IsQuasiAffineHom f)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (E : D B S hS Y) (hE : Spaces.Dqc Y E)
    (h : IsZero ((push f).obj E)) : IsZero E := by
  have hfqc : IsQuasiCompact B S hS f.hom := tag073B B S hS hZ X.2 hXqs hYqc f.hom
  have hfqs : IsQuasiSeparated B S hS f.hom := tag073BTwo B S hS hZ Y.2 hYqs f.hom
  -- the canonical factorization of Stacks 081X
  let P := directImageSpec B S hS f hfqc hfqs
  let j : Y ⟶ P.obj.left := (toDirectImageSpec B S hS f hfqc hfqs).left
  have hw : j ≫ P.obj.hom = f := Over.w (toDirectImageSpec B S hS f hfqc hfqs)
  have hp : IsAffineHom B S hS P.obj.hom.hom := P.property
  -- Stacks 086S
  have hj : IsOpenImmersion B S hS j.hom :=
    (isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec B S hS f hfqc hfqs).1 hf
  -- Stacks 03KS, the affine `p` being separated
  have hpqs : IsQuasiSeparated B S hS P.obj.hom.hom :=
    isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isAffineHom B S hS P.obj.hom.hom P.obj.left.2 X.2 hp)
  have hcomp : IsQuasiCompact B S hS (j.hom ≫ P.obj.hom.hom) := by
    change IsQuasiCompact B S hS (j ≫ P.obj.hom).hom
    rw [hw]
    exact hfqc
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_comp_of_isQuasiSeparated B S hS j.hom P.obj.hom.hom Y.2 X.2 hcomp hpqs
  have h' : IsZero ((push (j ≫ P.obj.hom)).obj E) := by
    rw [hw]
    exact h
  exact isZero_of_isZero_push_of_factorization_unconditional j P.obj.hom hj hjqc hp E hE h'

/-! ### Non-vacuity -/

variable (B S hS) in
/-- **Non-vacuity of Lemmas 2.14 and 2.15**, unconditional: `𝟙 X` is flat and surjective, and
`D_qc(X)` contains `0` (`Spaces.Conservative.nonVacuity_faithfullyFlat` with 04TA proved). -/
theorem nonVacuity_faithfullyFlat_unconditional (X : AlgebraicSpaces B S hS) :
    Statements.IsFlatHom (𝟙 X) ∧ IsSurjective B S hS (𝟙 X : X ⟶ X).hom ∧
      Spaces.Dqc X (0 : D B S hS X) :=
  Conservative.nonVacuity_faithfullyFlat (flatOfSmooth B S hS) X

/-- **Non-vacuity of Lemma 3.2**, unconditional: for an affine object `T₀` of the site, the
represented algebraic space is quasi-compact and quasi-separated, its identity is quasi-affine,
and `D_qc` contains `0`; so `isZero_of_isZero_push_of_isQuasiAffineHom_unconditional` applies to
`𝟙`. -/
theorem isZero_of_isZero_push_of_isQuasiAffineHom_nonVacuity (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    Statements.IsQuasiAffineHom (𝟙 (Supported.representedSpace T₀)) ∧
      IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS (containsTerminal B) (Supported.representedSpace T₀).1 ∧
      Spaces.Dqc (Supported.representedSpace T₀) (0 : D B S hS (Supported.representedSpace T₀)) :=
  have h := Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS)
    (containsTerminal B) T₀ hT₀
  ⟨Statements.isQuasiAffineHom_id _, h.1, h.2.1, Dqc_of_isZero (isZero_zero _)⟩

end RelativeFM.SpacesVerified
