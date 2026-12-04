/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.Mates
import SpacesVerified.Conservative
import SpacesVerified.Detecting
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.Supported

/-!
# GL26 Appendix A over algebraic spaces, unconditional: Lemmas A.2, A.3, A.7, A.8, A.9

Guisado Villalgordo–Lank (GL26), Appendix A.  The results of `Spaces/AppendixA/` use only tagged
inputs that are already proved in `SpacesVerified` (`Discharge.lean`, `LP26Inputs.lean`,
`Supported.lean`, `Detecting.lean`); here they are stated with those inputs filled in:

* **Lemma A.2** (`lem:support_for_pullback`): `pull_mem_dqc_supportedOn_preimage_of_isClosed`
  (general form, any subset: `pull_mem_dqc_supportedOn_preimage`);
* **Lemma A.3** (`lem:support_for_pushforward`): `push_mem_dqc_supportedOn`;
* **Lemma A.7** (`lem:pullback_compact_generator`) **for every quasi-affine `f`**:
  `isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional`, from
  `Spaces.AppendixA.isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative` and GL26
  Lemma 3.2 (`isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`,
  `SpacesVerified/Conservative.lean`);
* **Lemma A.8** (`lem:etale_nbhd_preferred_class`):
  `pec_of_isElementaryDistinguishedSquare_unconditional`;
* **Lemma A.9** (`lem:preferred_eq_class`): `pec_of_qcqs_unconditional`.

The triangulated-subcategory instances `(qcohDerived X).IsTriangulated` and
`(CohomologySupportedOn … T).IsTriangulated`, which the `Spaces` statements take as instance
arguments, are the local instances `isTriangulated_qcohDerived'`, `isTriangulated_support'`
(`SpacesVerified/Supported.lean`, Stacks 06UQ).  The statements are otherwise those of
`Spaces/AppendixA/`.

## Main results

* `pull_mem_dqc_supportedOn_preimage`: Supports along `Lf^*` (the general form of Lemma A.2, for any
  subset).
* `pull_mem_dqc_supportedOn_preimage_of_isClosed`: Lemma A.2 (`lem:support_for_pullback`).
* `push_mem_dqc_supportedOn`: Lemma A.3 (`lem:support_for_pushforward`).
* `isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional`: Lemma A.7
  (`lem:pullback_compact_generator`).
* `pec_of_isElementaryDistinguishedSquare_unconditional`: Lemma A.8
  (`lem:etale_nbhd_preferred_class`).
* `pec_of_qcqs_unconditional`: Lemma A.9 (`lem:preferred_eq_class`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.SpacesVerified

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard Space.smallEtaleRingedSite_hasSheafify

attribute [local instance] pointTopology

attribute [local instance] isTriangulated_qcohDerived' isTriangulated_support'

open RelativeFM.Spaces RelativeFM.Spaces.Supported RelativeFM.Spaces.LP26
  RelativeFM.Spaces.AppendixA

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Supports along `Lf^*`** (the general form of Lemma A.2, for any subset), unconditional: for
a morphism `f : Y ⟶ X` of algebraic spaces and any `Z ⊆ |X|`,
`Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f⁻¹(Z)}(Y)` (`Spaces.AppendixA.pull_mem_dqc_supportedOn_preimage` with
Stacks 08F4, 08GF proved). -/
theorem pull_mem_dqc_supportedOn_preimage {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : Set (points B S hS X.1)) (E : D B S hS X) (hE : Spaces.Dqc X E)
    (hEZ : CohomologySupportedOn B S hS X.1 X.2 Z E) :
    Spaces.Dqc Y ((pull f).obj E) ∧
      CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' Z) ((pull f).obj E) :=
  Spaces.AppendixA.pull_mem_dqc_supportedOn_preimage (tag08F4 B S hS) (pullbackSupport B S hS) f
    Z E hE hEZ

/-- **Lemma A.2** (`lem:support_for_pullback`), unconditional: for a morphism `f : Y ⟶ X` of
algebraic spaces and a closed subset `Z ⊆ |X|`, `Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f⁻¹(Z)}(Y)`.  The case
of `pull_mem_dqc_supportedOn_preimage`. -/
@[paper GL26 "lem:support_for_pullback"]
theorem pull_mem_dqc_supportedOn_preimage_of_isClosed {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : Set (points B S hS X.1)) (_hZ : IsClosed Z) (E : D B S hS X) (hE : Spaces.Dqc X E)
    (hEZ : CohomologySupportedOn B S hS X.1 X.2 Z E) :
    Spaces.Dqc Y ((pull f).obj E) ∧
      CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' Z) ((pull f).obj E) :=
  pull_mem_dqc_supportedOn_preimage f Z E hE hEZ

/-- **Lemma A.3** (`lem:support_for_pushforward`), unconditional: for a quasi-compact
quasi-separated morphism `f : Y ⟶ X` of algebraic spaces and a closed `Z ⊆ |X|`,
`Rf_*(D_{qc,f⁻¹(Z)}(Y)) ⊆ D_{qc,Z}(X)` (`Spaces.AppendixA.push_mem_dqc_supportedOn` with Stacks
08FA, 0AFJ proved). -/
@[paper GL26 "lem:support_for_pushforward"]
theorem push_mem_dqc_supportedOn {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (Z : Set (points B S hS X.1)) (hZ : IsClosed Z) (E : D B S hS Y) (hE : Spaces.Dqc Y E)
    (hEZ : CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' Z) E) :
    Spaces.Dqc X ((push f).obj E) ∧ CohomologySupportedOn B S hS X.1 X.2 Z ((push f).obj E) :=
  Spaces.AppendixA.push_mem_dqc_supportedOn (tag08FA B S hS) (tag0AFJ B S hS) f hfqc hfqs Z hZ E
    hE hEZ

/-- **Lemma A.7** (`lem:pullback_compact_generator`), unconditional, **for every quasi-affine
`f`**: for `f : Y ⟶ X` quasi-affine between quasi-compact quasi-separated algebraic spaces and
`W ⊆ |X|` closed with quasi-compact complement, if `G` is a compact generator of `D_{qc,W}(X)`
then `Lf^*G` is a compact generator of `D_{qc,f⁻¹(W)}(Y)`.
(`Spaces.AppendixA.isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative`, with
conservativity of `Rf_*` on `D_qc(Y)` from
GL26 Lemma 3.2, `isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`.) -/
@[paper GL26 "lem:pullback_compact_generator"]
theorem isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional (hZ :
    B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (f : Y ⟶ X) (hf : Statements.IsQuasiAffineHom f)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G) :
    IsCompactObject.{u} ((pullZ (tag08F4 B S hS) (pullbackSupport B S hS) f W).obj G) ∧
      IsPaperGenerator ((pullZ (tag08F4 B S hS) (pullbackSupport B S hS) f W).obj G) :=
  isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative (tag08FA B S hS) (tag08F4 B S hS)
      (tag0AFJ B S hS)
    (pullbackSupport B S hS) (tag073B B S hS) (tag073BTwo B S hS) (perfectPullback B S hS)
    (compactComplPreimage B S hS) (tag0AED B S hS) hZ hYqc hYqs hXqc hXqs f
    (fun E hE h => isZero_of_isZero_push_of_isQuasiAffineHom_unconditional hZ f hf hYqc hYqs hXqs E
        hE h) W hW hWc G hGc hGg

/-- **Lemma A.8** (`lem:etale_nbhd_preferred_class`), unconditional: for an elementary
distinguished square of quasi-compact quasi-separated algebraic spaces, if `U` and `Y` satisfy
P.E.C. then so does `X` (`Spaces.AppendixA.pec_of_isElementaryDistinguishedSquare`, the proof of
GL26, with its inputs
proved). -/
theorem pec_of_isElementaryDistinguishedSquare_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {X :
    AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor X.1} {fV : V ⟶ X.1}
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ Uo.toFunctor)
    (hVqc : IsQuasiCompactSpace B S hS V) (hVqs : IsAbsolutelyQuasiSeparated B S hS hZ V)
    (hU : PEC (edsOpenSpace hsq)) (hV : PEC (edsEtaleSpace hsq)) : PEC X :=
  pec_of_isElementaryDistinguishedSquare (tag08FA B S hS) (tag08F4 B S hS) (tag0AFJ B S hS)
    (pullbackSupport B S hS)
    (pullbackDisjoint B S hS) (etaleRestrictionSupport B S hS) (openImmersionCounit B S hS)
    (perfectPullback B S hS) (tag08F3 B S hS) (supportedDirectSums B S hS) (tag0AEC B S hS)
    (tag0AED B S hS) tag079Q tag0A8G rightAdjointCoproducts (quasiCompactSource B S hS)
    (compactComplPreimage B S hS) (tag08GGUnit B S hS) (tag08GGCounit B S hS) (tag073B B S hS)
    (tag073BTwo B S hS) (tag08FABound B S hS) (tag08FB B S hS) (tag08IR B S hS)
    (torIndependentOfFlat B S hS) (torIndependentSymm B S hS)
    (supportEmpty B S hS) (tag0GFD B S hS) (perfectBoundedAboveSupported B S hS)
    (openSubspaceQuasiCompact B S hS) hZ hsq hXqc hXqs hUqc hUqs hVqc hVqs hU hV

/-- **Lemma A.9** (`lem:preferred_eq_class`), unconditional: any quasi-compact quasi-separated
algebraic space satisfies P.E.C. (`Spaces.AppendixA.pec_of_qcqs`, the proof of GL26 by the
induction principle Stacks 09IT, with its inputs proved). -/
theorem pec_of_qcqs_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) : PEC X :=
  pec_of_qcqs (tag08FA B S hS) (tag08F4 B S hS) (tag0AFJ B S hS) (pullbackSupport B S hS)
    (pullbackDisjoint B S hS) (etaleRestrictionSupport B S hS) (openImmersionCounit B S hS)
    (perfectPullback B S hS) (tag08F3 B S hS) (supportedDirectSums B S hS) (tag0AEC B S hS)
    (tag0AED B S hS) tag079Q tag0A8G rightAdjointCoproducts (quasiCompactSource B S hS)
    (compactComplPreimage B S hS) (tag08GGUnit B S hS) (tag08GGCounit B S hS) (tag073B B S hS)
    (tag073BTwo B S hS) (tag08FABound B S hS) (tag08FB B S hS) (tag08IR B S hS)
    (torIndependentOfFlat B S hS) (torIndependentSymm B S hS)
    (supportEmpty B S hS) (tag0GFD B S hS) (perfectBoundedAboveSupported B S hS)
    (openSubspaceQuasiCompact B S hS) (edsOfComplSubset B S hS) (tag09IT B S hS)
    (rangeOpenSubspace B S hS) (unitLocusList B S hS) (koszulRestrict B S hS) (vanishesWhereUnit B S
      hS)
    (koszulCompact B S hS) (koszulQcoh B S hS) (koszulDetection B S hS)
    (perfectQcohSupported B S hS) hZ X hXqc hXqs

end RelativeFM.SpacesVerified
