/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.RelPerfect.Locality
import Spaces.Conservative.NonVacuity
import Spaces.NonVacuity

/-!
# Non-vacuity of the hypotheses of `Spaces/RelPerfect/`

CLAUDE.md, verification step 5: the hypothesis-carrying notions of GL26 §4
(`sec:relative_perfect`) as rendered in `Spaces/RelPerfect/` are satisfiable.  On the affine
(quasi-compact, quasi-separated) space `X = h_{T₀}` of an affine object `T₀` of the site, with
`f = 𝟙 X`:

* `𝟙 X` is quasi-compact, quasi-separated, flat, étale, surjective, an open immersion and affine,
  and the square of identities is cartesian;
* `E = 0` is `𝟙`-perfect (`Spaces.isRelativelyPerfect_of_isZero`), and so is the nonzero object
  `E = 𝒪_X` when `𝒪_X ∈ D_qc(X)` (`isRelativelyPerfect_id_unitD`), so `IsRelativelyPerfect` is
  not only satisfied by zero objects;
* `PushReflectsBounded (𝟙 X ≫ 𝟙 X)` holds (`pushReflectsBounded_comp_of_factorization`), so the
  predicate is inhabited, and the factorization hypotheses of
  `pushReflectsBounded_comp_of_factorization` and `isRelativelyPerfect_pull_of_factorization` hold
  for `j = p = 𝟙 X`;
* `T₀` is a quasi-compact quasi-separated scheme of the site (`isQcqsScheme_of_isAffine`), and the
  conditions `FlatLocallyRelativelyPerfect`, `EtaleLocallyRelativelyPerfect` hold for `E = 0`;
* `X` is separated (`AffineSeparatedInput`), so
  `isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated` applies; in particular the
  hypothesis `haffu` of `isRelativelyPerfect_iff_etaleLocally_of_affine_charts` and `hrefl` of
  `isRelativelyPerfect_iff_etaleLocally_of_pushReflectsBounded` are satisfiable (every morphism from
  an affine scheme to `X` is affine, Stacks 08GB (4)).

So Lemmas 4.3, 4.4 (factorized), Propositions 4.5, 4.6, Corollary 4.7 and Theorem 4.8 apply
(`nonVacuity_section_4`).  Inputs used beyond those of the statements:
`AffineSeparatedInput`; an AxiomMath theorem.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space ZeroObject

namespace RelativeFM.Spaces.RelPerfect

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`𝒪_X` is `𝟙_X`-perfect** (when `𝒪_X[0] ∈ D_qc(X)`): `𝒪_X ⊗^L L𝟙^*A ≅ L𝟙^*A ≅ A`.  A nonzero
relatively perfect object (on a nonzero space). -/
theorem isRelativelyPerfect_id_unitD (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
    (X : AlgebraicSpaces B S hS) : IsRelativelyPerfect (𝟙 X) (BoxGeneration.unitD X) :=
  ⟨(QuasiPerfect.structureSheafQc hO X).property, fun A hA =>
    Perfectness.dbqc_of_iso
      ((((BaseChange.pullPseudofunctor B S hS).pullId X).app A).symm ≪≫
        (BoxGeneration.leftUnitIso ((pull (𝟙 X)).obj A)).symm) hA⟩

/-- The identity of an algebraic space is quasi-compact, quasi-separated, étale, flat, surjective,
an open immersion and affine. -/
theorem id_properties (X : AlgebraicSpaces B S hS) :
    IsQuasiCompact B S hS (𝟙 X : X ⟶ X).hom ∧ IsQuasiSeparated B S hS (𝟙 X : X ⟶ X).hom ∧
      IsEtale B S hS (𝟙 X : X ⟶ X).hom ∧ IsFlatHom (𝟙 X) ∧
      IsSurjective B S hS (𝟙 X : X ⟶ X).hom ∧ IsOpenImmersion B S hS (𝟙 X : X ⟶ X).hom ∧
      IsAffineHom B S hS (𝟙 X : X ⟶ X).hom := by
  obtain ⟨hoi, hqc, haff, -⟩ := Conservative.nonVacuity_isZero_of_isZero_push_of_factorization X
  have hét : IsEtale B S hS (𝟙 X : X ⟶ X).hom := isEtale_id B S hS X.1
  exact ⟨hqc, LP26.isQuasiSeparated_of_isOpenImmersion (𝟙 X) hoi, hét,
    isFlat_of_isEtale B S hS hét, Conservative.isSurjective_id X, hoi, haff⟩

variable (h06UQ : Tag06UQInput B S hS) (h08F4 : Tag08F4Input B S hS)
  (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS)
  (hle : AffinePushIsLEInput B S hS) (htr : QuasiPerfect.QcohTruncLEInput B S hS)
  (haff : Conservative.AffinePushforwardConservativeInput B S hS)
  (hcounit : LP26.OpenImmersionCounitInput B S hS)
  (hF : BaseChange.FlatBaseChangeInput B S hS) (hIN : BaseChange.Tag08INInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (haffqs : Supported.AffineQuasiSeparatedInput B S hS)
  (h08GB : Tag08GBFourInput B S hS) (hsep : AffineSeparatedInput B S hS)

include h06UQ h08F4 h08F5 h08FA h08FAb hle htr haff hcounit hF hIN hex hsupp hempty h073B
  h073B2 hsrc haffqs h08GB hsep in
/-- **Non-vacuity of GL26 §4 as rendered in `Spaces/RelPerfect/`**: on the affine space `X = h_{T₀}`
with `f = 𝟙 X` and `E = 0`, every hypothesis of `dbqc_push_of_isQuasiCompact_of_isQuasiSeparated`,
`pushReflectsBounded_comp_of_factorization`, `isRelativelyPerfect_pull_of_factorization`,
`isRelativelyPerfect_of_pull_of_isPullback`, `isRelativelyPerfect_of_flatLocally` and
`isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated` holds, and their conclusions follow.
-/
theorem nonVacuity_section_4 (hZ : B.Contains (⊤_ Scheme.{u})) (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (yonedaSpace B S hS T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (yonedaSpace B S hS T₀).1 ∧ IsQcqsScheme T₀ ∧
      -- Lemma 4.3
      Dbqc (yonedaSpace B S hS T₀) ((push (𝟙 (yonedaSpace B S hS T₀))).obj 0) ∧
      -- Lemma 4.4 for `j = p = 𝟙`
      PushReflectsBounded (𝟙 (yonedaSpace B S hS T₀) ≫ 𝟙 (yonedaSpace B S hS T₀)) ∧
      -- Proposition 4.5 for `s = 𝟙 ≫ 𝟙` and the square of projections
      IsRelativelyPerfect
        (pullback.snd (𝟙 (yonedaSpace B S hS T₀))
          (𝟙 (yonedaSpace B S hS T₀) ≫ 𝟙 (yonedaSpace B S hS T₀)))
        ((pull (pullback.fst (𝟙 (yonedaSpace B S hS T₀))
          (𝟙 (yonedaSpace B S hS T₀) ≫ 𝟙 (yonedaSpace B S hS T₀)))).obj 0) ∧
      -- Proposition 4.6, Corollary 4.7
      IsRelativelyPerfect (𝟙 (yonedaSpace B S hS T₀)) (0 : D B S hS (yonedaSpace B S hS T₀)) ∧
      FlatLocallyRelativelyPerfect (𝟙 (yonedaSpace B S hS T₀))
        (0 : D B S hS (yonedaSpace B S hS T₀)) ∧
      -- Theorem 4.8
      (IsRelativelyPerfect (𝟙 (yonedaSpace B S hS T₀)) (0 : D B S hS (yonedaSpace B S hS T₀)) ↔
        EtaleLocallyRelativelyPerfect (𝟙 (yonedaSpace B S hS T₀))
          (0 : D B S hS (yonedaSpace B S hS T₀))) := by
  set X := yonedaSpace B S hS T₀ with hX
  have hXqc : IsQuasiCompactSpace B S hS X.1 :=
    isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hT₀).1
  have hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1 := haffqs hZ T₀ hT₀
  obtain ⟨hqc, hqs, hét, hfl, hsurj, hoi, hafi⟩ := id_properties X
  have h0 : IsRelativelyPerfect (𝟙 X) (0 : D B S hS X) :=
    isRelativelyPerfect_of_isZero _ (isZero_zero _)
  have hD0 : Dqc X (0 : D B S hS X) := Dqc_of_isZero (isZero_zero _)
  have hcomp : (𝟙 X ≫ 𝟙 X) = 𝟙 X := Category.id_comp _
  have hflat : FlatLocallyRelativelyPerfect (𝟙 X) (0 : D B S hS X) :=
    fun U V p q g _ _ _ _ _ _ _ =>
      isRelativelyPerfect_of_isZero g (isZero_pull_obj q (isZero_zero _))
  refine ⟨hXqc, hXqs, isQcqsScheme_of_isAffine hT₀,
    dbqc_push_of_isQuasiCompact_of_isQuasiSeparated h08FA h08FAb (𝟙 X) hqc hqs hXqc (Dbqc_of_isZero
        (isZero_zero _)),
    pushReflectsBounded_comp_of_factorization h06UQ h08F4 h08FA htr hle haff hcounit (𝟙 X) (𝟙 X) hoi
        hqc
      hafi,
    isRelativelyPerfect_pull_of_factorization h08F4 h08F5 h08FA h08FAb hF hIN h06UQ htr hle haff
        hcounit
      (𝟙 X) (𝟙 X) (𝟙 X) hoi hqc hafi (IsPullback.of_hasPullback _ _) (hcomp ▸ hqc)
      (hcomp ▸ hqs) hXqc (hcomp ▸ hfl) h0,
    isRelativelyPerfect_of_pull_of_isPullback h08F4 h08F5 hex hsupp hempty (𝟙 X) (𝟙 X)
        (IsPullback.of_hasPullback _ _) hfl
      hsurj hD0 (isRelativelyPerfect_of_isZero _ (isZero_pull_obj _ (isZero_zero _))),
    hflat, ?_⟩
  -- Theorem 4.8: the affine `X` is separated
  exact isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated hZ h08F4 h08F5 hex hsupp
      hempty h073B h08FA h08FAb hF
    hIN h073B2 haffqs h06UQ htr hle haff h08GB hsrc (𝟙 X) hXqc
    (hsep hZ ⟨T₀, hT₀, ⟨Iso.refl _⟩⟩) hqc hD0

end RelativeFM.Spaces.RelPerfect
