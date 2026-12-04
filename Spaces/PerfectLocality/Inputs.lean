/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Conservative.Flat
import Spaces.BaseChange.PullPush

/-!
# Tagged AxiomMath inputs for GL26 §3: locality of perfectness and pseudo-coherence

The AxiomMath/Stacks theorems that `Spaces/PerfectLocality/` (GL26 Lemmas 3.5
`lem:perf_pullback_characterize`, 3.7 `lem:pseudocoherence_affine_faithfully_flat_cover`, 3.8
`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class` and 3.9
`lem:pullback_is_perfect_iff_closed_pt`) use.  Each is a `Prop` whose statement is AxiomMath's
verbatim, with the conventions of `Spaces/AxiomMathInputs.lean` (CLAUDE.md rule 2,
`results/STACKS_POLICY.md`): the AxiomMath modules below are theorem modules outside
`scripts/axiommath/spaces-imports.txt`, and `SpacesVerified` discharges each input by the
AxiomMath declaration named in its docstring.

* `PerfectEtaleCoveringInput` — Stacks: 08G5, 04LX (GL26's citation); AxiomMath declaration:
  `AlgebraicGeometry.Space.isPerfect_of_isEtaleCovering`; AxiomMath file:
  `Spaces/Perfect/PerfectEtaleLocalSliceRestriction.lean`
* `PseudoCoherentPullbackInput` — Stacks: 08H4 (for spaces); AxiomMath declaration:
  `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback`; AxiomMath file:
  `Spaces/PseudoCoherent/DerivedPullback.lean`
* `Tag0DL1Input` — Stacks: 0DL1; AxiomMath declaration:
  `AlgebraicGeometry.Space.isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering`;
  AxiomMath file: `Spaces/PseudoCoherent/FpqcDescent.lean`
* `FpqcOfFlatSurjectiveInput` — Stacks: 03MQ; AxiomMath declaration:
  `AlgebraicGeometry.Space.isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective`; AxiomMath
  file: `Spaces/FlatSurjectiveMonomorphism.lean`
* `Tag08JLInput` — Stacks: 08JL; AxiomMath declaration:
  `AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent_unconditional`; AxiomMath file:
  `Spaces/PseudoCoherentCohomologyUnconditional.lean`

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)

Also used, from earlier waves (already discharged in `SpacesVerified`):
`LP26.PerfectPullbackInput` (08H6), `LP26.Tag073BInput`, `LP26.Tag073BTwoInput` (073B),
`LP26.SupportEmptyInput` (04K5),
`Conservative.FlatPullbackExactInput`, `Conservative.FlatPullbackSupportInput`,
`Conservative.FlatOfSmoothInput` (GL26 Lemma 2.15) and `Spaces.Tag08F4Input`.

Not inputs, because the import closure provides them: AxiomMath's
`isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover` (Stacks 03H6, an affine étale
surjective chart of a quasi-compact space), `surjective_iff_surjective_pointsMap` (03H5),
`isLocallyOfFinitePresentation_of_isEtale`, `smallEtaleDerivedModulePullbackIsoEtale`
(`Lf^* ≅ (f^*)_D` for étale `f`), `isSurjective_of_fieldCover` and `isFlat_of_fieldCover`
(Stacks 06QV), `FieldValuedPoint.class_eq_class_iff` (03BU), `isSmooth_id`, `pointsMap_id`.

## Universes

`Tag0DL1Input` and `FpqcOfFlatSurjectiveInput` are stated, as AxiomMath's declarations, for an
index type `I : Type v` with `v` free; here `v` is fixed to `0` (`I : Type`), the only instance
used (one-member coverings, `I = Unit`).  `PerfectEtaleCoveringInput` is AxiomMath's statement,
whose index type is already `I : Type`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.PerfectLocality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Perfectness descends along an étale covering** (GL26 cites Stacks 04LX and 08G5 in the
proof of Lemma 3.5).  AxiomMath:
`AlgebraicGeometry.Space.isPerfect_of_isEtaleCovering B S hS Yi f hcov E hE`
(`Spaces/Perfect/PerfectEtaleLocalSliceRestriction.lean`), verbatim (the section variable `hf`
of the AxiomMath file does not occur in the statement). -/
def PerfectEtaleCoveringInput : Prop :=
  ∀ {I : Type} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
    (f : ∀ i, Yi i ⟶ X)
    (hcov : IsEtaleCovering B S hS (fun i => (Yi i).1) (fun i => (f i).hom))
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (_hE : ∀ i, (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).IsPerfect
      ((etaleModulePullback.{u, u} B S hS (f i) (hcov.etale i)).mapDerivedCategory.obj E)),
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E

/-- **Stacks 08H4 for algebraic spaces**: the derived pullback of a pseudo-coherent object of
`D(𝒪_Y)` along a morphism of algebraic spaces is pseudo-coherent.  AxiomMath:
`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback f E hE`
(`Spaces/PseudoCoherent/DerivedPullback.lean`), verbatim. -/
def PseudoCoherentPullbackInput : Prop :=
  ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (_hE : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS Y.1 Y.2) E),
    RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2)
      ((smallEtaleDerivedModulePullback B S hS f).obj E)

/-- **Stacks 0DL1**: for an fpqc covering `{f_i : X_i ⟶ X}` of algebraic spaces and `E` in
`D_QCoh(𝒪_X)`, `E` is `m`-pseudo-coherent iff every `Lf_i^*E` is.  AxiomMath:
`AlgebraicGeometry.Space.isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering
B S hS f hf E hE m` (`Spaces/PseudoCoherent/FpqcDescent.lean`), verbatim, with the index
universe `v` set to `0` (module docstring). -/
def Tag0DL1Input : Prop :=
  ∀ {I : Type} {X : AlgebraicSpaces B S hS} {Xi : I → AlgebraicSpaces B S hS}
    (f : ∀ i, Xi i ⟶ X) (_hf : IsFpqcCovering B S hS fun i => (f i).hom)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (_hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E).IsQuasicoherentOnSite)
    (m : ℤ),
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m ↔
      ∀ i, (smallEtaleRingedSite B S hS (Xi i).1 (Xi i).2).IsPseudoCoherentFrom
        ((smallEtaleDerivedModulePullback B S hS (f i)).obj E) m

/-- **A quasi-compact, flat and surjective morphism is an fpqc covering** (Stacks 03MQ), as a
family with any nonempty index type.  AxiomMath:
`AlgebraicGeometry.Space.isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective B S hS f hqc
hflat hsurj` (`Spaces/FlatSurjectiveMonomorphism.lean`), verbatim, with the index universe `v`
set to `0` (module docstring). -/
def FpqcOfFlatSurjectiveInput : Prop :=
  ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) {I : Type} [Nonempty I]
    (_hqc : IsQuasiCompact B S hS f.hom) (_hflat : IsFlat B S hS f.hom)
    (_hsurj : IsSurjective B S hS f.hom),
    IsFpqcCovering B S hS (fun _ : I ↦ f.hom)

/-- **Stacks 08JL**: a pseudo-coherent object of `D(𝒪_F)` on an algebraic space lies in
`D_QCoh(𝒪_F)`.  AxiomMath:
`AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent_unconditional B S hS F hF E hE`
(`Spaces/PseudoCoherentCohomologyUnconditional.lean`), verbatim. -/
def Tag08JLInput : Prop :=
  ∀ (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS F hF))
    (_hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherent E),
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))) E

end RelativeFM.Spaces.PerfectLocality
