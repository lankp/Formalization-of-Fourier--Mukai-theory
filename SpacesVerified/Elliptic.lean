/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Mates
import SpacesVerified.Statements
import SpacesVerified.RelPerfect
import SpacesVerified.Conservative
import Spaces.Elliptic.IdealSheafResults
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackUnitComp

/-!
# GL26 Lemma 11.1 and Proposition 11.4, unconditional

The input of `Spaces/Elliptic/Inputs.lean`, proved from AxiomMath:

* `pullUnitComp : Elliptic.PullUnitCompInput` (Stacks 0D6D at the structure sheaf: the
  identifications `L(-)^*(𝒪[0]) ≅ 𝒪[0]` are compatible with composition): AxiomMath's
  `smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp`;

**Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`) with every input proved:
`isRelativelyPerfect_fst_snd_diagCone_unconditional` (`C_f` is relatively perfect over both factors
for `f`
proper and flat; statement of `Spaces/Elliptic/Lemma111.lean`
`isRelativelyPerfect_fst_snd_diagCone`); and
**Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`) with every input proved:
`nonempty_baseChangeKernel_idealSheaf_iso_unconditional` (`L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}` for `f`
proper and flat
and the ideal sheaf `𝓘_{Δ_f}` of the diagonal; statement of
`Spaces/Elliptic/IdealSheafResults.lean` `nonempty_baseChangeKernel_idealSheaf_iso`) and
`nonempty_baseChangeKernel_diagCone_iso_unconditional` (the same for the cone `C_f`).

The manuscript's statements are `isRelativelyPerfect_fst_snd_diagCone_of_qcqs` (Lemma 11.1) and
`nonempty_baseChangeKernel_idealSheaf_iso_unconditional` (Proposition 11.4, any `t`); the general
form of
Lemma 11.1 (any `Y`) is `isRelativelyPerfect_fst_snd_diagCone_unconditional`.

Non-vacuity: `f = t = 𝟙` of the base space over an affine locally Noetherian `S`
(`setup_hypotheses_satisfiable_unconditional`).

## Main results

* `pullUnitComp`: Stacks 0D6D at `𝒪`.
* `isRelativelyPerfect_fst_snd_diagCone_unconditional`: `C_f` is relatively perfect over both
  factors (the general form of Lemma 11.1, for any `Y`).
* `isRelativelyPerfect_fst_snd_diagCone_of_qcqs`: Lemma 11.1 (`lem:ideal_sheaf_relatively_perfect`).
* `nonempty_baseChangeKernel_diagCone_iso_unconditional`: Proposition 11.4 for the cone `C_f`.
* `nonempty_baseChangeKernel_idealSheaf_iso_unconditional`: Proposition 11.4
  (`prop:derived_pullback_ideal_sheaf`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0D6D at `𝒪`**, proved: AxiomMath's
`smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp`. -/
theorem pullUnitComp : Elliptic.PullUnitCompInput B S hS := fun f g =>
  smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp f g

variable {B S hS} {X Y T : AlgebraicSpaces B S hS} (f : Y ⟶ X) (t : T ⟶ X)

/-- **`C_f` is relatively perfect over both factors** (the general form of Lemma 11.1, for any `Y`),
unconditional: for `f : Y ⟶ X` proper and flat, `C_f = cone(𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y)` is
relatively perfect for both projections `p, q : Y ×_X Y ⟶ Y`
(`Elliptic.isRelativelyPerfect_fst_snd_diagCone` with Stacks
06UQ, 08F4, 08FA, 08IN, 08F7/073H and the exactness of flat pullback proved). -/
theorem isRelativelyPerfect_fst_snd_diagCone_unconditional (hf : IsProperHom f) (hfl : IsFlatHom f)
    :
    IsRelativelyPerfect (pullback.fst f f) (diagCone f) ∧
      IsRelativelyPerfect (pullback.snd f f) (diagCone f) :=
  Elliptic.isRelativelyPerfect_fst_snd_diagCone f (tag06UQ B S hS) (tag08F4 B S hS) (tag08FA B S hS)
      (tag08IN B S hS)
    (flatPullbackExact B S hS) (affinePushIsLE B S hS) hf hfl

/-- **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`), unconditional.  Let `f : Y ⟶ X` be a
proper flat morphism of algebraic spaces with `Y` quasi-compact and quasi-separated, and `C_f` the
cone of the unit `𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y`.  Then `C_f` is relatively perfect for both
projections `p, q : Y ×_X Y ⟶ Y`.  The case of `isRelativelyPerfect_fst_snd_diagCone_unconditional`.
-/
@[paper GL26 "lem:ideal_sheaf_relatively_perfect"]
theorem isRelativelyPerfect_fst_snd_diagCone_of_qcqs (hZ : B.Contains (⊤_ Scheme.{u}))
    (_hYqc : IsQuasiCompactSpace B S hS Y.1) (_hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    IsRelativelyPerfect (pullback.fst f f) (diagCone f) ∧
      IsRelativelyPerfect (pullback.snd f f) (diagCone f) :=
  isRelativelyPerfect_fst_snd_diagCone_unconditional f hf hfl

/-- **Proposition 11.4 for the cone `C_f`**, unconditional: for `f` proper and flat,
`L(t')^*C_f ≅ C_{f'}` (`Elliptic.nonempty_baseChangeKernel_diagCone_iso` with every input proved).
-/
theorem nonempty_baseChangeKernel_diagCone_iso_unconditional (hf : IsProperHom f) (hfl : IsFlatHom
    f) :
    Nonempty (baseChangeKernel f f t (diagCone f) ≅ diagCone (pullback.snd f t)) :=
  Elliptic.nonempty_baseChangeKernel_diagCone_iso f t (tag08IR B S hS) (pullUnitComp B S hS)
    (torIndependentSymm B S hS) (isFlatId B S hS) hf hfl

/-- **Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`), unconditional: let `X` be an
algebraic space, `t : T ⟶ X` a morphism and `f : Y ⟶ X` a proper flat morphism of algebraic
spaces.  Then
`L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}`, with `𝓘_{Δ_f}` the ideal sheaf of the diagonal in degree zero,
`f' : Y ×_X T ⟶ T` and `t' : Y ×_X Y ×_X T ⟶ Y ×_X Y`
(`Elliptic.nonempty_baseChangeKernel_idealSheaf_iso`
with every input proved). -/
@[paper GL26 "prop:derived_pullback_ideal_sheaf" "with its inputs proved"]
theorem nonempty_baseChangeKernel_idealSheaf_iso_unconditional (hf : IsProperHom f) (hfl : IsFlatHom
    f) :
    Nonempty (baseChangeKernel f f t (idealSheaf f) ≅ idealSheaf (pullback.snd f t)) :=
  Elliptic.nonempty_baseChangeKernel_idealSheaf_iso (tag08IR B S hS) (pullUnitComp B S hS)
    (torIndependentSymm B S hS) (isFlatId B S hS) f t hf hfl

end RelativeFM.SpacesVerified
