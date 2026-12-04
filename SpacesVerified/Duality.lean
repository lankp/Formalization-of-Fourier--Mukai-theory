/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.Statements
import SpacesVerified.Supported
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsCompactGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.SeparationCancellation

/-!
# Duality for algebraic spaces, unconditional: GL26 Lemma 2.22

Guisado Villalgordo–Lank (GL26), §2.4 (`sec:duality`).  The two tagged inputs of
`Spaces/Duality/Inputs.lean` are proved here by the AxiomMath/Stacks declarations they name
(commit `f56a316`):

| input | Stacks | proved by (`AlgebraicGeometry.Space.`) |
|---|---|---|
| `Tag0E55Input` | 0E55 | `isLeftAdjoint_quasicoherentDerivedPushforward` |
| `Tag04NXInput` | 04NX (2) | `isProper_of_comp_of_isSeparated` |

`Tag0E55Input` writes out three AxiomMath definitions by their bodies
(`QuasicoherentDerivedCategory`,
`derivedModulePushforward`, `quasicoherentDerivedPushforward`); that AxiomMath's theorem proves the
input as stated is the check that these bodies agree (the proofs that AxiomMath's statement passes
to `quasicoherentDerivedPushforward` and the input's `hR` are equal by proof irrelevance).

Then **Lemma 2.22** (`lem:neeman187`) with every input proved:
`nonempty_upperTimes_iso_upperShriek_of_isProperHom_unconditional`; for a
proper 1-morphism `f` of `(Sp/S)_{Noeth,sep,fp}` and any Nagata compactification `c` of `f`,
`f^× ≅ f^!` on `D_qc`.  Its statement is that of
`Spaces.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom`.  Non-vacuity:
`nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable_unconditional`.

## Main results

* `tag0E55`: Stacks 0E55.
* `tag04NX`: Stacks 04NX (2).
* `nonempty_upperTimes_iso_upperShriek_of_isProperHom_unconditional`: Lemma 2.22 (`lem:neeman187`).
* `nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable_unconditional`: Non-vacuity of Lemma
  2.22.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `Spaces/Duality/Inputs.lean` -/

/-- **Stacks 0E55** for algebraic spaces, proved: for `X` quasi-compact and quasi-separated and
`Y` quasi-separated, `Rf_* : D_qc(X) ⥤ D_qc(Y)` is a left adjoint. -/
theorem tag0E55 : Duality.Tag0E55Input B S hS := fun hZ {_ _} f hXqc hXqs hYqs _ =>
  AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward hZ f hXqc hXqs hYqs

/-- **Stacks 04NX (2)**, proved: if `f ≫ g` is proper and `g` separated, then `f` is proper. -/
theorem tag04NX : Duality.Tag04NXInput B S hS := fun hX hY hZ f g hfg hg =>
  AlgebraicGeometry.Space.isProper_of_comp_of_isSeparated B S hS hX hY hZ f g hfg hg

variable {B S hS}

/-! ### Lemma 2.22 -/

/-- **Lemma 2.22** (`lem:neeman187`), unconditional: let `f : Y ⟶ X` be a 1-morphism of
`(Sp/S)_{Noeth,sep,fp}`.  If `f` is proper, there is an isomorphism `f^× ≅ f^!` on `D_qc`, for
`f^! = Lj^* ∘ p^×` defined by any Nagata compactification `f = p ∘ j`
(`Spaces.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom` with its thirteen inputs
proved). -/
@[paper GL26 "lem:neeman187"]
theorem nonempty_upperTimes_iso_upperShriek_of_isProperHom_unconditional {hZ : B.Contains (⊤_
    Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsNoethSepFpHom hZ f)
    (hfp : Statements.IsProperHom f) (c : Compactification f) :
    Nonempty (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f hf.isQcqsHom ≅
      upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS) (quasiCompactSource B S hS)
        c hf.noetherian_target.1 hf.noetherian_target.2.1) :=
  Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom (tag08FA B S hS) (tag08F4 B S hS)
      (tag0E55 B S hS)
    (quasiCompactSource B S hS) (tag04NX B S hS) (tag073B B S hS) (openImmersionCounit B S hS)
    (etaleRestrictionSupport B S hS) (supportTriangulated B S hS) (edsOfComplSubset B S hS)
    (tag08GGUnit B S hS) (pullbackDisjoint B S hS) (tag0AFJ B S hS) hf hfp c

variable (B S hS) in
/-- **Non-vacuity of Lemma 2.22**, unconditional: over an affine, locally Noetherian base scheme
`S`, the identity of the base space is a proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a
Nagata compactification (`Spaces.Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable`
with its inputs
proved). -/
theorem nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable_unconditional (hZ : B.Contains
    (⊤_ Scheme.{u}))
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoethSepFpHom hZ (𝟙 (baseSpace B S hS)) ∧ Statements.IsProperHom (𝟙 (baseSpace B S hS)) ∧
      Nonempty (Compactification (𝟙 (baseSpace B S hS))) :=
  Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS (tag06LT B S hS)
      (isQuasiCompactOfIsIso B S hS)
    (universallyClosedOfIsIso B S hS) (affineQuasiSeparated B S hS) hZ

end RelativeFM.SpacesVerified
