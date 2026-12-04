/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Properness.Proposition62
import Spaces.Dbcoh.Coherent

/-!
# Tagged AxiomMath input for GL26 Remark 2.7

Guisado Villalgordo–Lank (GL26), **Remark 2.7** (`rem:rel_perfect_is_free`): the AxiomMath
theorem that `Spaces/Openness/Remark27.lean` uses, that the import list does not provide and that
is not already tagged elsewhere in the tree.  Its statement is AxiomMath's verbatim (conventions
of `Spaces/AxiomMathInputs.lean`, CLAUDE.md "Building"); `SpacesVerified` discharges it.

* `ProperPushforwardMinusCohInput` — Stacks: 08GK, 0GG5 (way-out form); AxiomMath declaration:
  `AlgebraicGeometry.Space.derivedCategoryBMinus_derivedModulePushforward`; AxiomMath file:
  `Spaces/DualityPushforwardTraceProper.lean`

(path relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)  The file lies
outside the import closure of `Spaces`; its closure contains `MilnorPatching.Relative`.

**Spelling.**  AxiomMath's `derivedModulePushforward B S hS f` is written by its body
`Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)`, as in
`Properness.Tag08GKInput` (the defining module is outside the closure).

## What is proved

* `isPseudoCoherent_push_of_isProper`: for `f : Y ⟶ X` proper with `X` Noetherian, `Rf_*` maps
  pseudo-coherent objects of `D_qc(Y)` to pseudo-coherent objects (that is, `D^-_coh(Y)` to
  `D^-_coh(X)`, Stacks 08IK), from the input.

## Non-vacuity

The hypotheses of the input are those of `Properness.Tag08GKInput` with "bounded" replaced by
"bounded above" and no support condition; a zero object lies in `D^-_coh`
(`DminusCoh_of_isZero`), identities are proper.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DerivedCategoryB

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Input

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules

/-- **`Rf_*` carries `D^-_Coh(𝒪_X)` into `D^-_Coh(𝒪_Y)`** for a proper morphism `f : X ⟶ Y` to a
Noetherian algebraic space (Stacks 08GK with the way-out argument, cf. 0GG5).  AxiomMath:
`AlgebraicGeometry.Space.derivedCategoryBMinus_derivedModulePushforward hZ f hf hY E hE`
(`Spaces/DualityPushforwardTraceProper.lean`), stated there for `derivedModulePushforward` and
transported along `derivedModulePushforwardIsoTotalRightDerived`
(`Spaces/DerivedModulePushforwardLeftTExact.lean`) to `totalRightDerived (modulePushforward f)`. -/
def ProperPushforwardMinusCohInput : Prop :=
  ∀ {X Y : AlgebraicSpaces B S hS} (hZ : B.Contains (⊤_ Scheme.{u})) (f : X ⟶ Y)
    (_hf : IsProper B S hS f.hom) (_hY : IsNoetherian B S hS hZ Y.1)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (_hE : derivedCategoryBMinus (isCoherent.{u, u} B S hS X.1 X.2) E),
    derivedCategoryBMinus (isCoherent.{u, u} B S hS Y.1 Y.2)
      ((Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E)

end Input

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proper pushforward preserves pseudo-coherence** (`D^-_coh`): for `f : Y ⟶ X` proper with
`X` Noetherian and `E ∈ D_qc(Y)` pseudo-coherent, `Rf_*E` is pseudo-coherent.  From
`ProperPushforwardMinusCohInput` and Stacks 08IK on `Y` and on `X`. -/
theorem isPseudoCoherent_push_of_isProper (hpush : ProperPushforwardMinusCohInput B S hS)
    (h08IK : Properness.Tag08IKInput B S hS) (hN : ProperNoetherianInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace hZ X) (hf : IsProperHom f) {E : D B S hS Y} (hEq : Dqc Y E)
    (hE : IsPseudoCoherent Y E) : IsPseudoCoherent X ((push f).obj E) := by
  have hY : IsNoetherianSpace hZ Y := isNoetherianSpace_of_isProperHom hN hZ f hX hf
  have hc := (h08IK hZ Y hY ⟨E, hEq⟩).1 hE
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have hR := hpush hZ f hf hX E ⟨hc.1, hc.2⟩
  have hRq : Dqc X ((Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E) :=
    fun i => (hR.2 i).toIsQuasicoherentOnSite
  have hRpc : IsPseudoCoherent X
      ((Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E) :=
    (h08IK hZ X hX ⟨_, hRq⟩).2 ⟨hR.1, hR.2⟩
  exact Properness.isPseudoCoherent_of_iso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app E).symm hRpc

end RelativeFM.Spaces.Openness
