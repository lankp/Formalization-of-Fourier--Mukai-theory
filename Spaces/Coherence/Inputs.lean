/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Categories
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModules
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleChartEquivalenceClosure
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleModulePullbackRestriction

/-!
# Tagged AxiomMath inputs of `Spaces/Coherence/`: Stacks 07UB for algebraic spaces

Conventions of `Spaces/AxiomMathInputs.lean` (CLAUDE.md rule 2, `results/STACKS_POLICY.md`): each
input is a `Prop` whose statement is the AxiomMath statement verbatim, discharged in
`SpacesVerified` by the AxiomMath declaration named in its docstring.

* `CoherentPullbackInput` — Stacks: 07UB (1) ⇔ (2), 03DO, 03GA (the pullback of a coherent module to
  a locally Noetherian space is coherent); AxiomMath declaration:
  `AlgebraicGeometry.Space.isCoherent_modulePullback_of_hasEtaleLocalProperty`; AxiomMath file:
  `Spaces/CoherentModulePullback.lean`
* `CoherentEtaleChartInput` — Stacks: 07UB (1) ⇔ (5) (coherence is tested on one surjective étale
  scheme chart); AxiomMath declaration:
  `AlgebraicGeometry.Space.isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`; AxiomMath
  file: `Spaces/CoherentSectionApproximation.lean`

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)  The import
closures of the two modules are outside the closure of `Spaces` (330 and 499 modules more, with
`MilnorPatching.Relative`).  Everything their statements mention is in the closure:
`Space.IsCoherent` (Stacks 07UA), `HasEtaleLocalProperty`, `modulePullback`,
`etaleModulePullback`, `SmallEtale`, `chartSpace`, `chartToSpace`, `isEtale_chartToSpace`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Coherence

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The pullback of a coherent module to a locally Noetherian algebraic space is coherent**
(Stacks 07UB (1) ⇔ (2), with 03GA and 03DO).  AxiomMath:
`AlgebraicGeometry.Space.isCoherent_modulePullback_of_hasEtaleLocalProperty`
(`Spaces/CoherentModulePullback.lean`), verbatim. -/
def CoherentPullbackInput : Prop :=
  ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (_hLN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} => IsLocallyNoetherian V))
    (G : Modules.{u, u} B S hS Y.1 Y.2) (_hG : IsCoherent B S hS Y.1 Y.2 G),
    IsCoherent B S hS X.1 X.2 ((modulePullback B S hS f).obj G)

/-- **A quasi-coherent module on a locally Noetherian algebraic space is coherent as soon as its
restriction to one surjective étale scheme chart is** (Stacks 07UB (1) ⇔ (5)).  AxiomMath:
`AlgebraicGeometry.Space.isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`
(`Spaces/CoherentSectionApproximation.lean`), verbatim. -/
def CoherentEtaleChartInput : Prop :=
  ∀ (X : AlgebraicSpaces B S hS)
    [Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} => IsLocallyNoetherian V))]
    (U : SmallEtale B S hS X.1) (_hsurj : IsSurjective B S hS U.1.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) (_hM : M.IsQuasicoherentOnSite)
    (_h : IsCoherent B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2
      ((etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U)).obj M)),
    IsCoherent B S hS X.1 X.2 M

end RelativeFM.Spaces.Coherence
