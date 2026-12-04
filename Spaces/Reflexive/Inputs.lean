/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Reflexive.Basic

/-!
# Tagged AxiomMath inputs for GL26 §8 (derived reflexivity)

Conventions of `Spaces/AxiomMathInputs.lean` (CLAUDE.md rule 2, `results/STACKS_POLICY.md`): each
input is a `Prop` whose statement is the AxiomMath statement verbatim, discharged in
`SpacesVerified` by the AxiomMath declaration named in its docstring.

* `EtalePullbackSheafHomInput` — Stacks: 08JB via 04LX; AxiomMath declaration:
  `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`; AxiomMath file: †

† `StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackSheafHomMapEtaleIso.lean`,
AxiomMath commit `f56a316`.  The module has `MilnorPatching.Relative` in its import closure, so it
is outside the `Spaces` import list; the statement only uses names of the closure.

The compatibility of Stacks 07A4 with the symmetries, which `Spaces/Reflexive/` also uses, is the
existing input `Mates.PullTensorBraidingInput` (`Spaces/Mates/Inputs.lean`).

**Spelling.**  As in `Spaces/InternalHom/Inputs.lean`, the statements are elaborated in the
instance environment of `Spaces`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08JB via 04LX** (GL26's citation in Lemma 8.3): for an étale morphism `a : X' ⟶ X`
of algebraic spaces, the map `La^*R𝓗om(M, K) ⟶ R𝓗om(La^*M, La^*K)` of Stacks 08I3 is an
isomorphism for all `M, K`.  AxiomMath:
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`
(`Spaces/SmallEtaleDerivedPullbackSheafHomMapEtaleIso.lean`), verbatim. -/
def EtalePullbackSheafHomInput : Prop :=
  ∀ {X X' : AlgebraicSpaces B S hS} (a : X' ⟶ X) (_ha : IsEtale B S hS a.hom)
    (M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))),
    IsIso (smallEtaleDerivedPullbackSheafHomMap a M K)

end RelativeFM.Spaces.Reflexive
