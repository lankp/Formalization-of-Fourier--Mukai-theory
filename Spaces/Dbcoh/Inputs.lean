/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Statements.Notions
import Spaces.LP26.Inputs
import Spaces.PerfectLocality.Inputs
import Spaces.QuasiPerfect.Inputs
import Spaces.Properness.Inputs
import Spaces.Mates.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModules
import StacksFrontier.AlgebraicGeometry.Spaces.Properness.ProperSupport
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence

/-!
# Tagged AxiomMath inputs of GL26 §6, second half (`D^b_coh` and integral transforms)

Guisado Villalgordo–Lank (GL26), §6 (`sec:properness`): the AxiomMath theorems outside the
`Spaces` import list that `Spaces/Dbcoh/` uses and that are not already tagged elsewhere in the
tree, each stated verbatim (conventions of `Spaces/AxiomMathInputs.lean`, CLAUDE.md rule 2,
`results/STACKS_POLICY.md`) and discharged in `SpacesVerified` by the declaration it names.

* `ProperNoetherianInput` — Stacks: 04ZK, 03ZM; AxiomMath declaration:
  `AlgebraicGeometry.Space.isNoetherian_of_isProper`; AxiomMath file:
  `Spaces/SurfaceTransfer/DominatingNormalizationReduction.lean`
* `TensorIsLEInput` — Stacks: 06YU (right `t`-exactness of `⊗^L`); AxiomMath declaration:
  `Stacks.SheafOfModules.DerivedTensorProduct.isLE_tensor_general`; AxiomMath file:
  `CategoryTheory/Sites/Cohomology/DerivedTensor/RightTExactnessGeneral.lean` †

(paths relative to `StacksFrontier/AlgebraicGeometry/`, or to `StacksFrontier/` when marked †,
AxiomMath commit `f56a316`.)

The other inputs used by `Spaces/Dbcoh/` are already in the tree: `Properness.Tag08GKInput`
(Stacks 08GK), `Mates.TorIndependentOfFlatInput` (08IP, flat case; `Spaces/Mates/Inputs.lean`),
`Properness.ProperFiniteTypeSupportInput` (0CZD), `Properness.CoherentFiniteTypeInput`
and `Properness.PerfectTensorPseudoCoherentInput` (09J9 (2)) (`Spaces/Properness/Inputs.lean`);
`Tag06UQInput`, `Tag08F4Input`,
`Tag08F5Input` (`Spaces/AxiomMathInputs.lean`); `LP26.Tag08IKInput`, `LP26.Tag08HPInput`,
`LP26.Tag073BInput`, `LP26.Tag0AFJInput`, `LP26.Tag09M8Input`,
`LP26.PerfectQcohInput`, `LP26.PerfectPullbackInput`, `LP26.CoherentOfIsoInput`,
`LP26.OpenSubspaceQuasiCompactInput`, `LP26.PullbackDisjointInput`, `LP26.SupportEmptyInput`
(`Spaces/LP26/Inputs.lean`); `PerfectLocality.PseudoCoherentPullbackInput`
(`Spaces/PerfectLocality/Inputs.lean`); `Tag08I3PerfectInput` (`Spaces/InternalHom/Inputs.lean`);
`Perfectness.PerfectTensorGEInput`, `Perfectness.PerfectTensorLEInput`
(`Spaces/Perfectness/Inputs.lean`); `Supported.SupportTriangulatedInput`, `Supported.Tag0AECInput`,
`Supported.Tag0AEDInput` (`Spaces/Supported/`); and, for non-vacuity only, the inputs of
`Spaces/Statements/Inputs.lean`.

## Modules added to the import list

`StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence` (the definition `TorIndependent`,
Stacks 08IP; 1 module beyond the closure) and
`StacksFrontier.AlgebraicGeometry.Spaces.Properness.ProperSupport` (the definitions
`IsProperOver`, `HasProperSupport`, Stacks 0CZD; 18 modules beyond the closure, none of them
`MilnorPatching.Relative`).  `StacksFrontier.AlgebraicGeometry.Spaces.CoherentModules` (the class
`IsCoherent`, Stacks 07UA) and `StacksFrontier.AlgebraicGeometry.Spaces.ProperBaseChange`
(`isProper_isStableUnderBaseChange`, Stacks 04WP, used in `Spaces/Dbcoh/Coherent.lean`) are
already in the closure.

## Spelling

* `TensorIsLEInput` is AxiomMath's theorem about an arbitrary ringed site `X` and an arbitrary
  derived tensor product `T` on it, **instantiated** at the small étale ringed site
  `smallEtaleRingedSite B S hS X.1 X.2` of an algebraic space and AxiomMath's
  `smallEtaleDerivedTensorProduct B S hS X`, whose `tensor` is `Spaces.tensor X` by definition
  (as `Spaces/Functors.lean` uses it).  The discharge is
  `fun X K L a b => isLE_tensor_general (smallEtaleDerivedTensorProduct B S hS X) K L a b`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **An algebraic space proper over a Noetherian algebraic space is Noetherian** (Stacks 04ZK
for local Noetherianity; quasi-compact and quasi-separated because the morphism is).  AxiomMath:
`AlgebraicGeometry.Space.isNoetherian_of_isProper hZ hX hY hYN f hf`
(`Spaces/SurfaceTransfer/DominatingNormalizationReduction.lean`), verbatim. -/
def ProperNoetherianInput : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (_hX : IsAlgebraicSpace B S hS X)
    (_hY : IsAlgebraicSpace B S hS Y) (_hYN : IsNoetherian B S hS hZ Y) (f : X ⟶ Y)
    (_hf : IsProper B S hS f), IsNoetherian B S hS hZ X

/-- **`⊗^L` is right `t`-exact in both variables** (Stacks 06YU): for `K ∈ D^{≤ a}` and
`L ∈ D^{≤ b}`, `K ⊗^L L ∈ D^{≤ a + b}`.  AxiomMath:
`Stacks.SheafOfModules.DerivedTensorProduct.isLE_tensor_general T K L a b`
(`StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RightTExactnessGeneral.lean`),
instantiated at the small étale ringed site of an algebraic space `X` and
`T = smallEtaleDerivedTensorProduct B S hS X` (module docstring). -/
def TensorIsLEInput : Prop :=
  ∀ (X : AlgebraicSpaces B S hS)
    (K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (a b : ℤ) [K.IsLE a] [L.IsLE b],
    (((smallEtaleDerivedTensorProduct B S hS X).tensor.obj K).obj L).IsLE (a + b)

end RelativeFM.Spaces.Dbcoh
