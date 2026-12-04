/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Kernels.Basic
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Lemma 2.13, monoidal: `D(𝒪_X)` and `D_qc(X)` are symmetric monoidal categories under `⊗^L`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`): "For `X ∈ Sp` set `X^* = X_* = D_qc(X)`, a closed
`Δ`-category with product `⊗` and internal Hom."  This file constructs the symmetric monoidal
category structure, from AxiomMath's Stacks 0FPT, inside the import closure of `Spaces`.

## What is built

For an algebraic space `X` (no hypothesis):

* `monoidalD X : MonoidalCategory (D(𝒪_X))` and `symmetricD X`: AxiomMath's monoidal structure of
  Stacks 0FPT on the derived category of modules of the small étale ringed site of `X`
  (`Stacks.SheafOfModules.DerivedTensorProduct.monoidal`: the derived category of K-flat
  complexes, re-seated so that the tensor product is the derived tensor product on the nose),
  with the symmetry induced by the Koszul symmetry of complexes
  (`DerivedMonoidalGeneral.derivedSymmetric`, re-seated by AxiomMath's `reseatSymmetric`).
  By definition (`curriedTensor_monoidalD`, `tensorObj_monoidalD`, `tensorUnit_monoidalD`): the
  tensor product is `⊗^L` (`Spaces.tensor`, Stacks 06YU) and the unit is `𝒪_X` in degree zero
  (`Kernels.structureObj`).  Associativity, unit and symmetry constraints with the pentagon,
  triangle and hexagon identities are part of Mathlib's `MonoidalCategory`, `SymmetricCategory`.
* `Dqc_isMonoidal`: `D_qc(X) ⊆ D(𝒪_X)` contains the unit (`Kernels.Dqc_structureObj`) and is
  closed under `⊗^L` (Stacks 08F5, `Spaces.Tag08F5Input`).
* `monoidalDqc X h08F5`, `symmetricDqc X h08F5`: the induced symmetric monoidal structure on
  `D_qc(X)` (Mathlib's monoidal full subcategory), with `E ⊗ F = E ⊗^L F`
  (`tensorObj_monoidalDqc`, `tensorObj_monoidalDqc_eq_tensorQc`) and unit `𝒪_X`
  (`tensorUnit_monoidalDqc`); the inclusion `D_qc(X) ⥤ D(𝒪_X)` is monoidal (`ιMonoidalDqc`).

The structures are definitions, not global instances (as in AxiomMath: `D(𝒪_X)` carries more
than one monoidal structure with isomorphic tensor products).

## Elsewhere

* "closed": the internal Hom of `D_qc(X)` (`R𝓗om` followed by the coherator) as a closed
  structure is `Spaces/Mates/MonoidalClosed.lean` (`monoidalClosedDqc`), and the closed
  `Δ`-category of Lemma 2.13 is `closedDeltaCategory_dqc` (`Spaces/Mates/DeltaMonoidal.lean`).
  Perfect objects are dualizable (Stacks 0FPV): `Spaces/Mates/Dualizable.lean`.
* The monoidal structure of the pseudofunctors (`Lf^*` monoidal, `d_{f,g}` monoidal, the
  projection formula for `Rf_*`): `Spaces/Mates/MonoidalPull.lean`,
  `Spaces/Mates/BraidedPull.lean` and `Spaces/Mates/MonoidalPseudofunctor.lean`, with the
  AxiomMath inputs discharged in `SpacesVerified` (`Lemma102.lean`, `pullQcMonoidal_unconditional`).

## Assumptions

None for `D(𝒪_X)`.  For `D_qc(X)`: `Spaces.Tag08F5Input` (Stacks 08F5), an AxiomMath theorem
(`Spaces/AxiomMathInputs.lean`).

## Non-vacuity

The structures are data on categories that exist for every algebraic space; `Tag08F5Input` is the
statement of an AxiomMath theorem.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (X : AlgebraicSpaces B S hS)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `D(𝒪_X)` is a monoidal category
with tensor product `⊗^L` and unit `𝒪_X` (Stacks 0FPT; AxiomMath's
`DerivedTensorProduct.monoidal` for the small étale ringed site of `X`). -/
@[instance_reducible]
def monoidalD : MonoidalCategory (D B S hS X) :=
  (smallEtaleDerivedTensorProduct B S hS X).monoidal

/-- The tensor product of `monoidalD X` is `⊗^L`, as an equality of bifunctors. -/
theorem curriedTensor_monoidalD :
    @curriedTensor (D B S hS X) _ (monoidalD X) = tensor X := rfl

/-- The unit of `monoidalD X` is `𝒪_X` in degree zero. -/
theorem tensorUnit_monoidalD :
    @MonoidalCategoryStruct.tensorUnit (D B S hS X) _ (monoidalD X).toMonoidalCategoryStruct =
      structureObj X := rfl

/-- The tensor product of two objects for `monoidalD X` is `E ⊗^L F`. -/
theorem tensorObj_monoidalD (E F : D B S hS X) :
    @MonoidalCategoryStruct.tensorObj (D B S hS X) _ (monoidalD X).toMonoidalCategoryStruct E F =
      ((tensor X).obj E).obj F := rfl

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `D(𝒪_X)` is a symmetric monoidal
category (Stacks 0FPT: the symmetry induced by the Koszul symmetry of complexes, re-seated on
`⊗^L`). -/
@[instance_reducible]
def symmetricD : @SymmetricCategory (D B S hS X) _ (monoidalD X) :=
  @reseatSymmetric (D B S hS X) _
    (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedMonoidal
      (smallEtaleRingedSite B S hS X.1 X.2).O) _ _
    (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedSymmetric
      (smallEtaleRingedSite B S hS X.1 X.2).O)
    (smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso
    (Stacks.SheafOfModules.DerivedMonoidalGeneral.canonicalUnitIso
      (smallEtaleRingedSite B S hS X.1 X.2).O)

/-! ### `D_qc(X)` -/

variable (h08F5 : Tag08F5Input B S hS)

include h08F5 in
/-- `D_qc(X)` contains `𝒪_X` and is closed under `⊗^L` (Stacks 08F5): a monoidal subcategory of
`D(𝒪_X)`. -/
theorem Dqc_isMonoidal :
    letI := monoidalD X
    (Dqc X).IsMonoidal :=
  letI := monoidalD X
  { prop_unit := Dqc_structureObj X
    prop_tensor := fun E F hE hF => h08F5 X E F hE hF }

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `D_qc(X)` is a monoidal category
with tensor product `⊗^L` and unit `𝒪_X`.  Input: Stacks 08F5. -/
@[instance_reducible]
def monoidalDqc : MonoidalCategory (Dqc X).FullSubcategory :=
  letI := monoidalD X
  haveI := Dqc_isMonoidal X h08F5
  inferInstance

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `D_qc(X)` is a symmetric monoidal
category.  Input: Stacks 08F5. -/
@[instance_reducible]
def symmetricDqc : @SymmetricCategory (Dqc X).FullSubcategory _ (monoidalDqc X h08F5) :=
  letI := monoidalD X
  letI := symmetricD X
  haveI := Dqc_isMonoidal X h08F5
  inferInstance

/-- The tensor product of `monoidalDqc` is `⊗^L`. -/
theorem tensorObj_monoidalDqc (E F : (Dqc X).FullSubcategory) :
    (@MonoidalCategoryStruct.tensorObj (Dqc X).FullSubcategory _
      (monoidalDqc X h08F5).toMonoidalCategoryStruct E F).obj =
      ((tensor X).obj E.obj).obj F.obj := rfl

/-- The tensor product of `monoidalDqc` is the functor `tensorQc`
(`Spaces/AxiomMathInputs.lean`). -/
theorem tensorObj_monoidalDqc_eq_tensorQc (E F : (Dqc X).FullSubcategory) :
    @MonoidalCategoryStruct.tensorObj (Dqc X).FullSubcategory _
      (monoidalDqc X h08F5).toMonoidalCategoryStruct E F = (tensorQc h08F5 E).obj F := rfl

/-- The unit of `monoidalDqc` is `𝒪_X`. -/
theorem tensorUnit_monoidalDqc :
    (@MonoidalCategoryStruct.tensorUnit (Dqc X).FullSubcategory _
      (monoidalDqc X h08F5).toMonoidalCategoryStruct).obj = structureObj X := rfl

/-- The inclusion `D_qc(X) ⥤ D(𝒪_X)` is a monoidal functor. -/
@[instance_reducible]
def ιMonoidalDqc :
    @Functor.Monoidal _ _ (monoidalDqc X h08F5) _ _ (monoidalD X) (Dqc X).ι :=
  letI := monoidalD X
  haveI := Dqc_isMonoidal X h08F5
  inferInstance

end RelativeFM.Spaces.Mates
