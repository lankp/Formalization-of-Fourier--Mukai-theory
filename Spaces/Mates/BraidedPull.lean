/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.MonoidalPull

/-!
# Lemma 2.13, monoidal: `Lf^*` is a symmetric monoidal functor

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the monoidal part for `(-)^*`: for a morphism
`g : X' ⟶ X` of algebraic spaces, the monoidal functor `Lg^*` of
`Spaces/Mates/MonoidalPull.lean` is compatible with the symmetries of `⊗^L`, on `D(𝒪)` and on
`D_qc`.

## What is proved

* `braiding_symmetricD`: the symmetry of `symmetricD X` (`Spaces/Mates/Monoidal.lean`) is
  AxiomMath's commutativity constraint `DerivedTensorProduct.braiding` of `⊗^L`
  (`derivedTensorBraiding`);
* `pullBraided g : (pull g).Braided` for `monoidalD`, `symmetricD` (Mathlib's `Functor.Braided`:
  a monoidal functor with `μ ≫ F(β) = β ≫ μ`);
* `pullQcBraided g : (pullQc g).Braided` for `monoidalDqc`, `symmetricDqc`.

## Inputs

`PullTensorAssocInput` (as for `pullMonoidal`) and `PullTensorBraidingInput`: the isomorphism of
Stacks 07A4 is compatible with the commutativity constraints (AxiomMath's
`smallEtaleDerivedPullbackTensorIso_braiding`); for `D_qc`, Stacks 08F4 and 08F5.

## Non-vacuity

`Spaces/Mates/NonVacuity.lean`: the functors exist for every morphism of algebraic spaces; the
inputs are statements of AxiomMath theorems.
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
  {X X' : AlgebraicSpaces B S hS}

/-- The symmetry of `symmetricD X` is the commutativity constraint of `⊗^L` in AxiomMath's form
(`derivedTensorBraiding`, the body of `DerivedTensorProduct.braiding`): the braiding of the
symmetric monoidal structure of Stacks 0FPT conjugated by `monoidalTensorIso`. -/
theorem braiding_symmetricD (A A' : D B S hS X) :
    (@BraidedCategory.braiding (D B S hS X) _ (monoidalD X) (symmetricD X).toBraidedCategory
      A A').hom = (derivedTensorBraiding B S hS X A A').hom :=
  (𝟭 (D B S hS X)).map_injective (by
    unfold symmetricD reseatSymmetric SymmetricCategory.ofFullyFaithful
      BraidedCategory.ofFullyFaithful BraidedCategory.ofFaithful
    exact Functor.map_preimage (𝟭 (D B S hS X)) _)

variable (hassoc : PullTensorAssocInput B S hS) (hbraid : PullTensorBraidingInput B S hS)

include hbraid in
/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `Lg^* : D(𝒪_X) ⥤ D(𝒪_X')` is a
symmetric monoidal functor (`monoidalD`, `symmetricD`): the monoidal functor `pullMonoidal` is
compatible with the symmetries.  Inputs: `PullTensorAssocInput`, `PullTensorBraidingInput`. -/
@[instance_reducible]
def pullBraided (g : X' ⟶ X) :
    @Functor.Braided (D B S hS X) _ (monoidalD X) (symmetricD X).toBraidedCategory
      (D B S hS X') _ (monoidalD X') (symmetricD X').toBraidedCategory (pull g) :=
  letI := monoidalD X
  letI := monoidalD X'
  letI := symmetricD X
  letI := symmetricD X'
  { pullMonoidal hassoc g with
    braided := fun A A' => by
      let _ := pullMonoidal hassoc g
      have h := hbraid g A A'
      rw [← braiding_symmetricD, ← braiding_symmetricD] at h
      have hδ : ∀ K L : D B S hS X, (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) =
          Functor.OplaxMonoidal.δ (pull g) K L := fun K L => (pullMonoidal_δ hassoc g K L).symm
      rw [hδ, hδ] at h
      calc Functor.LaxMonoidal.μ (pull g) A A' ≫ (pull g).map (β_ A A').hom
          = Functor.LaxMonoidal.μ (pull g) A A' ≫
              ((pull g).map (β_ A A').hom ≫ Functor.OplaxMonoidal.δ (pull g) A' A) ≫
                Functor.LaxMonoidal.μ (pull g) A' A := by
            rw [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
        _ = (β_ ((pull g).obj A) ((pull g).obj A')).hom ≫
              Functor.LaxMonoidal.μ (pull g) A' A := by
            rw [h, Category.assoc, Functor.Monoidal.μ_δ_assoc] }

variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `Lg^* : D_qc(X) ⥤ D_qc(X')` is a
symmetric monoidal functor (`monoidalDqc`, `symmetricDqc`).  Inputs: `PullTensorAssocInput`,
`PullTensorBraidingInput`, Stacks 08F4, 08F5. -/
@[instance_reducible]
def pullQcBraided (g : X' ⟶ X) :
    @Functor.Braided _ _ (monoidalDqc X h08F5) (symmetricDqc X h08F5).toBraidedCategory
      _ _ (monoidalDqc X' h08F5) (symmetricDqc X' h08F5).toBraidedCategory (pullQc h08F4 g) :=
  letI := monoidalD X
  letI := monoidalD X'
  letI := symmetricD X
  letI := symmetricD X'
  haveI := Dqc_isMonoidal X h08F5
  haveI := Dqc_isMonoidal X' h08F5
  letI := pullBraided hassoc hbraid g
  liftBraided (Dqc X) (Dqc X') (pull g) fun E => h08F4 g E.obj E.property

/-- The monoidal structure underlying `pullQcBraided` is `pullQcMonoidal`. -/
theorem pullQcBraided_toMonoidal (g : X' ⟶ X) :
    (pullQcBraided hassoc hbraid h08F4 h08F5 g).toMonoidal =
      pullQcMonoidal hassoc h08F4 h08F5 g :=
  rfl

end RelativeFM.Spaces.Mates
