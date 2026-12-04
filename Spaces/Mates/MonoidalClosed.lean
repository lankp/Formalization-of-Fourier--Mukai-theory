/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.Monoidal
import Spaces.InternalHom.Basic

/-!
# Lemma 2.13, "closed": `D_qc(X)` is a closed symmetric monoidal category

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`): "For `X ∈ Sp` set `X^* = X_* = D_qc(X)`, which is
a closed `Δ`-category with product `⊗` and internal Hom `𝐑𝓗om(E, -)`."  This file gives the
closed structure: `- ⊗^L E` has the right adjoint `𝐑𝓗om(E, -)` on `D_qc(X)` (GL26 Lemma 2.11,
`lem:internal_hom`), so the symmetric monoidal category `D_qc(X)` of `Spaces/Mates/Monoidal.lean`
is monoidal closed.

## What is built

* `monoidalClosedDqc h08F5 adj : MonoidalClosed (D_qc(X))` for a coherator `adj : i ⊣ Q` of `X`
  (GL26 Lemma 2.11): the internal Hom is `qcHom adj E = Q ∘ R𝓗om(i E, i -)`
  (`ihom_monoidalClosedDqc`), with the adjunction `tensorQcRightQcHomAdj` of
  `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` transported along the symmetry `E ⊗^L - ≅ - ⊗^L E` of `symmetricDqc`.
* `monoidalClosedDqcOfQcqs`: for `X` quasi-compact and quasi-separated, with the coherator of
  Stacks 0CR4 (`coheratorAdj`).

## Rendering

Mathlib's `MonoidalClosed` asks for a right adjoint of `E ⊗ -`; GL26's internal Hom is the right
adjoint of `- ⊗ E`.  In the symmetric monoidal `D_qc(X)` the two are identified by the symmetry
(`tensorLeftIsoTensorRight`), which is how the structure is built; this is a rendering, not a
deviation.  The internal Hom depends on the coherator only up to unique isomorphism
(`tensorQcRightAdjointIsoQcHom`).  The `Δ`-compatibility of `⊗` and `𝐑𝓗om` is
`Spaces/Mates/DeltaMonoidal.lean`.

## Inputs

`Spaces.Tag08F5Input` (Stacks 08F5); for `monoidalClosedDqcOfQcqs` also `Tag0CR4Input`
(Stacks 0CR4).

## Non-vacuity

`monoidalClosedDqcOfQcqs` is defined for every quasi-compact quasi-separated algebraic space.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (h08F5 : Tag08F5Input B S hS)

/-- In `monoidalDqc`, `- ⊗^L E` is the functor `tensorQcRight` of GL26 Lemma 2.11. -/
theorem tensorRight_monoidalDqc {X : AlgebraicSpaces B S hS} (E : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X h08F5
    tensorRight E = tensorQcRight h08F5 E :=
  rfl

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), "closed": for an algebraic space `X` with a
coherator `adj : i ⊣ Q` (GL26 Lemma 2.11), the symmetric monoidal category `D_qc(X)`
(`monoidalDqc`) is monoidal closed, with internal Hom `𝐑𝓗om(E, -) = Q ∘ R𝓗om(i E, i -)`.  The
adjunction `E ⊗^L - ⊣ 𝐑𝓗om(E, -)` is `tensorQcRightQcHomAdj` (for `- ⊗^L E`) composed with the
symmetry of `symmetricDqc`. -/
@[instance_reducible]
def monoidalClosedDqc {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) : @MonoidalClosed (Dqc X).FullSubcategory _ (monoidalDqc X h08F5) :=
  letI := monoidalDqc X h08F5
  letI := (symmetricDqc X h08F5).toBraidedCategory
  { closed := fun E =>
      { rightAdj := qcHom adj E
        adj := (tensorQcRightQcHomAdj h08F5 adj E).ofNatIsoLeft
          (BraidedCategory.tensorLeftIsoTensorRight E).symm } }

/-- The internal Hom of `monoidalClosedDqc` is `qcHom adj E = Q ∘ R𝓗om(i E, i -)`. -/
theorem ihom_monoidalClosedDqc {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X h08F5
    letI := monoidalClosedDqc h08F5 adj
    ihom E = qcHom adj E :=
  rfl

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), "closed", for a quasi-compact quasi-separated
algebraic space `X`: `monoidalClosedDqc` with the coherator of Stacks 0CR4 (`coheratorAdj`). -/
@[instance_reducible]
def monoidalClosedDqcOfQcqs (h0CR4 : Tag0CR4Input B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    @MonoidalClosed (Dqc X).FullSubcategory _ (monoidalDqc X h08F5) :=
  monoidalClosedDqc h08F5 (coheratorAdj h0CR4 hZ X hqc hqs)

end RelativeFM.Spaces.Mates
