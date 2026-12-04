/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Rho

/-!
# `f^!` preserves `D^+_qc` (a step of GL26 Lemma 5.15)

`dplusQc_upperShriek`: for a compactification `c : f = p ∘ j` with Noetherian target, `p^×`
preserves `D^+_qc` (Stacks 0E56, AxiomMath's `quasicoherentDerivedRightAdjoint_boundedBelow`) and so
does `Lj^*` (`j` étale).  A separate, lightly importing file: the imports of the 5.15 assembly
disturb instance resolution for `IsBoundedBelow`.

Nothing is assumed: every input is an AxiomMath theorem.

## Main results

* `dplusQc_upperShriek`: `f^!` preserves `D^+_qc`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **`f^!` preserves `D^+_qc`**: for a compactification `c : f = p ∘ j` with Noetherian target,
`p^×` preserves `D^+_qc` (Stacks 0E56) and so does `Lj^*` (`j` étale). -/
theorem dplusQc_upperShriek {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXN : IsNoetherian B S hS hZ X.1) (E : (Spaces.Dqc X).FullSubcategory)
    (hE : DplusQc X E.obj) : DplusQc Y ((upperShriek c hXN.1 hXN.2.1).obj E).obj := by
  have hN := isNoetherian_of_isProper' hZ c.p hXN c.isProper_p
  have hb : DerivedCategoryB.IsBoundedBelow
      ((upperTimes c.p (pQcqs hZ c hXN.1 hXN.2.1)).obj E).obj :=
    (quasicoherentDerivedRightAdjoint_boundedBelow hZ c.p hN.1 hN.2.1 hXN.2.1 hXN.1).1 E hE.1
  exact ⟨isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale c.j
    (isEtale_of_isOpenImmersion B S hS c.isOpenImmersion_j) _ hb,
    ((upperShriek c hXN.1 hXN.2.1).obj E).property⟩

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.dplusQc_upperShriek
