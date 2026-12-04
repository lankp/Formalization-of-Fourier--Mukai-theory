/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.SphericalFibre
import Spaces.Elliptic.FibreCohomology
import Spaces.Elliptic.Central
import Spaces.Elliptic.FibreField
import Spaces.Elliptic.FibreGlobalFunctions
import Spaces.Elliptic.FibreGorenstein

/-!
# GL26 Theorem 1.7: the fibres of an elliptic fibration are spherical

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`), first paragraph of the proof, and
Reminder 11.2 (`rem:elliptic_fibration`): the reduction of `EllipticFibreStatement`
(`Spaces/Elliptic/SphericalFibre.lean`), the fibre premise of
`isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre`, to statements about
a proper curve of genus one over a field.

* `StructureEndPullbackStatement` (S5): on a proper genus-one curve `π : W ⟶ Spec k` over a
  field-valued point, every endomorphism of `𝒪_W` in `D(𝒪_W)` is the pullback of an endomorphism of
  `𝒪_{Spec k}` (`H⁰(W, 𝒪_W) = k`, Stacks 0BUG (7), read in `D(𝒪)` with the pullback functor);
* `isSphericalFibre_schemeSpaceMap`: `IsSphericalFibre` for `π`, from S1
  (`StructureExtVanishingStatement`), S2 (`StructureExtOneStatement`), S4
  (`SerreVanishingStatement`) of `Spaces/Elliptic/FibreCohomology.lean`, S5, and
  `End(𝒪_W) = H⁰(W, 𝒪_W)` a field (`isIso_of_ne_zero`, `globalFunctionsIsField_of_isIso`);
* **`ellipticFibreStatement_of`**: `EllipticFibreStatement` from S1, S2, S4, S5.  The fibre is the
  algebraic space of the scheme `W` of Reminder 11.2 (`IsEllipticFibration.exists_fibre`), which is
  Gorenstein (`isGorenstein_of_fibre`), with its isomorphism to `Y ×_X Spec k`.

No finiteness statement on the fibre is needed: finiteness of `Hom(𝒪[n], F)` follows from Stacks
08GK and `FieldPointSplitStatement` (`Spaces/Elliptic/FibreTwist.lean`).

As in GL26, the representative of Reminder 11.2 is used as it is: a geometrically integral proper
curve over `k` has `H⁰ = k` (Stacks 0BUG), and S1, S2, S4, S5 hold over `k` itself.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **S5: endomorphisms of `𝒪_W` come from the base field**, on a proper curve of genus one
`π : W ⟶ Spec k` over a field-valued point `Spec k` of an algebraic space, seen as a morphism of
algebraic spaces: every `t : 𝒪_W ⟶ 𝒪_W` in `D(𝒪_W)` is `Lπ^*s` for an endomorphism `s` of
`𝒪_{Spec k}`, up to `Lπ^*𝒪_{Spec k} ≅ 𝒪_W` (`H⁰(W, 𝒪_W) = k`, Stacks 0BUG (7)). -/
def StructureEndPullbackStatement : Prop :=
  ∀ {X : AlgebraicSpaces B S hS} (x : Representative X) {W : BigFppfOver B S hS}
    (π : W ⟶ x.siteObject B S hS X.1),
    IsGenusOneCurve ((BigFppfOver.toScheme B S hS).map π) →
    IsProper ((BigFppfOver.toScheme B S hS).map π) →
    ∀ t : structureObj (schemeSpace W) ⟶ structureObj (schemeSpace W),
      ∃ s : structureObj x.space ⟶ structureObj x.space,
        t = (pullStructureIso (schemeSpaceMap π)).inv ≫ (pull (schemeSpaceMap π)).map s ≫
          (pullStructureIso (schemeSpaceMap π)).hom

/-- **The structure sheaf of a proper Gorenstein curve of genus one over a field is spherical**
(`IsSphericalFibre`), from S1, S2, S4 and S5. -/
theorem isSphericalFibre_schemeSpaceMap (h1 : StructureExtVanishingStatement B S hS)
    (h2 : StructureExtOneStatement B S hS) (h4 : SerreVanishingStatement B S hS)
    (h5 : StructureEndPullbackStatement B S hS) {X : AlgebraicSpaces B S hS}
    (x : Representative X) {W : BigFppfOver B S hS} (π : W ⟶ x.siteObject B S hS X.1)
    (hπ : IsGenusOneCurve ((BigFppfOver.toScheme B S hS).map π))
    (hprop : IsProper ((BigFppfOver.toScheme B S hS).map π))
    (hG : IsGorenstein ((BigFppfOver.toScheme B S hS).obj W)) :
    IsSphericalFibre (schemeSpaceMap π) where
  end_surjective := h5 x π hπ hprop
  isIso_of_ne_zero :=
    have := hπ.isIso_globalSections
    isIso_of_ne_zero (globalFunctionsIsField_of_isIso W ((BigFppfOver.toScheme B S hS).map π))
  exists_generator := h2 W ((BigFppfOver.toScheme B S hS).map π) hπ hprop
  eq_zero := h1 W ((BigFppfOver.toScheme B S hS).map π) hπ hprop
  orth := h4 x π hπ hprop hG

/-- **The fibres of an elliptic fibration are spherical** (`EllipticFibreStatement`), from S1, S2,
S4 and S5: at the representative `x : Spec k ⟶ X` of Reminder 11.2 the fibre is the algebraic
space of a proper Gorenstein `k`-curve `W` of genus one, isomorphic to `Y ×_X Spec k`. -/
theorem ellipticFibreStatement_of (h1 : StructureExtVanishingStatement B S hS)
    (h2 : StructureExtOneStatement B S hS) (h4 : SerreVanishingStatement B S hS)
    (h5 : StructureEndPullbackStatement B S hS) : EllipticFibreStatement B S hS := by
  intro hZ X Y f hf p _
  obtain ⟨x, hx, W, π, e, he, hprop, hgen⟩ := hf.exists_fibre p
  let e' : schemeSpace W ≅ pullback f x.hom := (ObjectProperty.fullyFaithfulι _).preimageIso e
  have he' : e'.hom ≫ pullback.snd f x.hom = schemeSpaceMap π := InducedCategory.hom_ext he
  refine ⟨x, schemeSpace W, e', hx, ?_⟩
  rw [he']
  exact isSphericalFibre_schemeSpaceMap h1 h2 h4 h5 x π hgen hprop
    (isGorenstein_of_fibre hf.isNoetherian_base hf.isProper hf.isGorenstein x π e he)

end RelativeFM.Spaces.Elliptic
