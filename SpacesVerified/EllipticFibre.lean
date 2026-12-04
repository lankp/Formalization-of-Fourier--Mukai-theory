/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.EndUnit
import Spaces.Elliptic.FibreField
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedCohomologyAlongRingMap

/-!
# The fibre of an elliptic fibration: global functions

Guisado Villalgordo–Lank (GL26), §11, proof of **Theorem 1.7**
(`thm:elliptic_fibration_autoequivalence`): the spherical-twist theorem is applied to `𝒪_C` on
the fibre `C` over a field, viewed as the algebraic space `h_W` represented by an object `W` of the
big fppf site.  This file transports the ring of global functions from the scheme to the space.

* `representedGlobalSectionsRingEquiv`: for `U` an object of the big fppf site over `S` with
  underlying scheme `T`, the ring `Γ(h_U, 𝒪)` of global sections of the structure sheaf of the
  small étale site of `h_U` is `Γ(T, 𝒪_T)`: evaluate at the identity chart (a terminal object),
  restrict to the open `⊤`, and identify `Γ(⊤, 𝒪)` with `Γ(T, 𝒪_T)`.
  `structureMap_representedGlobalSectionsRingEquiv` is the compatibility AxiomMath's
  `representedCohomologyAssociatedModuleIsoAlong` asks for (`hψρ`), so that comparison applies
  with `A = Γ(T, 𝒪_T)` (`representedGlobalSectionsRingEquiv_compat`).
* `globalFunctionsIsField_of_isField`: `Spaces.Elliptic.GlobalFunctionsIsField h_U` when `Γ(T, 𝒪_T)`
  is a
  field;
* `globalFunctionsIsField_of_isGenusOneCurve`: in particular when `T` is a proper genus-one curve
  over a field (`Elliptic.IsGenusOneCurve.isIso_globalSections`, Stacks 0BUG).

Uses AxiomMath's comparison of the small étale sites of `h_U` and `T`
(`StacksFrontier/AlgebraicGeometry/Spaces/RepresentedCohomologyAlongRingMap.lean`).

## Main results

* `bijective_globalSectionEval_of_isTerminal`: Evaluation of global sections of a sheaf of rings at
  a terminal object is bijective..
* `map_op_map_op_of_isTerminal`: Restricting along `f : Y ⟶ X` and then `g : X ⟶ Y` is the identity
  when `X` is terminal.
* `representedIdChartTopRingEquiv`: Restriction from the image of the identity chart to the open `⊤`
  in the small étale site of the scheme `T` …
* `representedGlobalSectionsRingEquiv`: `Γ(h_U, 𝒪) ≅ Γ(T, 𝒪_T)` as rings.
* `structureMap_representedGlobalSectionsRingEquiv`: The ring isomorphism
  `representedGlobalSectionsRingEquiv`, read through the structure map of the small étale …
* `representedGlobalSectionsRingEquiv_compat`: The compatibility `hψρ` of AxiomMath's
  `representedCohomologyAssociatedModuleIsoAlong`.
* `globalFunctionsIsField_of_isField`: `Γ(h_U, 𝒪)` is a field when `Γ(T, 𝒪_T)` is..
* `globalFunctionsIsField_of_isGenusOneCurve`: The global functions of a proper genus-one curve, as
  an algebraic space, form a field.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

universe u v w

/-- **Evaluation of global sections of a sheaf of rings at a terminal object is bijective.** -/
theorem bijective_globalSectionEval_of_isTerminal {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) {V : C} (hV : IsTerminal V) :
    Function.Bijective (Stacks.Cohomology.SiteModules.globalSectionEval R (op V)) := by
  have key : ∀ (s : Stacks.Cohomology.SiteModules.GlobalSectionRing R) (X : Cᵒᵖ),
      s.1 X = R.obj.map (hV.from X.unop).op (s.1 (op V)) := fun s X =>
    (s.2 (hV.from X.unop).op).symm
  refine ⟨fun s t h => Subtype.ext (funext fun X => ?_), fun r => ?_⟩
  · rw [key s X, key t X]
    exact congrArg _ h
  · refine ⟨⟨fun X => R.obj.map (hV.from X.unop).op r, fun {X Y} g => ?_⟩, ?_⟩
    · have hg : (hV.from X.unop).op ≫ g = (hV.from Y.unop).op :=
        Quiver.Hom.unop_inj (hV.hom_ext _ _)
      change (R.obj.map (hV.from X.unop).op ≫ R.obj.map g) r = _
      rw [← Functor.map_comp, hg]
    · change R.obj.map (hV.from V).op r = r
      rw [hV.hom_ext (hV.from V) (𝟙 V), op_id, CategoryTheory.Functor.map_id]
      rfl

/-- Restricting along `f : Y ⟶ X` and then `g : X ⟶ Y` is the identity when `X` is terminal. -/
theorem map_op_map_op_of_isTerminal {C : Type v} [Category.{w} C] (P : Cᵒᵖ ⥤ RingCat.{u})
    {X Y : C} (hX : IsTerminal X) (f : Y ⟶ X) (g : X ⟶ Y) (x : P.obj (op X)) :
    P.map g.op (P.map f.op x) = x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hX.hom_ext (g ≫ f) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)

/-- Restriction from the image of the identity chart to the open `⊤` in the small étale site of
the scheme `T` underlying `U`, as a ring isomorphism: both objects are terminal. -/
def representedIdChartTopRingEquiv :
    (representedSchemeStructureSheaf B S hS U).obj.obj
        (op ((representedSmallEtaleEquivalence B S hS U).functor.obj (idChart B S hS U))) ≃+*
      (representedSchemeStructureSheaf B S hS U).obj.obj
        (op (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⊤)) where
  toFun := (representedSchemeStructureSheaf B S hS U).obj.map
    (representedTopToIdChartAlong B S hS U).op
  invFun := (representedSchemeStructureSheaf B S hS U).obj.map
    (representedIdChartToTopAlong B S hS U).op
  left_inv x := map_op_map_op_of_isTerminal _
    (isTerminal_representedSmallEtaleEquivalence_functor_obj_idChartAlong B S hS U) _ _ x
  right_inv x := map_op_map_op_of_isTerminal _
    (_root_.AlgebraicGeometry.SmallEtale.isTerminalOpensObjTop (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property) _ _ x
  map_mul' := map_mul _
  map_add' := map_add _

/-- **`Γ(h_U, 𝒪) ≅ Γ(T, 𝒪_T)` as rings**, for `U` an object of the big fppf site over `S` with
underlying scheme `T`: evaluation at the terminal identity chart, restriction to the open `⊤`, and
`Γ(⊤, 𝒪) ≅ Γ(T, 𝒪_T)`. -/
def representedGlobalSectionsRingEquiv :
    Stacks.Cohomology.SiteModules.GlobalSectionRing (representedStructureRingSheaf B S hS U) ≃+*
      Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
  (RingEquiv.ofBijective _ (bijective_globalSectionEval_of_isTerminal
      (representedStructureRingSheaf B S hS U) (isTerminal_idChart B S hS U))).trans
    ((representedIdChartTopRingEquiv U).trans
      (Scheme.Opens.topIso (⊤ : ((BigFppfOver.toScheme B S hS).obj
          U).Opens)).commRingCatIsoToRingEquiv)

/-- The ring isomorphism `representedGlobalSectionsRingEquiv`, read through the structure map of
the small étale site of `T` at `⊤`, is evaluation at the identity chart followed by restriction. -/
theorem structureMap_representedGlobalSectionsRingEquiv
    (s : Stacks.Cohomology.SiteModules.GlobalSectionRing (representedStructureRingSheaf B S hS U)) :
    (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).hom.app (op ⊤)
        (representedGlobalSectionsRingEquiv U s) =
      (representedSchemeStructureSheaf B S hS U).obj.map
        (representedTopToIdChartAlong B S hS U).op
        ((Stacks.Cohomology.SiteModules.globalSectionEval (representedStructureRingSheaf B S hS U)
          (op (idChart B S hS U))) s) :=
  (Scheme.Opens.topIso (⊤ : ((BigFppfOver.toScheme B S hS).obj U).Opens)).hom_inv_id_apply _

/-- **The compatibility `hψρ` of AxiomMath's `representedCohomologyAssociatedModuleIsoAlong`** for
`A = Γ(T, 𝒪_T)`, `ψ` the inverse of `representedGlobalSectionsRingEquiv` and `ρ` the identity. -/
theorem representedGlobalSectionsRingEquiv_compat (a : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (representedSchemeStructureSheaf B S hS U).obj.map
        (representedTopToIdChartAlong B S hS U).op
        ((Stacks.Cohomology.SiteModules.globalSectionEval (representedStructureRingSheaf B S hS U)
          (op (idChart B S hS U))) ((representedGlobalSectionsRingEquiv U).symm a)) =
      (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).hom.app (op ⊤) a := by
  rw [← structureMap_representedGlobalSectionsRingEquiv, RingEquiv.apply_symm_apply]

/-- **`Γ(h_U, 𝒪)` is a field when `Γ(T, 𝒪_T)` is.** -/
theorem globalFunctionsIsField_of_isField
    (h : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    Spaces.Elliptic.GlobalFunctionsIsField
      (⟨yoneda.obj U, AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S
          hS) :=
  MulEquiv.isField h (representedGlobalSectionsRingEquiv U).toMulEquiv

/-- **The global functions of a proper genus-one curve, as an algebraic space, form a field**: for
`π : T ⟶ Spec k` proper with `T` geometrically integral (`Elliptic.IsGenusOneCurve`),
`Γ(h_T, 𝒪) ≅ Γ(T, 𝒪_T) ≅ k` (Stacks 0BUG, `Elliptic.IsGenusOneCurve.isIso_globalSections`). -/
theorem globalFunctionsIsField_of_isGenusOneCurve {k : Type u} [Field k]
    (π : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [IsProper π]
    (h : Spaces.Elliptic.IsGenusOneCurve π) :
    Spaces.Elliptic.GlobalFunctionsIsField
      (⟨yoneda.obj U, AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S
          hS) :=
  haveI := h.isIso_globalSections
  globalFunctionsIsField_of_isField U (MulEquiv.isField (Field.toIsField k)
    (asIso ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop)).symm.commRingCatIsoToRingEquiv.toMulEquiv)

end RelativeFM.SpacesVerified
