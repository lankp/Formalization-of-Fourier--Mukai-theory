/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.EllipticFibre
import Spaces.Elliptic.EndPullback
import StacksFrontier.AlgebraicGeometry.Spaces.StructureSharpGlobalFunctions
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleStructureMapComp
import StacksFrontier.AlgebraicGeometry.Spaces.ProperNormalIntegralChart
import StacksFrontier.AlgebraicGeometry.Quot.CurvesH01Inputs

/-!
# GL26 Theorem 1.7, fibre statement S5′: the structure map generates the global functions

Guisado Villalgordo–Lank (GL26), §11, proof of **Theorem 1.7**
(`thm:elliptic_fibration_autoequivalence`): `structureMapGenerates :
Elliptic.StructureMapGeneratesStatement`.  For a representative `Spec k ⟶ X` of a point and
`π : W ⟶ Spec k` a proper genus-one curve, with `g = schemeSpaceMap π` and
`g^♯ : 𝒪_{Spec k} ⟶ g_*𝒪_W`, every endomorphism `m` of `𝒪_W` satisfies `s₀ ≫ g^♯ = g^♯ ≫ g_*m`
for an endomorphism `s₀` of `𝒪_{Spec k}`.  Hence S5, `structureEndPullback :
Elliptic.StructureEndPullbackStatement` (`Elliptic.structureEndPullbackStatement_of`).

## Main results

* `unit_hom_ext_of_isTerminal`: Maps out of the unit module are determined at a terminal object.
* `surjective_structureMapApp_of_surjective`: The comparison of the structure map at an identity
  chart is onto when pullback of global functions is.
* `surjective_terminalChartPullback_schemeSpaceMap`: Pullback of functions from an identity chart of
  `h_{U₀}` to `h_W` is onto when `π^♯` is.
* `surjective_fSharp_app`: The structure map of the small étale ringed topoi is onto at a chart
  where `structureMapApp` is.
* `structureMapGenerates`: S5′ (GL26 Theorem 1.7, `thm:elliptic_fibration_autoequivalence`, the
  endomorphisms of `𝒪_W` on the fibre come …
* `structureEndPullback`: S5 (GL26 Theorem 1.7, `thm:elliptic_fibration_autoequivalence`).

## Proof

Maps out of the unit module of the small étale site of `Spec k` are determined by the image of
`1` at the identity chart `V₀`, a terminal object (`unit_hom_ext_of_isTerminal`).  At `V₀`, `g^♯`
is surjective (`surjective_fSharp_app`): it is the structure map of Stacks 03G8, which
at the identity chart is the comparison `𝒪(V₀) ⟶ lim 𝒪_W` of AxiomMath's `structureMapApp`; that
comparison is onto when pullback of functions `Γ(Spec k) ⟶ H⁰(h_W, 𝒪)` is
(`surjective_structureMapApp_of_surjective`), and the latter is `π^♯ : k ⟶ Γ(W, 𝒪_W)` (AxiomMath's
`globalFunctionsMap_eq_terminalChartPullback`,
`globalFunctionsYonedaRingEquiv_globalFunctionsMap_schemeSpaceMap`),
an isomorphism by Stacks 0BUG (7) (`Elliptic.IsGenusOneCurve.isIso_globalSections`).  So the
image `τ` of `1` under `g^♯ ≫ g_*m` is `g^♯(c₀)`, and `s₀` is multiplication by the global section
with value `c₀` at `V₀`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

universe u v w

/-- **Maps out of the unit module are determined at a terminal object**: two maps
`𝒪 ⟶ M` agree if they agree on `1` at a terminal object of the site. -/
theorem unit_hom_ext_of_isTerminal {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{u} R} {V : C} (hV : IsTerminal V)
    (α β : SheafOfModules.unit R ⟶ M)
    (h : (α.val.app (op V)).hom (1 : R.obj.obj (op V)) =
      (β.val.app (op V)).hom (1 : R.obj.obj (op V))) :
    α = β := by
  apply M.unitHomEquiv.injective
  refine Subtype.ext (funext fun X => ?_)
  rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe]
  have key : ∀ γ : SheafOfModules.unit R ⟶ M, (γ.val.app X).hom (1 : R.obj.obj X) =
      M.val.presheaf.map (hV.from X.unop).op ((γ.val.app (op V)).hom (1 : R.obj.obj (op V))) :=
      fun γ => by
    have hn := ConcreteCategory.congr_hom (γ.val.naturality (hV.from X.unop).op)
      (1 : R.obj.obj (op V))
    refine Eq.trans ?_ hn
    exact congrArg (γ.val.app X).hom (map_one (R.obj.map (hV.from X.unop).op).hom).symm
  rw [key α, key β, h]

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The comparison of the structure map at an identity chart is onto when pullback of global
functions is**: for `f : X ⟶ Y` and a chart `V` of `Y` whose associated space is the identity,
`structureMapApp f V : 𝒪_Y(V) ⟶ lim 𝒪_X` is surjective if `terminalChartPullback f V` is. -/
theorem surjective_structureMapApp_of_surjective {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1) (hV : IsIso ((comparisonFunctor B S hS Y).obj V).1.hom)
    (hs : Function.Surjective (terminalChartPullback B S hS f V hV)) :
    Function.Surjective (structureMapApp B S hS f V) := by
  intro y
  let e := Types.isLimitEquivSections (chartIsLimit B S hS f V)
  let σ := e y
  let c : globalFunctions B S hS X.1 :=
    ⟨fun U => σ.val (terminalChartIndex B S hS f V hV U.unop), fun {U W} h => by
      have hσ := σ.property (StructuredArrow.homMk h (Quiver.Hom.unop_inj
        ((isTerminal_chartBaseChange_of_isIso B S hS f V hV).hom_ext _ _)) :
          terminalChartIndex B S hS f V hV U.unop ⟶ terminalChartIndex B S hS f V hV W.unop)
      exact hσ⟩
  obtain ⟨a, ha⟩ := hs c
  refine ⟨a, e.injective (Subtype.ext (funext fun j => ?_))⟩
  have hj : σ.val j = σ.val (terminalChartIndex B S hS f V hV j.right.unop) := by
    have hσ := σ.property (StructuredArrow.homMk (𝟙 j.right) (Quiver.Hom.unop_inj
      ((isTerminal_chartBaseChange_of_isIso B S hS f V hV).hom_ext _ _)) :
        j ⟶ terminalChartIndex B S hS f V hV j.right.unop)
    refine Eq.trans ?_ hσ
    exact (congrArg (fun φ => φ (σ.val j))
      ((structureSetSheaf B S hS X).obj.map_id j.right)).symm
  refine (chartProjection_app_apply B S hS f V j _).symm.trans ?_
  refine (chartProjection_structureMapApp B S hS f V j a).trans ?_
  refine (chartPullback_terminalChartIndex B S hS f V hV j a).trans ?_
  exact (congrFun (congrArg Subtype.val ha) j.right).trans hj.symm

/-- **Pullback of functions from an identity chart of `h_{U₀}` to `h_W` is onto when `π^♯` is**:
for `π : W ⟶ U₀` in the site, `terminalChartPullback (schemeSpaceMap π)` at the identity chart of
`U₀` is `π^♯ : Γ(U₀) ⟶ Γ(W)` read through `Γ(h_W, 𝒪) = Γ(W, 𝒪_W)` (AxiomMath's
`globalFunctionsMap_eq_terminalChartPullback` and
`globalFunctionsYonedaRingEquiv_globalFunctionsMap_schemeSpaceMap`). -/
theorem surjective_terminalChartPullback_schemeSpaceMap {U₀ W : BigFppfOver B S hS} (π : W ⟶ U₀)
    (hπ : Function.Surjective ((BigFppfOver.toScheme B S hS).map π).appTop.hom)
    (hV : IsIso ((comparisonFunctor B S hS ((schemeSpaceFunctor B S hS).obj U₀)).obj
      (idEtaleChart B S hS U₀)).1.hom) :
    Function.Surjective (terminalChartPullback B S hS (schemeSpaceMap π)
      (idEtaleChart B S hS U₀) hV) := by
  intro c
  obtain ⟨r, hr⟩ := hπ (globalFunctionsYonedaRingEquiv B S hS W c)
  let s := (globalFunctionsYonedaRingEquiv B S hS U₀).symm r
  refine ⟨globalFunctionsYonedaRingEquiv B S hS U₀ s, ?_⟩
  refine (globalFunctionsMap_eq_terminalChartPullback B S hS U₀ (schemeSpaceMap π) hV
    s).symm.trans ?_
  apply (globalFunctionsYonedaRingEquiv B S hS W).injective
  refine (globalFunctionsYonedaRingEquiv_globalFunctionsMap_schemeSpaceMap π s).trans ?_
  refine Eq.trans ?_ hr
  exact congrArg _ (RingEquiv.apply_symm_apply _ r)

/-- **The structure map of the small étale ringed topoi is onto at a chart where `structureMapApp`
is**: `f^♯ : 𝒪_Y(V) ⟶ (f_*𝒪_X)(V)` is AxiomMath's `structureMapApp f V` followed by the
Kan-extension comparison, a bijection (as in AxiomMath's `bijective_structureMapApp`). -/
theorem surjective_fSharp_app {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1) (hs : Function.Surjective (structureMapApp B S hS f V)) :
    Function.Surjective ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app (op V)).hom := by
  have key : ∀ a, ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app (op V)).hom a =
      ((smallEtaleDirectImageRanIso B S hS f).inv.app (structureSetSheaf B S hS X)).hom.app (op V)
        (structureMapApp B S hS f V a) := fun a =>
    congrArg (fun φ => φ.hom.app (op V) a) (forgetRing_map_fSharp B S hS f)
  set i := (smallEtaleDirectImageRanIso B S hS f).symm.app (structureSetSheaf B S hS X)
  have h2 : Function.Bijective (fun b => i.hom.hom.app (op V) b) :=
    ConcreteCategory.bijective_of_isIso (i.hom.hom.app (op V))
  intro y
  obtain ⟨b, hb⟩ := h2.2 y
  obtain ⟨a, rfl⟩ := hs b
  exact ⟨a, (key a).trans hb⟩

/-- **S5′** (GL26 Theorem 1.7, `thm:elliptic_fibration_autoequivalence`, the endomorphisms of
`𝒪_W` on the fibre come from the base point): `Elliptic.StructureMapGeneratesStatement`, proved
(module docstring). -/
theorem structureMapGenerates : Spaces.Elliptic.StructureMapGeneratesStatement B S hS := by
  intro X x W π hπ hprop m
  let U₀ := x.siteObject B S hS X.1
  let φ := smallEtaleRingedToposHom B S hS (schemeSpaceMap π)
  let V₀ := idEtaleChart B S hS U₀
  have hT : IsTerminal V₀ := isTerminalIdEtaleChart B S hS U₀
  have hV : IsIso
      ((comparisonFunctor B S hS ((schemeSpaceFunctor B S hS).obj U₀)).obj V₀).1.hom := by
    change IsIso (𝟙 ((schemeSpaceFunctor B S hS).obj U₀)); infer_instance
  have hiso := hπ.isIso_globalSections
  have : IsIso ((BigFppfOver.toScheme B S hS).map π).appTop :=
    IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of x.carrier)).inv _
  have hsurj : Function.Surjective ((BigFppfOver.toScheme B S hS).map π).appTop.hom :=
    (ConcreteCategory.bijective_of_isIso ((BigFppfOver.toScheme B S hS).map π).appTop).2
  have hC := surjective_fSharp_app B S hS (schemeSpaceMap π) V₀
    (surjective_structureMapApp_of_surjective B S hS (schemeSpaceMap π) V₀ hV
      (surjective_terminalChartPullback_schemeSpaceMap B S hS π hsurj hV))
  obtain ⟨c₀, hc₀⟩ := hC (((RingedToposHom.unitStructureMap φ ≫
    φ.pushforwardModules.map m).val.app (op V₀)).hom
      (1 : (ringedToposStructureRingSheaf B S hS x.space).obj.obj (op V₀)))
  obtain ⟨a, ha⟩ := (bijective_globalSectionEval_of_isTerminal
    (ringedToposStructureRingSheaf B S hS x.space) hT).2 c₀
  refine ⟨Spaces.Elliptic.smulHom _ a (SheafOfModules.unit _), ?_⟩
  refine unit_hom_ext_of_isTerminal hT _ _ ?_
  have h1 : ((Spaces.Elliptic.smulHom _ a (SheafOfModules.unit _)).val.app (op V₀)).hom
      (1 : (ringedToposStructureRingSheaf B S hS x.space).obj.obj (op V₀)) = c₀ :=
    (mul_one _).trans ha
  change ((RingedToposHom.unitStructureMap φ).val.app (op V₀)).hom
    (((Spaces.Elliptic.smulHom _ a (SheafOfModules.unit _)).val.app (op V₀)).hom
      (1 : (ringedToposStructureRingSheaf B S hS x.space).obj.obj (op V₀))) = _
  rw [h1]
  exact (RingedToposHom.unitStructureMap_val_app φ (op V₀) c₀).trans hc₀

/-- **S5** (GL26 Theorem 1.7, `thm:elliptic_fibration_autoequivalence`): every endomorphism of
`𝒪_W` in `D(W)` on the fibre is `Lg^*` of an endomorphism of `𝒪_{Spec k}`
(`Elliptic.StructureEndPullbackStatement`), from S5′ by
`Elliptic.structureEndPullbackStatement_of`. -/
theorem structureEndPullback : Spaces.Elliptic.StructureEndPullbackStatement B S hS :=
  Spaces.Elliptic.structureEndPullbackStatement_of (structureMapGenerates B S hS)

end RelativeFM.SpacesVerified
