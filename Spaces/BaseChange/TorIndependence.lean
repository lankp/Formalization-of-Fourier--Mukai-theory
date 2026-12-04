/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChange.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence

/-!
# Tagged AxiomMath inputs: Tor independent base change (Stacks 08IR, 08IP)

Three tagged AxiomMath inputs on Tor independence of algebraic spaces, used by GL26 §7.2
(`sec:base_change_morphisms`, through `Spaces/Mates/Inputs.lean`, which imports this module) and by
LP26 Lemma 5.7 (`lem:qcqs_open_pushforward`, `Spaces/LP26/OpenPushforward.lean`).  Conventions of
`Spaces/AxiomMathInputs.lean` (CLAUDE.md rule 2, `results/STACKS_POLICY.md`): each input is a
`Prop` whose statement is the AxiomMath statement verbatim, discharged in `SpacesVerified` by the
AxiomMath declaration named in its docstring.

* `Tag08IRInput` — Stacks: 08IR; AxiomMath declaration:
  `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`; AxiomMath file:
  `Spaces/SmallEtaleDerivedTorIndependentBaseChange.lean`
* `TorIndependentOfFlatInput` — Stacks: (a flat morphism is Tor independent of every morphism; cf.
  08IP); AxiomMath declaration: `AlgebraicGeometry.Space.torIndependent_of_isFlat_left`; AxiomMath
  file: `Spaces/Perfect/ProperFlatSingleDegreeRankLocus.lean`
* `TorIndependentSymmInput` — Stacks: (08IP is symmetric); AxiomMath declaration:
  `AlgebraicGeometry.Space.TorIndependent.symm`; AxiomMath file: `Spaces/TorIndependenceComp.lean`

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)

Tor independence of two algebraic spaces over a third (Stacks 08IP) is AxiomMath's *definition*
`AlgebraicGeometry.Space.TorIndependent`
(module `StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence`).  The three inputs live in
their own module, importing only that definition and `Spaces/BaseChange/Inputs.lean`, so that
they can be used without the other imports of `Spaces/Mates/Inputs.lean`.  They keep the namespace
`RelativeFM.Spaces.Mates`.

**Spelling.**  As in `Spaces/BaseChange/Inputs.lean`: `smallEtaleDerivedModuleBaseChangeMap B S hS
f g f' g' sq.w E` is written out by its body `Stacks.CategoryTheory.BaseChange.map …` with
`smallEtaleDerivedModulePullbackCompIso` written `moduleCompIso`, `QcohDerived B S hS X` is
`Dqc X`, and the `Spaces` names `D`, `pull`, `pullPushAdj` stand for the AxiomMath declarations of
which they are abbreviations.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08IR** (Tor independent base change) for algebraic spaces: for a cartesian square
`g' ≫ f = f' ≫ g` with `f : X ⟶ Y` quasi-compact and quasi-separated and `X`, `Y'` Tor
independent over `Y`, the base change map `Lg^* Rf_* E ⟶ Rf'_* L(g')^* E` is an isomorphism for
every `E ∈ D_qc(X)`.  AxiomMath:
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`
(`Spaces/SmallEtaleDerivedTorIndependentBaseChange.lean`), verbatim, with
`smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E` written out by its body as in
`BaseChange.FlatBaseChangeInput`, and `QcohDerived B S hS X` by `Dqc X`. -/
def Tag08IRInput : Prop :=
  ∀ {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (sq : IsPullback g' f' f g) (_hfqc : IsQuasiCompact B S hS f.hom)
    (_hfqs : IsQuasiSeparated B S hS f.hom)
    (_hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)
    (E : D B S hS X) (_hE : Dqc X E),
    IsIso (Stacks.CategoryTheory.BaseChange.map (pullPushAdj f) (pullPushAdj f')
      (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w)) E)

/-- **A flat morphism is Tor independent of every morphism into its target** (Stacks 08IP).
AxiomMath: `AlgebraicGeometry.Space.torIndependent_of_isFlat_left`
(`Spaces/Perfect/ProperFlatSingleDegreeRankLocus.lean`), verbatim. -/
def TorIndependentOfFlatInput : Prop :=
  ∀ {X Y' Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (_hf : IsFlat B S hS f.hom),
    TorIndependent X.2 Y'.2 Y.2 f.hom g.hom

/-- **Tor independence is symmetric** (Stacks 08IP).  AxiomMath:
`AlgebraicGeometry.Space.TorIndependent.symm` (`Spaces/TorIndependenceComp.lean`), verbatim. -/
def TorIndependentSymmInput : Prop :=
  ∀ {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    {hG : IsAlgebraicSpace B S hS G} {hH : IsAlgebraicSpace B S hS H} {f : F ⟶ H} {g : G ⟶ H}
    (_h : TorIndependent hF hG hH f g), TorIndependent hG hF hH g f

end RelativeFM.Spaces.Mates
