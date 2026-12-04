/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Perfectness.Proposition
import StacksFrontier.AlgebraicGeometry.Spaces.Properness.ProperSupport
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModules

/-!
# Tagged AxiomMath inputs for GL26 Lemma 5.7 and §6 (`sec:properness`)

Guisado Villalgordo–Lank (GL26), **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`) and §6
(`sec:properness`): the AxiomMath/Stacks theorems that `Spaces/Properness/` uses, that the import
list does not provide and that are not already tagged elsewhere in the tree.  Each is a `Prop`
whose statement is AxiomMath's verbatim (conventions of `Spaces/AxiomMathInputs.lean`, CLAUDE.md
rule 2, `results/STACKS_POLICY.md`); `SpacesVerified` discharges each by the AxiomMath
declaration named in its docstring.

* `Tag08IKInput` — Stacks: 08IK; AxiomMath declaration:
  `AlgebraicGeometry.Space.isPseudoCoherent_iff_isCoherent_homology`; AxiomMath file:
  `Spaces/PseudoCoherent/PseudoCoherentIffCoherentHomology.lean`
* `Tag08GKInput` — Stacks: 08GK; AxiomMath declaration:
  `AlgebraicGeometry.Space.derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport`;
  AxiomMath file: `Spaces/Perfect/DerivedPushforwardCoherentProperSupport.lean`
* `ProperFiniteTypeSupportInput` — Stacks: 0CZD, 0CZI (cf. 07TZ); AxiomMath declaration:
  `AlgebraicGeometry.Space.hasProperSupport_toSheaf_of_isProper`; AxiomMath file:
  `Spaces/Properness/ProperMorphismSupport.lean`
* `CoherentFiniteTypeInput` — Stacks: — (coherent ⇒ finite type; cf. 01BV, 07UA); AxiomMath
  declaration: `AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite`; AxiomMath file:
  `Spaces/CoherentStalkLocalProperties.lean`
* `PerfectTensorPseudoCoherentInput` — Stacks: 09J9 (2), perfect factor; AxiomMath declaration:
  `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect`; AxiomMath file:
  `Spaces/Perfect/SmallEtalePerfectTensorPseudoCoherent.lean`

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)  The five
AxiomMath files lie outside the import closure of `Spaces`; their closures contain
`MilnorPatching.Relative`, so the discharge belongs to the full `SpacesVerified` build.

Imported instead (the definition modules `Spaces/Properness/ProperSupport.lean`, for
`HasProperSupport`, and `Spaces/CoherentModules.lean`, for `IsCoherent`/`isCoherent`, add 18
AxiomMath modules to the closure, free of `MilnorPatching.Relative`;
`scripts/axiommath/spaces-imports.txt`).

**Spelling.**  As in `Spaces/LP26/Inputs.lean`, AxiomMath's `B.contains_terminal` is bound as
`hZ`/`hTop`.  `ProperFiniteTypeSupportInput` and `CoherentFiniteTypeInput` are AxiomMath's
statements at the module universe `m = u` (the only one used here; the discharge is the same
declaration at that universe).  `PerfectTensorPseudoCoherentInput` writes AxiomMath's
`spaceDerivedCategory B S hS Z` (an `abbrev` for the standard model
`DerivedCategory (Modules B S hS Z.1 Z.2)`, `Spaces/SpaceDerivedCategory.lean`) and
`spaceIsPerfect B S hS Z E` (an `abbrev` for `(smallEtaleRingedSite B S hS Z.1 Z.2).IsPerfect E`)
by their bodies; both modules are outside the closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DerivedCategoryB

namespace RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08IK** for algebraic spaces: on a Noetherian algebraic space `X`, an object `E` of
`D_qc(X)` is pseudo-coherent iff it lies in `D^-_Coh(X)`: its cohomology sheaves vanish in high
degrees and are all coherent.  AxiomMath:
`AlgebraicGeometry.Space.isPseudoCoherent_iff_isCoherent_homology hZ X hX E`
(`Spaces/PseudoCoherent/PseudoCoherentIffCoherentHomology.lean`), verbatim.

Not the same AxiomMath theorem as `LP26.Tag08IKInput` (`isPseudoCoherent_iff_of_isNoetherian`,
`Spaces/LP26/Inputs.lean`): here `E` is an object of AxiomMath's `QuasicoherentDerivedCategory` of
an object `X` of `AlgebraicSpaces`, and coherence of a cohomology sheaf is AxiomMath's
`Space.IsCoherent` (Stacks 07U7, modules on an algebraic space); there `E` is an object of
`D(𝒪_F)` with a proof of quasi-coherence of its cohomology, boundedness above is
`DerivedCategoryB.IsBoundedAbove`, and coherence is `SheafOfModules.IsCoherentOnSite` on the small
étale site.  Both are Stacks 08IK; each is kept verbatim (CLAUDE.md, tagged inputs). -/
def Tag08IKInput : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (_hX : IsNoetherian B S hS hZ X.1)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2),
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E.obj ↔
      (∃ b : ℤ, ∀ i : ℤ, b < i →
          IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
            E.obj)) ∧
        ∀ i : ℤ, IsCoherent B S hS X.1 X.2
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E.obj)

section Pushforward

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules

/-- **Stacks 08GK** for algebraic spaces: let `f : X ⟶ Y` be locally of finite type with `Y`
Noetherian, and `E ∈ D^b_Coh(𝒪_X)` such that the support of every `Hⁱ(E)` is proper over `Y`.
Then `Rf_*E ∈ D^b_Coh(𝒪_Y)`.  AxiomMath:
`AlgebraicGeometry.Space.derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport
hTop f hf hY E hE hsupp` (`Spaces/Perfect/DerivedPushforwardCoherentProperSupport.lean`),
verbatim. -/
def Tag08GKInput : Prop :=
  ∀ (hTop : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsLocallyOfFiniteType B S hS f.hom) (_hY : IsNoetherian B S hS hTop Y.1)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (_hE : derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2) E)
    (_hsupp : ∀ i : ℤ, HasProperSupport B S hS X.2 Y.2 f.hom hf
      ((SheafOfModules.toSheaf _).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E))),
    derivedCategoryBBounded (isCoherent.{u, u} B S hS Y.1 Y.2)
      ((Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E)

end Pushforward

/-- **A finite type module has proper support along a proper morphism** (Stacks 0CZD, 0CZI; the
support of a finite type module is closed, Stacks 07TZ): if `f : X ⟶ Y` is proper, every finite
type `𝒪_X`-module has support proper over `Y`.  AxiomMath:
`AlgebraicGeometry.Space.hasProperSupport_toSheaf_of_isProper B S hS hX hY f hf hproper F`
(`Spaces/Properness/ProperMorphismSupport.lean`), verbatim at the module universe `m = u`. -/
def ProperFiniteTypeSupportInput : Prop :=
  ∀ {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (_hproper : IsProper B S hS f) (F : Space.Modules.{u, u} B S hS X hX)
    [SheafOfModules.IsFiniteTypeOnSite F],
    HasProperSupport B S hS hX hY f hf ((SheafOfModules.toSheaf _).obj F)

/-- **A coherent module is of finite type** on the small étale site of an algebraic space (part of
the definition of coherence, Stacks 01BV, 07UA, read on the site).  AxiomMath:
`AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite B S hS X M`
(`Spaces/CoherentStalkLocalProperties.lean`), verbatim at the module universe `m = u`. -/
def CoherentFiniteTypeInput : Prop :=
  ∀ (X : AlgebraicSpaces B S hS) (M : Space.Modules.{u, u} B S hS X.1 X.2)
    [SheafOfModules.IsCoherentOnSite M], SheafOfModules.IsFiniteTypeOnSite M

/-- **`E ⊗^L K` is pseudo-coherent for `E` perfect and `K` pseudo-coherent** (Stacks 09J9 (2)
with a perfect first factor, on the small étale site).  AxiomMath:
`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect E K hE hK`
(`Spaces/Perfect/SmallEtalePerfectTensorPseudoCoherent.lean`), verbatim, with
`spaceDerivedCategory` and `spaceIsPerfect` written out by their bodies (module docstring). -/
def PerfectTensorPseudoCoherentInput : Prop :=
  ∀ {Z : AlgebraicSpaces B S hS} (E K : DerivedCategory (Space.Modules.{u, u} B S hS Z.1 Z.2))
    (_hE : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPerfect E)
    (_hK : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent K),
    (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent
      (((smallEtaleDerivedTensor B S hS Z).obj E).obj K)

end RelativeFM.Spaces.Properness
