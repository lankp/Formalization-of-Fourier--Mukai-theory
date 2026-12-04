/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Statements.Notions
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.AffineArtinian
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.DescendingFiniteTypeLimitImage
import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Separated
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackBounded

/-!
# Tagged AxiomMath inputs for GL26 §3 (`sec:perfectness`)

The AxiomMath/Stacks theorems that `Spaces/Perfectness/Affine.lean` (GL26 Lemmas 3.1 `lem:23`
and 3.3 `lem:34`) and `Spaces/Perfectness/Proposition.lean` (GL26 Proposition 3.12
`prop:perfectness`) use and that the import list does not provide.  Each is a `Prop` whose
statement is AxiomMath's verbatim, with the conventions of `Spaces/AxiomMathInputs.lean`
(CLAUDE.md rule 2, `results/STACKS_POLICY.md`); `SpacesVerified` discharges each by the
AxiomMath declaration named in its docstring.

* `AffinePushforwardLEInput` — Stacks: 08D5 (2), affine case (073H); AxiomMath declaration:
  `AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom`; AxiomMath file:
  `Spaces/AffineDerivedPushforwardUpperBound.lean`
* `PushforwardGEInput` — Stacks: — (`Rf_*` is left t-exact); AxiomMath declaration:
  `AlgebraicGeometry.Space.isGE_obj_of_isRightDerivedFunctor_modulePushforward`; AxiomMath file:
  `Spaces/AffineDerivedPushforwardQuasicoherentCohomology.lean`
* `Tag068VInput` — Stacks: 068V on a quasi-compact space; AxiomMath declaration (in
  `AlgebraicGeometry.Space`):
  `isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology`;
  AxiomMath file: `Spaces/PseudoCoherent/SingleDegreeFreeFieldPoints.lean`
* `PerfectTensorGEInput` — Stacks: — (cf. 08G8, 0BCD); AxiomMath declaration:
  `AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect`; AxiomMath file:
  `Spaces/Perfect/DetectingBoundedBelow.lean`
* `PerfectTensorLEInput` — Stacks: — (cf. 08G8); AxiomMath declaration:
  `AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE`; AxiomMath
  file: `Spaces/Perfect/DetectingBoundedBelow.lean`

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`; "—": the
AxiomMath declaration carries no Stacks tag.)  The five AxiomMath files lie outside the import
closure of `Spaces`, and the closure of each contains `MilnorPatching.Relative`, so their
discharge belongs to the full `SpacesVerified` build (as for `Spaces.Tag08FAInput` and the
inputs of `Spaces/QuasiPerfect/Inputs.lean`).

Imported instead (their modules add 61 AxiomMath modules to the closure, free of
`MilnorPatching.Relative`; `scripts/axiommath/spaces-imports.txt`), so **not** inputs:

* **Stacks 09TF**, `AlgebraicGeometry.Space.isAffineHom_of_isArtinianRing`: a morphism from the
  spectrum of an Artinian ring (in particular a field) to a quasi-separated algebraic space is
  affine (`Spaces/Morphisms/AffineArtinian.lean`);
* an affine morphism of algebraic spaces is quasi-compact,
  `AlgebraicGeometry.Space.isQuasiCompact_of_isAffineHom'`
  (`Spaces/Limits/DescendingFiniteTypeLimitImage.lean`), and separated,
  `AlgebraicGeometry.Space.isSeparated_of_isAffineHom`
  (`Spaces/DescendingProperties/Separated.lean`);
* `Lf^*` is right t-exact, `AlgebraicGeometry.Space.isLE_smallEtaleDerivedModulePullback_obj`
  (`Spaces/SmallEtaleDerivedModulePullbackBounded.lean`).

Also used, from earlier waves: `Spaces.Tag08F4Input`, `Spaces.Tag08F5Input`,
`Spaces.Tag08FAInput` (`Spaces/AxiomMathInputs.lean`), `BaseChange.Tag08INInput` (the projection
formula, Stacks 08IN), `Conservative.AffinePushforwardConservativeInput`,
`QuasiPerfect.StructureSheafQcohInput`, `LP26.PerfectQcohInput`, `InternalHom.Tag0A8AInput`.

## Spelling

* The section variables `B S hS` of the AxiomMath files are bound by the `variable` line below;
  the other variables are bound in each statement, in AxiomMath's order.
* In `Tag068VInput`, AxiomMath's `p.toSpace` (`FieldValuedPoint.toSpace`,
  `Spaces/Perfect/DerivedFibreBettiNumbers.lean`, outside the import list) is written out by its
  body `ObjectProperty.homMk (yonedaEquiv.symm p.value)`, which is also the body of
  `Statements.Representative.hom`.
* The two derived-direct-image inputs are stated, as in AxiomMath, for an arbitrary total right
  derived functor `(Rf, α)` of the direct image of modules; `push f` is one
  (`Spaces/Perfectness/Affine.lean`, through `smallEtaleDerivedModulePushforwardIso`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The derived direct image along an affine morphism preserves upper bounds on `D_QCoh`**
(Stacks 08D5 (2) for an affine morphism, with no loss of degree by Stacks 073H): for `f`
affine, `E ∈ D(𝒪_X)` with quasi-coherent cohomology sheaves and `E ∈ D^{≤ b}`,
`Rf_*E ∈ D^{≤ b}`, for any total right derived functor `(Rf, α)` of the direct image.
AxiomMath: `AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom B S hS f hf
Rf α E hcoh b hE` (`Spaces/AffineDerivedPushforwardUpperBound.lean`), verbatim. -/
def AffinePushforwardLEInput : Prop :=
  ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (_hf : Space.IsAffineHom B S hS f.hom)
    (Rf : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (_hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E).IsQuasicoherentOnSite)
    (b : ℤ) (_hE : E.IsLE b), (Rf.obj E).IsLE b

/-- **`Rf_*` preserves lower cohomological bounds**, for every morphism of algebraic spaces and
every total right derived functor `(Rf, α)` of the direct image of modules.  AxiomMath:
`AlgebraicGeometry.Space.isGE_obj_of_isRightDerivedFunctor_modulePushforward B S hS f Rf α E a
hE` (`Spaces/AffineDerivedPushforwardQuasicoherentCohomology.lean`), verbatim. -/
def PushforwardGEInput : Prop :=
  ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (Rf : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) (a : ℤ) (_hE : E.IsGE a),
    (Rf.obj E).IsGE a

/-- **Stacks 068V on a quasi-compact algebraic space**: a pseudo-coherent `E ∈ D(𝒪_Y)` whose
derived fibres `Ly^*E` at all field-valued points `y` have no cohomology outside a fixed window
`[a, b]` is perfect.  AxiomMath:
`AlgebraicGeometry.Space.isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology
Y hqc E hE a b h` (`Spaces/PseudoCoherent/SingleDegreeFreeFieldPoints.lean`), verbatim, with
`p.toSpace` written out by its body (see "Spelling"). -/
def Tag068VInput : Prop :=
  ∀ (Y : AlgebraicSpaces B S hS) (_hqc : IsQuasiCompactSpace B S hS Y.1)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
    (_hE : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherent E) (a b : ℤ)
    (_h : ∀ (p : FieldValuedPoint B S hS Y.1) (i : ℤ), i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((smallEtaleDerivedModulePullback B S hS
          (ObjectProperty.homMk (yonedaEquiv.symm p.value) :
            schemeSpace (p.siteObject B S hS Y.1) ⟶ Y)).obj E))),
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect E

/-- **`P ⊗^L E` is bounded below uniformly in `E`** for a perfect `P` on a quasi-compact `X`:
there is `c` with `P ⊗^L E ∈ D^{≥ a + c}` whenever `E ∈ D^{≥ a}`.  AxiomMath:
`AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect hX P hP`
(`Spaces/Perfect/DetectingBoundedBelow.lean`), verbatim. -/
def PerfectTensorGEInput : Prop :=
  ∀ {X : AlgebraicSpaces B S hS} (_hX : IsQuasiCompactSpace B S hS X.1)
    (P : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (_hP : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) P),
    ∃ c : ℤ, ∀ (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) (a : ℤ), E.IsGE a →
      (((smallEtaleDerivedTensor B S hS X).obj P).obj E).IsGE (a + c)

/-- **`P ⊗^L E` is bounded above when `E` is**, for a perfect `P` on a quasi-compact `X`.
AxiomMath: `AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE hX P
hP E a hE` (`Spaces/Perfect/DetectingBoundedBelow.lean`), verbatim. -/
def PerfectTensorLEInput : Prop :=
  ∀ {X : AlgebraicSpaces B S hS} (_hX : IsQuasiCompactSpace B S hS X.1)
    (P : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (_hP : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) P)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) (a : ℤ) (_hE : E.IsLE a),
    ∃ m : ℤ, (((smallEtaleDerivedTensor B S hS X).obj P).obj E).IsLE m

end RelativeFM.Spaces.Perfectness
