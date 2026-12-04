/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Statements.Notions
import StacksFrontier.AlgebraicGeometry.Spaces.SpectralPoints
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.AffineArtinian

/-!
# Closed points and field-valued points of algebraic spaces

Facts on points used in GL26 §10 (`prop:descent`, case `prop:descent2_closed`, and
`thm:descent_ascent`), Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic
spaces*:

* `exists_isClosedPt_of_isClosed`: a nonempty closed subset of `|X|`, `X` Noetherian (indeed
  quasi-compact and quasi-separated), contains a closed point.  `|X|` is a spectral space
  (Stacks 0A4G, AxiomMath's
  `spectralSpace_points_of_isQuasiCompactSpace_isAbsolutelyQuasiSeparated`), hence quasi-compact
  and T₀, and Mathlib's `IsClosed.exists_closed_singleton` applies.
* `isQuasiAffineHom_of_isAffineHom`: an affine morphism (Stacks 03WF) is quasi-affine.
* `Representative.isQuasiAffineHom_hom`: a morphism `Spec k ⟶ X` from the spectrum of a field to
  a quasi-separated algebraic space is affine (**Stacks 09TF**, AxiomMath's
  `isAffineHom_of_isArtinianRing`), hence quasi-affine.  GL26 uses this in the proof of
  Proposition 10.11 (2) and of Theorem 10.13, (2) ⇒ (3).
* `ClosedPointFiniteTypeStatement` (stated here, proved in `SpacesVerified`,
  `closedPointFiniteType`): every closed point of a Noetherian algebraic
  space has a representative of finite type.  GL26 uses it in the proof of Proposition 10.11 (2)
  ("suppose `s : Spec k ⟶ Y₁` represents `p` and is of finite type").

## Assumptions

None (the last item is a statement, not a premise of anything in this file).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Points

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Closed points -/

/-- A nonempty closed subset of `|X|`, `X` a Noetherian algebraic space, contains a closed point:
`|X|` is spectral (Stacks 0A4G), hence quasi-compact and T₀. -/
theorem exists_isClosedPt_of_isClosed {hZ : B.Contains (⊤_ Scheme.{u})}
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) {Z : Set (Pts X)}
    (hZc : IsClosed Z) (hne : Z.Nonempty) : ∃ p ∈ Z, IsClosedPt p := by
  have : SpectralSpace (Pts X) :=
    spectralSpace_points_of_isQuasiCompactSpace_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hX.1
      hX.2.1
  exact hZc.exists_closed_singleton hne

/-- **Closed points have representatives of finite type** (proved in `SpacesVerified`,
`closedPointFiniteType`): every closed point
`p` of a Noetherian algebraic space `X` has a representative `Spec k ⟶ X` of finite type.  GL26
uses it in the proof of Proposition 10.11 (2) (`prop:descent2_closed`).  It follows from the
closed-immersion representative of a closed point (the residual space, Stacks 06QZ, 0H1R, 0H1U),
as in the proof of `Properness.ClosedPointResidueStatement`, a closed immersion being of finite
type. -/
def ClosedPointFiniteTypeStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}, IsNoetherianSpace hZ X →
    ∀ p : Pts X, IsClosedPt p → ∃ x : Representative X, x.Represents p ∧ IsFiniteTypeHom x.hom

/-! ### Field-valued points are quasi-affine (Stacks 09TF) -/

/-- An affine morphism of algebraic spaces (Stacks 03WF, AxiomMath's `IsAffineHom`) is
quasi-affine (Stacks 03WL): each base change to an affine scheme is an affine scheme. -/
theorem isQuasiAffineHom_of_isAffineHom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) : IsQuasiAffineHom f := by
  intro Z g
  obtain ⟨W, p, q, hpb⟩ := hf Z g
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((BigAffineFppf.inclusion B S hS).obj W)) :=
    W.property
  exact ⟨_, inferInstance, ⟨hpb.flip.isoPullback⟩⟩

/-- **Stacks 09TF**: a representative `Spec k ⟶ X` of a point of a quasi-separated algebraic
space `X` is affine (AxiomMath's `isAffineHom_of_isArtinianRing`, a field being Artinian), hence
quasi-affine. -/
theorem Representative.isQuasiAffineHom_hom {hZ : B.Contains (⊤_ Scheme.{u})}
    {X : AlgebraicSpaces B S hS} (hX : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (x : Representative X) : IsQuasiAffineHom x.hom :=
  isQuasiAffineHom_of_isAffineHom _
    (isAffineHom_of_isArtinianRing B S hS hZ X.1 X.2 hX (CommRingCat.of x.carrier) x.contained
      ⟨x.toBase⟩ x.hom.hom)

end RelativeFM.Spaces.Points
