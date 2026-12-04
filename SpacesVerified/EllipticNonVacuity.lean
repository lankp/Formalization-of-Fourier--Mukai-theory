/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.Fibration
import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyProper
import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilySmooth
import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyFibres
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.BaseChangeDegree
import
    StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.GeometricallyRegularNormal
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-!
# Non-vacuity of `Elliptic.IsGenusOneCurve` (GL26 Reminder 11.2, `rem:elliptic_fibration`)

`isGenusOneCurve_curveXCubedMinusX`, `isGenusOneCurve_nonVacuity`: the plane cubic `y² = x³ - x`
over `ℚ` (the Weierstrass curve with
`a₁ = a₂ = a₃ = a₆ = 0`, `a₄ = -1`, discriminant `64`) is a proper, geometrically integral,
`1`-dimensional `ℚ`-scheme of genus one.

Proof (AxiomMath): the projection of the Weierstrass family is proper
(`Weierstrass.isProper_projectionOf`) and, the discriminant being a unit, smooth of relative
dimension one (`Weierstrass.smoothOfRelativeDimension_projectionOf`, Stacks 072S), hence
geometrically normal (`isGeometricallyNormal_of_smooth`, Stacks 056T); its genus is one and its
global functions are one-dimensional (`Weierstrass.genus_projectionOf`,
`Weierstrass.finrank_structureSheafCohomology_projectionOf_zero`, Stacks 072S), so `H⁰ = ℚ`
(`finrank_structureSheafCohomology_zero_eq_finrank_globalSections`,
`isIso_globalSections_of_finrank_eq_one`) and the curve is geometrically integral (Stacks 0FD3,
`isIso_globalSections_tfae_geometricallyConnected_irreducible_integral`); an irreducible scheme
smooth of relative dimension one over a field has dimension one
(`topologicalKrullDim_eq_of_smoothOfRelativeDimension`).

## Main results

* `curveXCubedMinusX`: The Weierstrass curve `y² = x³ - x` over `ℚ`.
* `isUnit_Δ_curveXCubedMinusX`: The discriminant of `y² = x³ - x` is `64`, a unit of `ℚ`.
* `isGenusOneCurve_curveXCubedMinusX`: `y² = x³ - x` is a genus-one curve over `ℚ` (GL26 Reminder
  11.2, `rem:elliptic_fibration`).
* `isGenusOneCurve_nonVacuity`: Non-vacuity of `Elliptic.IsGenusOneCurve` (GL26 Reminder 11.2,
  `rem:elliptic_fibration`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ModuliEllipticCurves

namespace RelativeFM.SpacesVerified

/-- The Weierstrass curve `y² = x³ - x` over `ℚ`. -/
def curveXCubedMinusX : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- The discriminant of `y² = x³ - x` is `64`, a unit of `ℚ`. -/
theorem isUnit_Δ_curveXCubedMinusX : IsUnit curveXCubedMinusX.Δ := by
  rw [isUnit_iff_ne_zero]
  norm_num [curveXCubedMinusX, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- **`y² = x³ - x` is a genus-one curve over `ℚ`** (GL26 Reminder 11.2, `rem:elliptic_fibration`):
the projection of the plane cubic `y² = x³ - x` to `Spec ℚ` is geometrically integral, its source
has dimension one, and its genus is one (module docstring). -/
theorem isGenusOneCurve_curveXCubedMinusX :
    RelativeFM.Spaces.Elliptic.IsGenusOneCurve (Weierstrass.projectionOf curveXCubedMinusX) := by
  let π := Weierstrass.projectionOf curveXCubedMinusX
  have : SmoothOfRelativeDimension 1 π :=
    Weierstrass.smoothOfRelativeDimension_projectionOf curveXCubedMinusX isUnit_Δ_curveXCubedMinusX
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have hnorm := isGeometricallyNormal_of_smooth π
  have hfin : letI : Algebra ℚ Γ(Weierstrass.projOf curveXCubedMinusX, ⊤) :=
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ π.appTop).hom.toAlgebra
      Module.finrank ℚ Γ(Weierstrass.projOf curveXCubedMinusX, ⊤) = 1 :=
    (finrank_structureSheafCohomology_zero_eq_finrank_globalSections ℚ π).symm.trans
      (Weierstrass.finrank_structureSheafCohomology_projectionOf_zero curveXCubedMinusX)
  have hiso := isIso_globalSections_of_finrank_eq_one π hfin
  have hint : GeometricallyIntegral π :=
    ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral ℚ π hnorm).out 1 4).1
      hiso
  have : IsIntegral (Weierstrass.projOf curveXCubedMinusX) :=
    GeometricallyIntegral.isIntegral_of_subsingleton π
  exact ⟨hint, by exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension π 1,
    Weierstrass.genus_projectionOf curveXCubedMinusX⟩

/-- **Non-vacuity of `Elliptic.IsGenusOneCurve`** (GL26 Reminder 11.2, `rem:elliptic_fibration`):
there is a proper
geometrically integral `1`-dimensional scheme of genus one over a field, the plane cubic
`y² = x³ - x` over `ℚ` (`isGenusOneCurve_curveXCubedMinusX`). -/
theorem isGenusOneCurve_nonVacuity :
    ∃ (k : Type) (_ : Field k) (Z : Scheme.{0}) (π : Z ⟶ Spec (.of k)),
      IsProper π ∧ RelativeFM.Spaces.Elliptic.IsGenusOneCurve π :=
  ⟨ℚ, inferInstance, _, Weierstrass.projectionOf curveXCubedMinusX, inferInstance,
    isGenusOneCurve_curveXCubedMinusX⟩

end RelativeFM.SpacesVerified
