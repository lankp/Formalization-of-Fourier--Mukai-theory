/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.EllipticNonVacuity
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Gorenstein.EtaleCharts
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinMorphisms.OverAField
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Regular
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Fibre
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.MinimalDegreeFibreBound
import StacksFrontier.AlgebraicGeometry.Spaces.PrimeResidueFieldSite
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteEtaleAtlasQuasiSeparated
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae
import StacksFrontier.AlgebraicGeometry.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
import StacksFrontier.AlgebraicGeometry.Size.Cutoff

/-!
# An elliptic fibration with nonempty base (GL26 Reminder 11.2, Theorem 1.7)

Guisado Villalgordo–Lank (GL26), §11, **Reminder 11.2** (`rem:elliptic_fibration`), the hypothesis
of **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`); CLAUDE.md, verification step 5.

**`isEllipticFibration_ellipticFibrationXCubedMinusX`**: in every big fppf site `B` (of universe
`0`), over the base `S = Spec ℚ`, the morphism of algebraic spaces `h_E ⟶ h_{Spec ℚ}` represented
by the plane cubic `E : y² = x³ - x` and its projection to `Spec ℚ`
(`ellipticFibrationXCubedMinusX`) is an elliptic `h_{Spec ℚ}`-fibration
(`Spaces.Elliptic.IsEllipticFibration`).  `isEllipticFibration_nonVacuity`: hence elliptic
fibrations with nonempty base exist in every big fppf site.  (`Spaces/Elliptic/NonVacuity.lean`
gives only the empty base.)

## Main results

* `contains_specRat`: `Spec ℚ` lies in every big fppf site: `ℚ` is countable and the cutoff is
  uncountable.
* `curveProjection`: The projection of the plane cubic `y² = x³ - x` to `Spec ℚ`.
* `contains_curve`: The plane cubic `y² = x³ - x` lies in every big fppf site: it is of finite type
  over `Spec ℚ`.
* `curveObj`: The plane cubic `y² = x³ - x`, with its projection to `Spec ℚ`, as an object of the
  big fppf site over …
* `curveHom`: The projection of the plane cubic to `Spec ℚ`, as a morphism of the big fppf site over
  `Spec ℚ` to the …
* `ellipticFibrationXCubedMinusX`: The elliptic fibration `h_E ⟶ h_{Spec ℚ}`.
* `ratPoint`: The representative `Spec ℚ ⟶ h_{Spec ℚ}` of the unique point of the base: the field
  `ℚ` with the identity of …
* `ratPoint_hom`: The morphism of algebraic spaces of `ratPoint` is the identity of `h_{Spec ℚ}`.
* `isEllipticFibration_ellipticFibrationXCubedMinusX`: An elliptic fibration with nonempty base
  (GL26 Reminder 11.2, `rem:elliptic_fibration`; the hypothesis of …
* `isEllipticFibration_nonVacuity`: Non-vacuity of `Spaces.Elliptic.IsEllipticFibration` (GL26
  Reminder 11.2, `rem:elliptic_fibration`; Theorem …

## Proof, field by field

* **Membership in the site.** `Spec ℚ` lies in `B` (`ℚ` is countable and the cutoff of `B` is
  uncountable, AxiomMath's `BigFppfSite.contains_spec_of_mk_lt_cutoff`), and so does `E`, which is
  of finite type over it (`Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact`).
* **Noetherian base**: `Statements.isNoetherianSpace_baseSpace` (`Spec ℚ` affine and Noetherian).
* **Noetherian source**: `E` is quasi-compact, quasi-separated and locally Noetherian, being
  proper over `Spec ℚ` (`Weierstrass.isProper_projectionOf`, Stacks 072S); AxiomMath's
  `isQuasiCompactSpace_yoneda_obj`, `isAbsolutelyQuasiSeparated_yoneda_obj` and
  `hasEtaleLocalProperty_of_representable` transfer these to `h_E`.
* **Proper**: the projection is proper, and `Elliptic.isProper_yoneda_map_iff` (AxiomMath's
  comparison, Stacks 03ZM for representable morphisms).
* **Gorenstein** (Stacks 0E14): AxiomMath's `isGorenstein_yoneda_map_iff` reduces it to the
  projection being flat with Gorenstein fibres.  The projection is smooth (the discriminant `64`
  is a unit, `Weierstrass.smoothOfRelativeDimension_projectionOf`), hence flat, and `E` is
  regular (`isRegular_of_smooth_over_field`), hence Gorenstein (`isGorenstein_of_isRegular`),
  which over a field is the statement on the fibres (`isGorenstein_iff_forall_fiber_of_field`).
* **Fibres.** `|h_{Spec ℚ}|` is a single point (`subsingleton_points_yoneda_of_isoSpec_toScheme`),
  represented by `ratPoint : Spec ℚ ⟶ h_{Spec ℚ}`, the identity (`ratPoint_hom`).  Its fibre
  `h_E ×_{h_{Spec ℚ}} Spec ℚ` is `h_E` itself (the lift of `(𝟙, f)` into the fibre product is
  invertible, the second factor being the identity), with projection represented by
  `E ⟶ Spec ℚ`; and `E ⟶ Spec ℚ` is a geometrically integral `1`-dimensional curve of genus one
  (`isGenusOneCurve_curveXCubedMinusX`, `SpacesVerified/EllipticNonVacuity.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  AlgebraicGeometry.ModuliEllipticCurves

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Elliptic

variable (B : BigFppfSite.{0})

/-- `Spec ℚ` lies in every big fppf site: `ℚ` is countable and the cutoff is uncountable. -/
theorem contains_specRat : B.Contains (Spec (.of ℚ)) :=
  BigFppfSite.contains_spec_of_mk_lt_cutoff B (Cardinal.mk_le_aleph0.trans_lt B.aleph0_lt_cutoff)

/-- The projection of the plane cubic `y² = x³ - x` to `Spec ℚ`. -/
abbrev curveProjection :
    Weierstrass.projOf curveXCubedMinusX ⟶ Spec (.of ℚ) :=
  Weierstrass.projectionOf curveXCubedMinusX

instance : IsProper curveProjection := Weierstrass.isProper_projectionOf _

instance : SmoothOfRelativeDimension 1 curveProjection :=
  Weierstrass.smoothOfRelativeDimension_projectionOf curveXCubedMinusX isUnit_Δ_curveXCubedMinusX

instance : Smooth curveProjection := SmoothOfRelativeDimension.smooth 1 _

/-- The plane cubic `y² = x³ - x` lies in every big fppf site: it is of finite type over
`Spec ℚ`. -/
theorem contains_curve : B.Contains (Weierstrass.projOf curveXCubedMinusX) :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact curveProjection (contains_specRat B)

/-- The plane cubic `y² = x³ - x`, with its projection to `Spec ℚ`, as an object of the big fppf
site over `Spec ℚ`. -/
def curveObj : BigFppfOver B (Spec (.of ℚ)) (contains_specRat B) :=
  Over.mk (⟨curveProjection⟩ : B.obj (contains_curve B) ⟶ B.obj (contains_specRat B))

/-- The projection of the plane cubic to `Spec ℚ`, as a morphism of the big fppf site over
`Spec ℚ` to the terminal object (the object of `baseSpace`). -/
def curveHom : curveObj B ⟶ Over.mk (𝟙 (B.obj (contains_specRat B))) :=
  Over.homMk ⟨curveProjection⟩ (Category.comp_id _)

/-- **The elliptic fibration `h_E ⟶ h_{Spec ℚ}`** of the plane cubic `E : y² = x³ - x`: the
morphism of algebraic spaces over `Spec ℚ` represented by its projection. -/
def ellipticFibrationXCubedMinusX :
    yonedaSpace B (Spec (.of ℚ)) (contains_specRat B) (curveObj B) ⟶
      baseSpace B (Spec (.of ℚ)) (contains_specRat B) :=
  ObjectProperty.homMk (yoneda.map (curveHom B))

/-- The representative `Spec ℚ ⟶ h_{Spec ℚ}` of the unique point of the base: the field `ℚ`
with the identity of `Spec ℚ`. -/
def ratPoint : Representative (baseSpace B (Spec (.of ℚ)) (contains_specRat B)) where
  carrier := ℚ
  contained := contains_specRat B
  toBase := 𝟙 _
  value := 𝟙 (Over.mk (𝟙 (B.obj (contains_specRat B))))

/-- The morphism of algebraic spaces of `ratPoint` is the identity of `h_{Spec ℚ}`. -/
theorem ratPoint_hom : (ratPoint B).hom = 𝟙 _ := by
  ext1
  exact yonedaEquiv.injective (by
    simp only [Representative.hom, ratPoint, ObjectProperty.homMk_hom]
    rfl)

/-- **An elliptic fibration with nonempty base** (GL26 Reminder 11.2, `rem:elliptic_fibration`;
the hypothesis of Theorem 1.7, `thm:elliptic_fibration_autoequivalence`): in every big fppf site,
`h_E ⟶ h_{Spec ℚ}` for the plane cubic `E : y² = x³ - x` is an elliptic fibration (proof: module
docstring). -/
theorem isEllipticFibration_ellipticFibrationXCubedMinusX (hZ : B.Contains (⊤_ Scheme.{0})) :
    IsEllipticFibration hZ (ellipticFibrationXCubedMinusX B) where
  isNoetherian_base := isNoetherianSpace_baseSpace B _ _ (affineQuasiSeparated B _ _) hZ
  isNoetherian_source := by
    have h₁ : CompactSpace (Weierstrass.projOf curveXCubedMinusX) :=
      AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace curveProjection
    have h₂ : QuasiSeparatedSpace (Weierstrass.projOf curveXCubedMinusX) :=
      AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated curveProjection
    have h₃ : IsLocallyNoetherian (Weierstrass.projOf curveXCubedMinusX) :=
      AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian curveProjection
    exact ⟨isQuasiCompactSpace_yoneda_obj B _ _ (U := curveObj B) h₁,
      isAbsolutelyQuasiSeparated_yoneda_obj B _ _ hZ (curveObj B) h₂,
      hasEtaleLocalProperty_of_representable B _ _ _
        (fun X : Scheme.{0} => IsLocallyNoetherian X) (curveObj B) (Iso.refl _) h₃⟩
  isProper := (isProper_yoneda_map_iff (curveHom B)).2 (by exact inferInstanceAs
    (IsProper curveProjection))
  isGorenstein := by
    have hf : ∀ y, IsLocallyNoetherian
        (((BigFppfOver.toScheme B _ _).map (curveHom B)).fiber y) :=
      fun y => isLocallyNoetherian_fiber_of_locallyOfFiniteType curveProjection y
    refine (isGorenstein_yoneda_map_iff B _ _ _ _ (curveHom B) hf).2 ⟨?_, ?_⟩
    · exact inferInstanceAs (Flat curveProjection)
    · have : AlgebraicGeometry.IsGorenstein (Weierstrass.projOf curveXCubedMinusX) :=
        isGorenstein_of_isRegular _ (isRegular_of_smooth_over_field curveProjection)
      exact (isGorenstein_iff_forall_fiber_of_field ℚ curveProjection).2 this
  fibre p := by
    have := subsingleton_points_yoneda_of_isoSpec_toScheme B (Spec (.of ℚ)) (contains_specRat B)
      (Over.mk (𝟙 (B.obj (contains_specRat B)))) (K := ℚ) (by exact Iso.refl _)
    refine ⟨ratPoint B, Subsingleton.elim _ _, curveObj B, curveHom B, ?_⟩
    let f := ellipticFibrationXCubedMinusX B
    have hx : IsIso (ratPoint B).hom := by rw [ratPoint_hom]; exact IsIso.id _
    have hw : 𝟙 _ ≫ f = (ObjectProperty.homMk (yoneda.map (curveHom B)) :
        yonedaSpace B _ _ (curveObj B) ⟶ (ratPoint B).space) ≫ (ratPoint B).hom := by
      rw [ratPoint_hom]; rfl
    let l := pullback.lift (𝟙 _) _ hw
    have hl : IsIso l := IsIso.of_isIso_fac_right (pullback.lift_fst _ _ hw)
    refine ⟨(ObjectProperty.ι _).mapIso (asIso l), ?_, ?_⟩
    · exact congrArg (fun t => t.hom) (pullback.lift_snd _ _ hw)
    · exact isGenusOneCurve_curveXCubedMinusX

/-- **Non-vacuity of `Spaces.Elliptic.IsEllipticFibration`** (GL26 Reminder 11.2,
`rem:elliptic_fibration`; Theorem 1.7, `thm:elliptic_fibration_autoequivalence`): every big fppf
site has an elliptic fibration `f : Y ⟶ X` whose base `X` has a point, namely
`ellipticFibrationXCubedMinusX`. -/
theorem isEllipticFibration_nonVacuity :
    ∃ (S : Scheme.{0}) (hS : B.Contains S) (X Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
      Nonempty (Pts X) ∧ IsEllipticFibration B.contains_terminal f :=
  ⟨_, _, _, _, ellipticFibrationXCubedMinusX B, ⟨(ratPoint B).point⟩,
    isEllipticFibration_ellipticFibrationXCubedMinusX B _⟩

end RelativeFM.SpacesVerified

#print axioms RelativeFM.SpacesVerified.ratPoint_hom
#print axioms RelativeFM.SpacesVerified.isEllipticFibration_ellipticFibrationXCubedMinusX
#print axioms RelativeFM.SpacesVerified.isEllipticFibration_nonVacuity
