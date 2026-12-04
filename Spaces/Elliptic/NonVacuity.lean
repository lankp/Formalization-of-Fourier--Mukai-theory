/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.Fibration
import Spaces.Statements.NonVacuity
import Spaces.RelPerfect.NonVacuity

/-!
# Non-vacuity for `Spaces/Elliptic/` (GL26 §11)

CLAUDE.md, verification step 5: the hypotheses of Proposition 11.4, Lemma 11.1 and Theorem 1.7
(`EllipticFibrationAutoequivalenceStatement`) are satisfiable.

* **Proposition 11.4 and Lemma 11.1** (`nonempty_baseChangeKernel_diagIdeal_iso_nonVacuity`): over
  an affine, locally
  Noetherian base scheme `S` (e.g. `Spec k`), the base `S` as an algebraic space is Noetherian, and
  its identity is proper, flat and affine (`Statements.setup_hypotheses_satisfiable`,
  `RelPerfect.id_properties`).
* **Elliptic fibrations** (`isEllipticFibration_id_of_isEmpty`): over an *empty* affine base
  scheme, the identity of the base space is an elliptic fibration.  Its space of points is empty
  (`isEmpty_points_of_isEmpty`: a point is represented by a morphism `Spec k ⟶ S`), so the
  Gorenstein and fibre conditions hold vacuously; Noetherianity and properness are those of the
  identity above.  The example takes `S = Spec 0`.

## Nonempty base

An elliptic fibration with *nonempty* base is in
`SpacesVerified/EllipticFibrationNonVacuity.lean`: `y² = x³ − x` over `Spec ℚ`
(`isEllipticFibration_nonVacuity`; it needs AxiomMath modules outside the `Spaces` closure).

## Inputs

Those of `Statements.setup_hypotheses_satisfiable`: `Tag06LTInput`, `IsQuasiCompactOfIsIsoInput`,
`UniversallyClosedOfIsIsoInput`, `IsFlatIdInput`, `AffineQuasiSeparatedInput`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Over an empty base scheme, every algebraic space has no points**: a point of `|F|` is
represented by a field `k` with a morphism `Spec k ⟶ S`, and `Spec k` is nonempty. -/
theorem isEmpty_points_of_isEmpty [IsEmpty S] (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsEmpty (points B S hS F) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨x, -⟩ := Quot.exists_rep p
  have : Nonempty (Spec (.of x.carrier)) := inferInstanceAs (Nonempty (PrimeSpectrum x.carrier))
  exact IsEmpty.false (x.toBase.base (Classical.arbitrary (Spec (.of x.carrier))))

/-- **Elliptic fibrations exist** (non-vacuity of `IsEllipticFibration`): over an empty affine
base scheme `S`, the identity of the base space is an elliptic fibration (its base has no points,
so the Gorenstein and fibre conditions hold vacuously). -/
theorem isEllipticFibration_id_of_isEmpty (h06LT : Tag06LTInput B S hS)
    (hqc : IsQuasiCompactOfIsIsoInput B S hS) (huc : UniversallyClosedOfIsIsoInput B S hS)
    (hqs : AffineQuasiSeparatedInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] [IsEmpty S] :
    IsEllipticFibration hZ (𝟙 (baseSpace B S hS)) := by
  have := isEmpty_points_of_isEmpty B S hS (baseSpace B S hS).1
  exact ⟨isNoetherianSpace_baseSpace B S hS hqs hZ, isNoetherianSpace_baseSpace B S hS hqs hZ,
    isProperHom_id B S hS h06LT hqc huc _, fun x => isEmptyElim x, fun p => isEmptyElim p⟩

/-- The witness: `S = Spec 0`, the empty scheme. -/
example (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of PUnit.{u + 1})))
    (h06LT : Tag06LTInput B _ hk) (hqc : IsQuasiCompactOfIsIsoInput B _ hk)
    (huc : UniversallyClosedOfIsIsoInput B _ hk) (hqs : AffineQuasiSeparatedInput B _ hk)
    (hZ : B.Contains (⊤_ Scheme.{u})) :
    IsEllipticFibration hZ (𝟙 (baseSpace B _ hk)) :=
  have : IsEmpty (Spec (.of PUnit.{u + 1})) :=
    ⟨fun p => p.isPrime.ne_top (Subsingleton.elim _ _)⟩
  isEllipticFibration_id_of_isEmpty B _ hk h06LT hqc huc hqs hZ

/-- **The hypotheses of Proposition 11.4 and of Lemma 11.1 are satisfiable**: over an affine,
locally Noetherian base scheme `S`, take `X = Y = T` the base space and `f = t = 𝟙`: Noetherian,
proper, flat and affine. -/
theorem nonempty_baseChangeKernel_diagIdeal_iso_nonVacuity (h06LT : Tag06LTInput B S hS)
    (hqc : IsQuasiCompactOfIsIsoInput B S hS) (huc : UniversallyClosedOfIsIsoInput B S hS)
    (hfl : IsFlatIdInput B S hS) (hqs : AffineQuasiSeparatedInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace hZ (baseSpace B S hS) ∧ IsProperHom (𝟙 (baseSpace B S hS)) ∧
      IsFlatHom (𝟙 (baseSpace B S hS)) ∧
      IsAffineHom B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom :=
  ⟨isNoetherianSpace_baseSpace B S hS hqs hZ, isProperHom_id B S hS h06LT hqc huc _,
    isFlatHom_id B S hS hfl _, (RelPerfect.id_properties _).2.2.2.2.2.2⟩

end RelativeFM.Spaces.Elliptic
