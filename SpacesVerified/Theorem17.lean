/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.EllipticSerre
import SpacesVerified.EllipticFibreExtOne
import SpacesVerified.EllipticFibreEnd
import SpacesVerified.Elliptic
import SpacesVerified.FromLemma92
import SpacesVerified.EllipticFibrationNonVacuity
import Spaces.Elliptic.Theorem17
import Spaces.Elliptic.EllipticFibre
import Spaces.Elliptic.IdealSheafResults

/-!
# GL26 Theorem 1.7, unconditional

Guisado Villalgordo–Lank (GL26), **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`): for
an elliptic `X`-fibration `f : Y ⟶ X` (Reminder 11.2), `Φ_{𝓘_{Δ_f}}` induces an autoequivalence
of `D^b_coh(Y)`.

## Main results

* `isEquivalenceOn_transformOver_diagIdeal_unconditional`: **Theorem 1.7**.
* `isEquivalenceOn_transformOver_idealSheaf_unconditional`: Theorem 1.7 for the ideal sheaf of
  the diagonal itself (`Elliptic.idealSheaf f`).
* `ellipticFibreStatement`: the fibres of an elliptic fibration are spherical.

## Implementation notes

`isEquivalenceOn_transformOver_diagIdeal_unconditional` is
`Elliptic.isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre` with every
premise and input proved: Theorem 10.13 (`tfae_descentAscent_unconditional`), Corollary 9.4
(`rightAdjointPreservesDbCoh_unconditional`), the fibre statement (`ellipticFibreStatement`, from
S1 `structureExtVanishing`, S2 `structureExtOne`, S4 `serreVanishing` and S5
`structureEndPullback`), and the field-point statements (`Elliptic.fieldPointExt_of`,
`Elliptic.fieldPointSplit_of` with Stacks 03DW and `fieldPointCoherentFree`).  The hypothesis is
satisfiable (`isEllipticFibration_nonVacuity`: the Weierstrass curve `y² = x³ - x` over
`Spec ℚ`).

The proof is GL26's, as recorded at
`Elliptic.isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre`
(`Spaces/Elliptic/Theorem17.lean`): the reduction to the fibres over closed points by
Theorem 10.13, and the spherical twist on the fibre (`Spaces/Elliptic/EllipticFibre.lean`).

## References

* GL26 Theorem 1.7, Corollary 9.4, Theorem 10.13, Reminder 11.2; Stacks Project, Tag 03DW.

## Tags

elliptic fibration, Fourier–Mukai transform, autoequivalence, spherical twist, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace RelativeFM.SpacesVerified

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The fibres of an elliptic fibration are spherical** (`Elliptic.EllipticFibreStatement`),
unconditional: `Elliptic.ellipticFibreStatement_of` with S1, S2, S4 and S5 proved. -/
theorem ellipticFibreStatement : Spaces.Elliptic.EllipticFibreStatement B S hS :=
  Spaces.Elliptic.ellipticFibreStatement_of structureExtVanishing structureExtOne serreVanishing
    (structureEndPullback B S hS)

/-- **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`), unconditional: for an elliptic
`X`-fibration `f : Y ⟶ X`, `Φ_{𝓘_{Δ_f}}` induces an autoequivalence of `D^b_coh(Y)`
(`Elliptic.isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre` with every
premise and input proved; module docstring).

The proof is GL26's
(`Elliptic.isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre`,
`Spaces/Elliptic/Theorem17.lean`; the fibre statement in `Spaces/Elliptic/EllipticFibre.lean`). -/
@[paper GL26 "thm:elliptic_fibration_autoequivalence"]
theorem isEquivalenceOn_transformOver_diagIdeal_unconditional :
    Spaces.Statements.EllipticFibrationAutoequivalenceStatement B S hS :=
  Spaces.Elliptic.isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre (h06 :=
      tag06UQ B S hS) (h08F4 := tag08F4 B S hS)
    (h08F5 := tag08F5 B S hS) (h08FA := tag08FA B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hIN := tag08IN B S hS) (hex := flatPullbackExact B S hS)
    (hle := affinePushIsLE B S hS) (h08IK := tag08IK B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hN := properNoetherian B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS) (h073B := tag073B B S hS)
    (hqcs := openSubspaceQuasiCompact B S hS) (hiso := coherentOfIso B S hS)
    (hleT := tensorIsLE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (hF := flatBaseChange B S hS) (h94 :=
        BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional B S hS)
    (hqsA := affineQuasiSeparatedYoneda B S hS)
    (hext := Spaces.Elliptic.fieldPointExt_of (affineEtaleVanishing B S hS))
    (hsplit := Spaces.Elliptic.fieldPointSplit_of (affineEtaleVanishing B S hS)
      (affineQuasiSeparatedYoneda B S hS) (tag08IK B S hS) (fieldPointCoherentFree B S hS))
    (hIR := tag08IR B S hS) (hU := pullUnitComp B S hS) (hsymm := torIndependentSymm B S hS)
    (hid := isFlatId B S hS) (hTF := torIndependentOfFlat B S hS)
    (tfae_descentAscent_unconditional B S hS) (ellipticFibreStatement B S hS)

/-- **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`), unconditional, for the ideal sheaf
of the diagonal itself: for an elliptic `X`-fibration `f : Y ⟶ X`, `Φ_{𝓘_{Δ_f}}` with
`𝓘_{Δ_f} = Elliptic.idealSheaf f` induces an autoequivalence of `D^b_coh(Y)`
(`Elliptic.isEquivalenceOn_transformOver_idealSheaf_of_diagIdeal` applied to
`isEquivalenceOn_transformOver_diagIdeal_unconditional`). -/
theorem isEquivalenceOn_transformOver_idealSheaf_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : Spaces.Elliptic.IsEllipticFibration hZ f) :
    Spaces.Statements.IsEquivalenceOn (Spaces.DbCoh Y) (Spaces.DbCoh Y)
      (Spaces.transformOver f f (Spaces.Elliptic.idealSheaf f)) :=
  Spaces.Elliptic.isEquivalenceOn_transformOver_idealSheaf_of_diagIdeal
      (isEquivalenceOn_transformOver_diagIdeal_unconditional B S hS) hZ f hf

end RelativeFM.SpacesVerified
