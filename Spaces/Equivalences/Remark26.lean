/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Equivalences.Compact
import Spaces.Equivalences.PseudoCoherent
import Spaces.Equivalences.Perfect

/-!
# GL26 Remark 2.6 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.6** (`rmk:equivalences_induced`): for Noetherian algebraic spaces `Y₁`, `Y₂` and an
exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves coproducts, the following are equivalent:
(1) `Φ` is an equivalence; (2), (3), (4) `Φ` restricts to an equivalence on `D^-_coh`, on
`D^b_coh`, on `Perf`.

## What is proved

`isEquivalenceOn_tfae : Statements.IsEquivalenceOnTFAEStatement`, from the four implications of
`Spaces/Equivalences/`:

| implication | theorem | file |
|---|---|---|
| (1) ⇒ (2) | `isEquivalenceOn_dminusCoh_of_isEquivalence` | `PseudoCoherent.lean` |
| (2) ⇒ (3) | `isEquivalenceOn_dbCoh_of_dminusCoh` | `BoundedBelow.lean` |
| (3) ⇒ (4) | `isEquivalenceOn_perf_of_dbCoh` | `Perfect.lean` |
| (4) ⇒ (1) | `isEquivalence_of_isEquivalenceOn_perf` | `Compact.lean` |

## Proof

As in GL26, (1) ⇒ (2) ⇒ (3) ⇒ (4) are proved directly, without Canonaco–Haesemeyer–Neeman–Stellari,
Theorem B: each of `D^-_coh`, `D^b_coh`, `Perf` has a description inside `D_qc`, `D^-_coh`,
`D^b_coh` preserved by any equivalence (LP26 Lemma 5.9 with Lemma A.9, `lem:preferred_eq_class`;
Lemma 6.1, `lem:boundedness_via_coaisle`; Stacks 09M8 and 09MB with Proposition 3.12,
`prop:perfectness`).  (4) ⇒ (1) is GL26's argument (Neeman 1996, Theorem 5.1, and Lemma 2.5,
`lem:equivalence_or_fully_faithful_via_compacts`).

## Deviations

Deviation (stronger): The implications (1) ⇒ (2) ⇒ (3) ⇒ (4) hold for every exact `Φ`, not
necessarily preserving coproducts (`isEquivalenceOn_dminusCoh_of_isEquivalence`,
`isEquivalenceOn_dbCoh_of_dminusCoh`, `isEquivalenceOn_perf_of_dbCoh`); coproducts are used only
for (4) ⇒ (1).

## Assumptions

Premises: `Dbcoh.ExistsIsGEIffHomShiftEqZeroStatement` (GL26 Lemma 6.1, proved:
`Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero`), `Dbcoh.PerfOfFibreBoundedSomeClosedStatement`
(GL26 Proposition 3.12, proved in `SpacesVerified`), `Properness.ClosedPointResidueStatement`
(proved in `SpacesVerified`) and `Equivalences.FieldDualStatement` (duality over a field, to be
discharged in `SpacesVerified`; `Perfect.lean`).  The remaining hypotheses are tagged AxiomMath
inputs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 2.6** (`rmk:equivalences_induced`), over algebraic spaces: for Noetherian algebraic
spaces `Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves coproducts, `Φ` is
an equivalence iff it restricts to an equivalence on `D^-_coh`, iff on `D^b_coh`, iff on `Perf`.
The premises `h61`, `h312c`, `hR`, `hF` are GL26 Lemma 6.1, GL26 Proposition 3.12 ((7) ⇒ (1)), the
closed-point step of GL26 Theorem 1.3 and duality over a field (`FieldDualStatement`). -/
theorem isEquivalenceOn_tfae (h61 : ExistsIsGEIffHomShiftEqZeroStatement B S hS)
    (h312c : PerfOfFibreBoundedSomeClosedStatement B S hS)
    (hR : Properness.ClosedPointResidueStatement B S hS) (hF : FieldDualStatement B S hS)
    (h0A8G : LP26.Tag0A8GInput.{u}) (h08F3 : Tag08F3Input B S hS)
    (hsum : SupportedDirectSumsInput B S hS) (h0AED : Tag0AEDInput B S hS)
    (h0GFD : Tag0GFDInput B S hS) (h0GFI : Tag0GFIInput B S hS)
    (hbdd : PerfectBoundedAboveInput B S hS)
    (hPq : LP26.PerfectQcohInput B S hS)
    (h08HP : LP26.Tag08HPInput B S hS) (h073B : LP26.Tag073BInput B S hS)
    (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
    (hsuppT : SupportTriangulatedInput B S hS) (h06 : Tag06UQInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
    (h09MB : LP26.Tag09MBInput B S hS) (h08IK : Properness.Tag08IKInput B S hS)
    (hiso : LP26.CoherentOfIsoInput B S hS) (h08F4 : Tag08F4Input B S hS)
    (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (hGEt : PerfectTensorGEInput B S hS)
    (hLEt : PerfectTensorLEInput B S hS) : IsEquivalenceOnTFAEStatement (B := B) (S := S) (hS := hS)
        := by
  intro hZ Y₁ Y₂ hY₁ hY₂ _ _ Φ _ _ hΦ
  tfae_have 1 → 2 := fun _ =>
    isEquivalenceOn_dminusCoh_of_isEquivalence h08F3 hsum h0AED h0GFD h0GFI hbdd
      hPq h08HP h073B hqcs hsuppT h06 h0AEC h09M8 h08IK hiso hZ Φ hY₁ hY₂
  tfae_have 2 → 3 :=
    isEquivalenceOn_dbCoh_of_dminusCoh h61 h06 hsuppT h0AEC h0AED h09M8 hPq h08F5 hGEt hLEt hO
      h08IK hiso hZ Φ hY₁ hY₂
  tfae_have 3 → 4 :=
    isEquivalenceOn_perf_of_dbCoh h09M8 h09MB h312c hR hF h08F4 h08FA hLE hGE hO h06 hPq h08F5
      hGEt hLEt hZ Φ hY₁ hY₂
  tfae_have 4 → 1 :=
    isEquivalence_of_isEquivalenceOn_perf h09M8 Φ h0A8G h08F3 h06 hsuppT h0AEC h0AED hY₁.1
      hY₁.2.1 hY₂.1 hY₂.2.1 hΦ
  tfae_finish

end RelativeFM.Spaces.Equivalences
