/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Dualizable
import SpacesVerified.Lemma65
import SpacesVerified.Section6
import SpacesVerified.Detecting
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceClosedPoint
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.ProperClosedImmersion

/-!
# GL26 Theorem 1.3 and Proposition 6.2, unconditional

Guisado Villalgordo–Lank (GL26), **Theorem 1.3** (`thm:stacky_all_coincide`): for a proper
morphism `f : Y ⟶ X` of Noetherian algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent, `E` is
`f`-perfect iff `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)` iff `E` is `f`-quasi-perfect
(`isRelativelyPerfect_tfae_unconditional`), and **Proposition 6.2**
(`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional`; its last claim is
`isRelativelyPerfect_of_isQuasiPerfect`).

## Main results

* `isRelativelyPerfect_tfae_unconditional`: **Theorem 1.3**.
* `isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional`: **Proposition 6.2**, and
  `isRelativelyPerfect_of_isQuasiPerfect`, its last claim.
* `closedPointResidue : Properness.ClosedPointResidueStatement`: the open step of
  `Spaces/Properness/Theorem13.lean` (below).
* `exists_representative_isClosedImmersion`: a closed point of a Noetherian algebraic space has a
  representative that is a closed immersion.
* `closedPointFiniteType : Points.ClosedPointFiniteTypeStatement`: closed points have
  representatives of finite type.

## Implementation notes

### The open step of `Spaces/Properness/Theorem13.lean`

`closedPointResidue : Properness.ClosedPointResidueStatement`: every closed point `p` of a
Noetherian algebraic space `X` has a representative `i : Spec k ⟶ X` with `Ri_*𝒪_{Spec k}`
pseudo-coherent.  GL26's argument:

* `X` is quasi-separated, hence decent (Stacks 03I8; AxiomMath's
  `isDecentSpace_of_isAbsolutelyQuasiSeparated`), so `p` has a field-valued representative `i`
  that is a monomorphism, and `i` is a residual space of `X` at `p` (Stacks 0H1T, 0H1R;
  AxiomMath's `isResidualSpaceAt_fieldMorphism_of_mono`);
* `p` being closed and `X` locally Noetherian, `i` is a closed immersion (Stacks 0H1U;
  AxiomMath's `IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion`);
* `i` is affine, so `Ri_*𝒪 ≅ (i_*𝒪)[0]` (AxiomMath's
  `derivedModulePushforwardStructureModuleIso`), pseudo-coherent by Stacks 0CTR (5) (AxiomMath's
  `isPseudoCoherent_single_structureSheafPushforward`), as in
  `Lemma65.isPseudoCoherent_push_unit`.

Then `isRelativelyPerfect_tfae_unconditional` is
`Properness.isRelativelyPerfect_tfae_of_closedPointResidue` with every input proved.  The same
closed-immersion representative (`exists_representative_isClosedImmersion`) proves
`Points.ClosedPointFiniteTypeStatement` (`closedPointFiniteType`, a closed immersion being of
finite type).

### Non-vacuity

`Statements.setup_hypotheses_satisfiable_unconditional` (a Noetherian base space with `𝟙` proper)
and `E = 0`.

## References

* GL26 Theorem 1.3, Proposition 6.2; Stacks Project, Tags 03I8, 0CTR, 0H1R, 0H1T, 0H1U.

## Tags

relatively perfect object, quasi-perfect object, proper morphism, residual space, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **A closed point has a closed-immersion representative** (Stacks 06QZ, 0H1R, 0H1U): for `X`
Noetherian and `p ∈ |X|` closed, there is a representative `x : Spec k ⟶ X` of `p` (the residual
space) that is a closed immersion.  `X` is decent (Stacks 03I8; AxiomMath's
`isDecentSpace_of_isAbsolutelyQuasiSeparated`), so `p` has a monomorphic field-valued
representative, the residual space at `p` (AxiomMath's `isResidualSpaceAt_fieldMorphism_of_mono`),
which is a closed immersion as `p` is closed (AxiomMath's
`IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion`). -/
theorem exists_representative_isClosedImmersion {hZ : B.Contains (⊤_ Scheme.{u})}
    {X : AlgebraicSpaces B S hS} (hN : IsNoetherianSpace hZ X) (p : Pts X) (hp : IsClosedPt p) :
    ∃ x : Representative X, x.Represents p ∧
      IsClosedImmersion B S hS (fieldMorphism B S hS X.1 x) := by
  obtain ⟨x₀, hpx, hmono, -⟩ :=
    isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hN.2.1 p
  let x : Representative X := x₀
  have hres := isResidualSpaceAt_fieldMorphism_of_mono B S hS p x hpx hmono
  exact ⟨x, hpx, (hres.isClosed_singleton_iff_isClosedImmersion B S hS X.2 hN.2.2).1 hp⟩

/-- **The open step of Theorem 1.3**, proved: every closed point of a Noetherian algebraic space
has a representative `i : Spec k ⟶ X` (the residual space,
`exists_representative_isClosedImmersion`) with `Ri_*𝒪_{Spec k}` pseudo-coherent (`i` a closed
immersion, Stacks 0CTR (5)). -/
theorem closedPointResidue : Properness.ClosedPointResidueStatement B S hS := by
  intro hZ X hN p hp
  obtain ⟨x, hpx, hci⟩ := exists_representative_isClosedImmersion B S hS hN p hp
  refine ⟨x, hpx, ?_⟩
  have hi := Perfectness.isAffineHom_representative hZ hN.2.1 x
  exact Properness.isPseudoCoherent_of_iso
    (derivedModulePushforwardStructureModuleIso B S hS _ hi).symm
    (isPseudoCoherent_single_structureSheafPushforward B S hS hZ hN x.hom hci)

/-- **Closed points have representatives of finite type**, proved
(`Points.ClosedPointFiniteTypeStatement`): the closed-immersion representative of
`exists_representative_isClosedImmersion` is of finite type (AxiomMath's
`isFiniteType_of_isClosedImmersion`). -/
theorem closedPointFiniteType : Points.ClosedPointFiniteTypeStatement B S hS := by
  intro hZ X hN p hp
  obtain ⟨x, hpx, hci⟩ := exists_representative_isClosedImmersion B S hS hN p hp
  exact ⟨x, hpx, isFiniteType_of_isClosedImmersion B S hS _ hci⟩

/-- **Proposition 6.2** (`prop:stacky_all_coincide`), unconditional:
`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`
with all its inputs proved.  For a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces and
`E ∈ D^-_coh(Y)`, `E` is `f`-perfect iff it is `f`-quasi-perfect, and then `E ∈ D^b_coh(Y)`. -/
@[paper GL26 "prop:stacky_all_coincide" "(first claims)"]
theorem isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional :
    Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS) :=
  Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
    (h08FA := tag08FA B S hS) (h0E55 := tag0E55 B S hS) (h08IN := tag08IN B S hS)
    (h0CR4 := tag0CR4 B S hS) (h0A8A := tag0A8A B S hS) (h08FAb := tag08FABound B S hS)
    (htr := qcohTruncLE B S hS) (hPq := perfectQcoh B S hS) (h09JB := tag09JB B S hS)
    (hGEt := perfectTensorGE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0GFD := tag0GFD B S hS) (hsum := supportedDirectSums B S hS) (I := stepInputs B S hS)
    (hPQs := perfectQcohSupported B S hS) (hle := tensorIsLE B S hS)
    (h08IK := properness08IK B S hS) (h312 := Section6.perfOfTensorPointBoundedStatement_holds B S
        hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (hO := structureSheafQcoh B S hS)
    (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
    (hLEt := perfectTensorLE B S hS)

/-- **Proposition 6.2** (`prop:stacky_all_coincide`), last claim, unconditional: let `f : Y ⟶ X`
be a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent,
bounded above and `f`-quasi-perfect.  Then `E` is `f`-perfect
(`Properness.isRelativelyPerfect_of_isQuasiPerfect` with its inputs proved; `f` satisfies the
hypotheses of Stacks 0E55, Stacks 073B). -/
@[paper GL26 "prop:stacky_all_coincide" "(last claim)"]
theorem isRelativelyPerfect_of_isQuasiPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) {E : D B S hS Y} (_hE : Spaces.Dqc Y E)
    (hEpc : IsPseudoCoherent Y E)
    {b : ℤ} (hEb : E.IsLE b) (hQ : Spaces.IsQuasiPerfect f E) : Spaces.IsRelativelyPerfect f E :=
  Properness.isRelativelyPerfect_of_isQuasiPerfect (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
    (h08FA := tag08FA B S hS) (h0E55 := tag0E55 B S hS) (h08IN := tag08IN B S hS)
    (h0CR4 := tag0CR4 B S hS) (h0A8A := tag0A8A B S hS) (h08FAb := tag08FABound B S hS)
    (htr := qcohTruncLE B S hS) (hPq := perfectQcoh B S hS) (h09JB := tag09JB B S hS)
    (hGEt := perfectTensorGE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0GFD := tag0GFD B S hS) (hsum := supportedDirectSums B S hS) (I := stepInputs B S hS)
    (hPQs := perfectQcohSupported B S hS) (hle := tensorIsLE B S hS) f
    ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
        isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩ hXqc hEpc
            hEb hQ

/-- **Theorem 1.3** (`thm:stacky_all_coincide`), unconditional:
`Properness.isRelativelyPerfect_tfae_of_closedPointResidue` with
all its inputs proved (Proposition 6.2,
`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional`; Proposition 3.12,
`Section6.perfOfFibreBoundedSomeClosedStatement_holds`; the residual space at a closed point,
`closedPointResidue`).
For a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces and `E ∈ D_qc(Y)`
pseudo-coherent, the following are equivalent: `E` is `f`-perfect; `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for
all `A ∈ D^b_coh(X)`; `E` is `f`-quasi-perfect. -/
@[paper GL26 "thm:stacky_all_coincide"]
theorem isRelativelyPerfect_tfae_unconditional : IsRelativelyPerfectTFAEStatement B S hS :=
  Properness.isRelativelyPerfect_tfae_of_closedPointResidue (h62 :=
      isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B
      S hS)
    (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S hS) (hR := closedPointResidue
        B S hS)
    (h08IK := properness08IK B S hS) (h08IKl := tag08IK B S hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (h08FA := tag08FA B S hS)
    (h08FAb := tag08FABound B S hS) (hPq := perfectQcoh B S hS) (h08IN := tag08IN B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hcons := affinePushforwardConservative B S hS)
    (h08H4 := pseudoCoherentPullback B S hS)
    (h08HP := tag08HP B S hS) (h073B := tag073B B S hS)
    (hqcs := openSubspaceQuasiCompact B S hS) (hiso := coherentOfIso B S hS)
    (hle := tensorIsLE B S hS)

end RelativeFM.SpacesVerified
