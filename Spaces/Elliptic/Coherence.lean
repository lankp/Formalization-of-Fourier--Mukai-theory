/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.Lemma111
import Spaces.Dbcoh.Triangulated
import Spaces.Dbcoh.Coherent
import Spaces.QuasiPerfectRest.Theorem518
import StacksFrontier.AlgebraicGeometry.Spaces.DiagonalProper
import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionBaseChange
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.TriangulatedSubcategory
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PseudoCoherenceAndTorAmplitudeGeneral

/-!
# `C_f` and `𝓘_{Δ_f}` are bounded with coherent cohomology

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): Theorem 10.13 is applied to the kernel
`𝓘_{Δ_f}`, which must be pseudo-coherent and lie in `D_qc` (GL26: "`𝓘_{Δ_f}` is the negative shift
of the cone of the unit"; its cohomology is the coherent ideal sheaf).

## Main results

* `isClosedImmersion_diagonal`, `isProperHom_diagonal`: for `f` separated (e.g. proper), the
  diagonal `Δ_f : Y ⟶ Y ×_X Y` of `AlgebraicSpaces` is a closed immersion and proper (Stacks
  04XZ; transported from the presheaf diagonal by `Kernels.isPullback_diagonal_hom`).
* `dbCoh_structureObj`: `𝒪_X ∈ D^b_coh(X)` (perfect, hence pseudo-coherent: Stacks 08G8).
* `dbCoh_diagCone`, `dbCoh_diagIdeal`: for `f : Y ⟶ X` proper with `X` Noetherian, `C_f` and
  `𝓘_{Δ_f} = C_f[-1]` lie in `D^b_coh(Y ×_X Y)`.

## Proof

`𝒪_{Y ×_X Y}` and `R(Δ_f)_*𝒪_Y` lie in `D^b_coh`: the first is perfect, and the second by Stacks
08GK (`Dbcoh.dbCoh_push_of_isProper`; `Δ_f` is proper and `Y ×_X Y` is Noetherian). Then
`D^b_coh` is closed under cones and shifts.  Pseudo-coherence: AxiomMath's
`RingedSite.isPseudoCoherent_of_distinguished_general` (Stacks 08FV) and
`RingedSite.isPseudoCoherentObject_shift`.  Boundedness: `Dbcoh.dbqc_obj₃` and the
`t`-structure.

## Inputs

Those of `Dbcoh.dbCoh_push_of_isProper` (Stacks 08IK, 08GK, the support and finite-type inputs of
`Spaces/Properness/Inputs.lean`, `Dbcoh.ProperNoetherianInput`), and Stacks 06UQ. AxiomMath
theorems used directly (in the `Spaces` import closure): `isProper_diagonal_of_isSeparated`
(Stacks 04Y0), `isClosedImmersion_of_isPullback` (Stacks 02YW),
`RingedSite.isPseudoCoherent_of_isPerfect_general` (Stacks 08G8),
`RingedSite.isPseudoCoherent_of_distinguished_general` (Stacks 08FV),
`RingedSite.isPseudoCoherentObject_shift`, `isProper_isStableUnderBaseChange` (Stacks 04WP).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The diagonal -/

section Diagonal

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- The square of `Kernels.isPullback_diagonal_hom`, as a cartesian square of `AlgebraicSpaces`
(the presheaf fibre product `Y ×_X Y` is an algebraic space, Stacks 02X2). -/
theorem isPullback_diagonal_spaces :
    IsPullback (𝟙 Y) (pullback.diagonal f)
      (ObjectProperty.homMk (pullback.diagonal f.hom) :
        Y ⟶ (⟨pullback f.hom f.hom, isAlgebraicSpace_pullback B S hS f.hom f.hom Y.2 Y.2 X.2⟩ :
          AlgebraicSpaces B S hS))
      (ObjectProperty.homMk
        (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f f)).isoPullback.hom) :=
  IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) (isPullback_diagonal_hom f)

/-- **The diagonal of a separated morphism is a closed immersion** (Stacks 01KJ for spaces:
separatedness is the presheaf diagonal being a closed immersion; base change, Stacks 02YW). -/
theorem isClosedImmersion_diagonal (hf : IsProperHom f) :
    IsClosedImmersion B S hS (pullback.diagonal f).hom :=
  isClosedImmersion_of_isPullback B S hS (isPullback_diagonal_spaces f)
    (show IsClosedImmersion B S hS (pullback.diagonal f.hom) from hf.1)

/-- **The diagonal of a separated morphism is proper** (Stacks 04Y0, 04XZ). -/
theorem isProperHom_diagonal (hf : IsProperHom f) : IsProperHom (pullback.diagonal f) := by
  have h := (isProper_isStableUnderBaseChange B S hS).of_isPullback
    (isPullback_diagonal_spaces f)
  exact h (isProper_diagonal_of_isSeparated B S hS Y.2 X.2 f.hom hf.1)

end Diagonal

/-! ### `D^b_coh` -/

section DbCoh

/-- **`𝒪_X ∈ D^b_coh(X)`**: in degree zero, quasi-coherent, and perfect hence pseudo-coherent
(Stacks 08G8). -/
theorem dbCoh_structureObj (X : AlgebraicSpaces B S hS) : DbCoh X (structureObj X) :=
  ⟨(Perfectness.dbqc_iff _).2
      ⟨⟨0, 0, inferInstanceAs (DerivedCategory.IsGE (BoxGeneration.unitD X) 0),
        inferInstanceAs (DerivedCategory.IsLE (BoxGeneration.unitD X) 0)⟩, Dqc_structureObj X⟩,
    RingedSite.isPseudoCoherent_of_isPerfect_general _ (QuasiPerfectRest.perf_structureObj X)⟩

end DbCoh

/-! ### The kernel -/

section Kernel

variable (h06UQ : Tag06UQInput B S hS) (h08IK : LP26.Tag08IKInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS) (hN : Dbcoh.ProperNoetherianInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
  (hX : IsNoetherianSpace hZ X) (hf : IsProperHom f)

include h06UQ h08IK h08GK hps hft hN hX hf in
/-- **`C_f ∈ D^b_coh(Y ×_X Y)`** for `f : Y ⟶ X` proper with `X` Noetherian. -/
theorem dbCoh_diagCone : DbCoh (pullback f f) (diagCone f) := by
  have hY := Dbcoh.isNoetherianSpace_of_isProperHom hN hZ f hX hf
  have hP := Dbcoh.isNoetherianSpace_of_isProperHom hN hZ (pullback.fst f f) hY
    (Dbcoh.isProperHom_fst hf)
  exact Dbcoh.dbCoh_obj₃ h06UQ (structureConeTriangle_distinguished (pullback.diagonal f))
    (dbCoh_structureObj _)
    (Dbcoh.dbCoh_push_of_isProper h08IK h08GK hps hft hN hZ (pullback.diagonal f) hP
      (isProperHom_diagonal f hf) (dbCoh_structureObj Y))

include h06UQ h08IK h08GK hps hft hN hX hf in
/-- **`𝓘_{Δ_f} ∈ D^b_coh(Y ×_X Y)`** (bounded, quasi-coherent and pseudo-coherent) for
`f : Y ⟶ X` proper with `X` Noetherian. -/
theorem dbCoh_diagIdeal : DbCoh (pullback f f) (diagIdeal f) :=
  Dbcoh.dbCoh_shift h06UQ (dbCoh_diagCone h06UQ h08IK h08GK hps hft hN hZ f hX hf) (-1)

end Kernel

end RelativeFM.Spaces.Elliptic
