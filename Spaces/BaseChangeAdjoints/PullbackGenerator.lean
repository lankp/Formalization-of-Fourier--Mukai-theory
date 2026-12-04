/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.AppendixA.Support
import Spaces.Dbcoh.Converse
import Spaces.BoxGeneration.Lemma54

/-!
# Lemma A.7 at `W = |X|`: pulled-back compact generators of `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), proof of
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`): "since `g'` is quasi-affine,
`L(g')^*P` is a compact generator of `D_qc(X')` by Lemma A.7 (`lem:pullback_compact_generator`)".

* `PullbackCompactGeneratorStatement`: GL26 Lemma A.7 as a statement, with the binders of
  `SpacesVerified.isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional`
  (where it is proved).  Elaborated in the instance
  environment of `Spaces/AppendixA/`.
* `isCompactGeneratorQc_pullQc`: its case `W = |X|`, in the language of `IsCompactGeneratorQc`
  (`BoxGeneration`, used by Lemma 5.13): `Lf^*P` is a compact generator of `D_qc(Y)` for `f`
  quasi-affine and `P` a compact generator of `D_qc(X)`.

## Inputs

`Tag06UQInput`, `SupportTriangulatedInput` (the triangulated-subcategory instances),
`Tag0AEDInput`, `Tag09M8Input` (compact = perfect), `PerfectPullbackInput` (Stacks 08H6),
`Tag08F4Input`, `PullbackSupportInput` (for `pullZ`).

## Non-vacuity

`IsCompactGeneratorQc` is inhabited (`BoxGeneration.exists_isCompactGeneratorQc`); quasi-affine
morphisms include the identity (`Spaces/BaseChangeAdjoints/NonVacuity.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.Spaces.BaseChangeAdjoints

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
attribute [local instance] pointTopology

open Supported LP26 AppendixA BoxGeneration

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (h08F4 : Tag08F4Input B S hS) (hpb : PullbackSupportInput B S hS)

/-- **Lemma A.7** (`lem:pullback_compact_generator`), as a statement: for `f : Y ⟶ X` quasi-affine
between quasi-compact quasi-separated algebraic spaces and `W ⊆ |X|` closed with quasi-compact
complement, if `G` is a compact generator of `D_{qc,W}(X)` then `Lf^*G` is a compact generator of
`D_{qc,f⁻¹(W)}(Y)`.  The binders are those of
`SpacesVerified.isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional`,
with the
inputs `Tag08F4Input`, `PullbackSupportInput` of `pullZ` and the triangulated-subcategory instances
as arguments (as in `AppendixA.isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative`);
`SpacesVerified` proves it
(`isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional`). -/
def PullbackCompactGeneratorStatement : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    [(qcohDerived Y).IsTriangulated] [(qcohDerived X).IsTriangulated]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)],
    IsQuasiCompactSpace B S hS Y.1 → IsAbsolutelyQuasiSeparated B S hS hZ Y.1 →
    IsQuasiCompactSpace B S hS X.1 → IsAbsolutelyQuasiSeparated B S hS hZ X.1 →
    ∀ (f : Y ⟶ X), Statements.IsQuasiAffineHom f →
    ∀ (W : Set (points B S hS X.1)), IsClosed W → _root_.IsCompact Wᶜ →
    ∀ (G : DqcZ X W), IsCompactObject.{u} G → IsPaperGenerator G →
      IsCompactObject.{u} ((pullZ h08F4 hpb f W).obj G) ∧
        IsPaperGenerator ((pullZ h08F4 hpb f W).obj G)

variable (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AED : Tag0AEDInput B S hS) (h09M8 : Tag09M8Input B S hS) (hpp : PerfectPullbackInput B S hS)

include h06 hsuppT h0AED h09M8 hpp in
/-- **Lemma A.7 at `W = |X|`**: for `f : Y ⟶ X` quasi-affine between quasi-compact quasi-separated
algebraic spaces, `Lf^*P` is a compact generator of `D_qc(Y)` (`IsCompactGeneratorQc`) whenever `P`
is one of `D_qc(X)`.  Compactness: `Lf^*P` is perfect (Stacks 08H6) and Stacks 09M8; generation:
`PullbackCompactGeneratorStatement` at `W = |X|` (`D_{qc,|X|}(X) = D_qc(X)`). -/
theorem isCompactGeneratorQc_pullQc (hA7 : PullbackCompactGeneratorStatement h08F4 hpb)
    (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (f : Y ⟶ X) (hf : Statements.IsQuasiAffineHom f)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hP : IsCompactGeneratorQc P) :
    IsCompactGeneratorQc ((pullQc h08F4 f).obj P) := by
  have := isTriangulated_qcohDerived h06 X
  have := isTriangulated_qcohDerived h06 Y
  have := fun T => isTriangulated_support hsuppT X T
  have := fun T => isTriangulated_support hsuppT Y T
  have hTc : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  let G : DqcZ X Set.univ := ⟨P, fun _ => Set.subset_univ _⟩
  have hPp : Perf X (qcObj P) := (h09M8 hZ X hXqc hXqs P).1 hP.1
  have hGc : IsCompactObject.{u} G :=
    (h0AED hZ X hXqc hXqs Set.univ isClosed_univ hTc G).2 hPp
  have hGg : IsPaperGenerator G := by
    intro F hF
    have h0 : IsZero ((ιZ X Set.univ).obj F) :=
      hP.2 _ F.obj.property fun n g =>
        (Dbcoh.forall_shift_hom_eq_zero_iff X Set.univ G F n).1 (hF n) g
    exact IsZero.of_full_of_faithful_of_isZero (ιZ X Set.univ) F h0
  obtain ⟨-, hgen⟩ := hA7 hZ hYqc hYqs hXqc hXqs f hf Set.univ isClosed_univ hTc G hGc hGg
  refine ⟨(h09M8 hZ Y hYqc hYqs _).2 (hpp f _ hPp), fun E hE horth => ?_⟩
  let T := pointsMap B S hS Y.1 f.hom ⁻¹' (Set.univ : Set (points B S hS X.1))
  let E' : DqcZ Y T :=
    ⟨⟨E, hE⟩, (cohomologySupportedOn_iff_supp_subset Y T E).2 (by simp [T])⟩
  let F := ιZ Y T
  have hz : IsZero E' := hgen fun n g => by
    apply F.map_injective
    rw [Functor.map_zero, ← cancel_epi ((F.commShiftIso n).inv.app _), comp_zero]
    exact horth n _
  exact F.map_isZero hz

end RelativeFM.Spaces.BaseChangeAdjoints
