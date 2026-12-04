/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Points.QuasiAffine
import Spaces.Points.Support
import Spaces.NonVacuity
import Spaces.Statements.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.SpectralPoints

/-!
# Non-vacuity of GL26 Lemmas 2.8, 2.9 (independence) and 2.19 over algebraic spaces

CLAUDE.md, verification step 5: the hypotheses of `ofHom_represents_of_mem_range`
(`Spaces/Points/Residual.lean`), `isQuasiAffineHom_of_isQuasiAffine`
(`Spaces/Points/QuasiAffine.lean`) and `isZero_pull_iff_of_point_eq` (`Spaces/Points/Support.lean`)
are satisfiable.  The witness is the spectrum of a field `k` (with `Spec k` in the site), over the
base `Spec k`:

* `ofHom_represents_of_mem_range_nonVacuity`: `t = 𝟙 : Spec k ⟶ Spec k` has the one point of
  `Spec k` in its image;
* `isQuasiAffineHom_of_isQuasiAffine_nonVacuity`: `Spec k` is quasi-separated, it is a quasi-affine
  scheme (affine), and `𝟙 : Spec k ⟶ Spec k` is a morphism from it;
* `isZero_pull_iff_of_point_eq_nonVacuity`: `0 ∈ D_qc(Spec k)`, and the tautological point
  represents the one point.

`Statements.AffineQuasiSeparatedInput` (Stacks 03JX, 03BS (3)) is an AxiomMath theorem, a tagged
input discharged in `SpacesVerified`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open ZeroObject

namespace RelativeFM.Spaces.Points

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (k : Type u) [Field k] (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of k)))

/-- `Spec k` over itself. -/
abbrev specSpace : AlgebraicSpaces B (Spec (.of k)) hk :=
  fieldSpace hk hk (𝟙 _)

/-- `Spec k` over itself is quasi-separated (an affine scheme). -/
theorem isAbsolutelyQuasiSeparated_specSpace (hqs : AffineQuasiSeparatedInput B _ hk)
    (hZ : B.Contains (⊤_ Scheme.{u})) :
    IsAbsolutelyQuasiSeparated B _ hk hZ (specSpace k B hk).1 :=
  hqs hZ ⟨fieldObject hk hk (𝟙 _), inferInstanceAs (IsAffine (Spec (.of k))), ⟨Iso.refl _⟩⟩

/-- **Lemma 2.8, non-vacuity**: the point `[𝟙]` lies in the image of `𝟙 : Spec k ⟶ Spec k`, so the
hypotheses of `ofHom_represents_of_mem_range` hold. -/
theorem ofHom_represents_of_mem_range_nonVacuity :
    (tautological hk hk (𝟙 _)).point ∈ Set.range (ptsMap (𝟙 (specSpace k B hk))) := by
  have h : Set.range (ptsMap (𝟙 (specSpace k B hk))) = {(tautological hk hk (𝟙 _)).point} := by
    rw [range_ptsMap, pts_fieldSpace_eq hk hk (𝟙 _) (ofHom (𝟙 (specSpace k B hk))).point]
  rw [h]
  exact Set.mem_singleton _

/-- **Lemma 2.19, non-vacuity**: `Spec k` is quasi-separated and a quasi-affine scheme, so
`𝟙 : Spec k ⟶ Spec k` satisfies the hypotheses of `isQuasiAffineHom_of_isQuasiAffine`. -/
theorem isQuasiAffineHom_of_isQuasiAffine_nonVacuity (hqs : AffineQuasiSeparatedInput B _ hk)
    (hZ : B.Contains (⊤_ Scheme.{u})) :
    IsAbsolutelyQuasiSeparated B _ hk hZ (specSpace k B hk).1 ∧
      Scheme.IsQuasiAffine ((BigFppfOver.toScheme B _ hk).obj (fieldObject hk hk (𝟙 _))) ∧
      Nonempty (yonedaSpace B _ hk (fieldObject hk hk (𝟙 _)) ⟶ specSpace k B hk) :=
  ⟨isAbsolutelyQuasiSeparated_specSpace k B hk hqs hZ,
    inferInstanceAs (Scheme.IsQuasiAffine (Spec (.of k))), ⟨𝟙 _⟩⟩

/-- **Lemma 2.9 (independence), non-vacuity**: `0 ∈ D_qc(Spec k)`, and the tautological point `x` of
`Spec k` satisfies `x.point = x.point`; so the hypotheses of `isZero_pull_iff_of_point_eq` hold
(with `x = y`). -/
theorem isZero_pull_iff_of_point_eq_nonVacuity :
    Dqc (specSpace k B hk) 0 ∧
      (tautological hk hk (𝟙 _)).point = (tautological hk hk (𝟙 (Spec (.of k)))).point :=
  ⟨Dqc_of_isZero (isZero_zero _), rfl⟩

end RelativeFM.Spaces.Points
