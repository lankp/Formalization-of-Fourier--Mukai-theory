/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Perfectness.Affine
import Spaces.NonVacuity
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.TriangulatedSubcategory
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PseudoCoherenceAndTorAmplitudeGeneral

/-!
# `D^b_qc` and `D^b_coh` are triangulated

Closure of `D^b_qc(X)` and `D^b_coh(X)` under cones and shifts, used throughout GL26 (cones of
units and counits in §§10–12, the cone `C_f` of §11).

## Main results

* `isGE_obj₃`, `isLE_obj₃`, `dbqc_obj₃`: in a distinguished triangle of `D(𝒪_X)` whose first two
  vertices lie in `D^b_qc(X)`, so does the third (Stacks 06UQ and the standard `t`-structure).
* `dbCoh_obj₃`, `dbCoh_shift`: `D^b_coh(X)` is closed under cones and shifts.
* `isTriangulated_dbCoh`: `D^b_coh(X)` is a triangulated subcategory of `D(𝒪_X)` (Mathlib's
  `ObjectProperty.IsTriangulated`), so `(DbCoh X).FullSubcategory` is pretriangulated.
  Pseudo-coherence: AxiomMath's `RingedSite.isPseudoCoherent_of_distinguished_general` (Stacks 08FV)
  and `RingedSite.isPseudoCoherentObject_shift`, both in the `Spaces` import closure.

## Inputs

Stacks 06UQ (`Tag06UQInput`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D^b_qc` -/

/-- `1 + (b - 1) = b` (stated apart: arithmetic tactics are slow in the context below). -/
theorem one_add_sub_one (b : ℤ) : 1 + (b - 1) = b := by
  omega

/-- In a distinguished triangle `T`, `T.obj₃ ∈ D^{≥ m}` if `T.obj₂` and `T.obj₁[1]` are. -/
theorem isGE_obj₃ {Z : AlgebraicSpaces B S hS} {T : Triangle (D B S hS Z)}
    (hT : T ∈ distTriang (D B S hS Z)) (m : ℤ)
    (e₂ : DerivedCategory.TStructure.t.IsGE T.obj₂ m)
    (e₁ : DerivedCategory.TStructure.t.IsGE (T.obj₁⟦(1 : ℤ)⟧) m) : T.obj₃.IsGE m :=
  DerivedCategory.TStructure.t.isGE₂ T.rotate (rot_of_distTriang _ hT) m e₂ e₁

/-- In a distinguished triangle `T`, `T.obj₃ ∈ D^{≤ m}` if `T.obj₂` and `T.obj₁[1]` are. -/
theorem isLE_obj₃ {Z : AlgebraicSpaces B S hS} {T : Triangle (D B S hS Z)}
    (hT : T ∈ distTriang (D B S hS Z)) (m : ℤ)
    (e₂ : DerivedCategory.TStructure.t.IsLE T.obj₂ m)
    (e₁ : DerivedCategory.TStructure.t.IsLE (T.obj₁⟦(1 : ℤ)⟧) m) : T.obj₃.IsLE m :=
  DerivedCategory.TStructure.t.isLE₂ T.rotate (rot_of_distTriang _ hT) m e₂ e₁

/-- **Two out of three for `D^b_qc`**: in a distinguished triangle of `D(𝒪_Z)`, if the first two
terms lie in `D^b_qc` then so does the third.  From Stacks 06UQ (`D_qc` is triangulated) and the
`t`-structure. -/
theorem dbqc_obj₃ (h06UQ : Tag06UQInput B S hS) {Z : AlgebraicSpaces B S hS}
    {T : Triangle (D B S hS Z)} (hT : T ∈ distTriang (D B S hS Z)) (h₁ : Dbqc Z T.obj₁)
    (h₂ : Dbqc Z T.obj₂) : Dbqc Z T.obj₃ := by
  have := Dqc_isTriangulated h06UQ Z
  have : (Dqc Z).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Z
  obtain ⟨⟨a₁, b₁, ha₁, hb₁⟩, hq₁⟩ := (Perfectness.dbqc_iff _).1 h₁
  obtain ⟨⟨a₂, b₂, ha₂, hb₂⟩, hq₂⟩ := (Perfectness.dbqc_iff _).1 h₂
  refine (Perfectness.dbqc_iff _).2 ⟨⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂,
    isGE_obj₃ hT _ ?_ ?_, isLE_obj₃ hT _ ?_ ?_⟩, (Dqc Z).ext_of_isTriangulatedClosed₃ _ hT hq₁ hq₂⟩
  · exact DerivedCategory.TStructure.t.isGE_of_ge _ _ a₂ (min_le_right _ _)
  · have : DerivedCategory.TStructure.t.IsGE (T.obj₁⟦(1 : ℤ)⟧) (a₁ - 1) :=
      DerivedCategory.TStructure.t.isGE_shift T.obj₁ a₁ 1 (a₁ - 1) (one_add_sub_one a₁)
    exact DerivedCategory.TStructure.t.isGE_of_ge _ _ (a₁ - 1) (min_le_left _ _)
  · exact DerivedCategory.TStructure.t.isLE_of_le _ b₂ _ (le_max_right _ _)
  · have : DerivedCategory.TStructure.t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (b₁ - 1) :=
      DerivedCategory.TStructure.t.isLE_shift T.obj₁ b₁ 1 (b₁ - 1) (one_add_sub_one b₁)
    exact DerivedCategory.TStructure.t.isLE_of_le _ (b₁ - 1) _ (le_max_left _ _)

/-! ### `D^b_coh` -/

variable (h06UQ : Tag06UQInput B S hS)

include h06UQ in
/-- **`D^b_coh` is closed under cones**: in a distinguished triangle of `D(𝒪_Z)` whose first two
terms lie in `D^b_coh`, so does the third. -/
theorem dbCoh_obj₃ {Z : AlgebraicSpaces B S hS} {T : Triangle (D B S hS Z)}
    (hT : T ∈ distTriang (D B S hS Z)) (h₁ : DbCoh Z T.obj₁) (h₂ : DbCoh Z T.obj₂) :
    DbCoh Z T.obj₃ :=
  ⟨dbqc_obj₃ h06UQ hT h₁.1 h₂.1,
    (RingedSite.isPseudoCoherent_of_distinguished_general
      (smallEtaleRingedSite B S hS Z.1 Z.2) T hT).1 h₁.2 h₂.2⟩

include h06UQ in
/-- **`D^b_qc` is closed under shifts.** -/
theorem dbqc_shift {Z : AlgebraicSpaces B S hS} {E : D B S hS Z} (hE : Dbqc Z E) (n : ℤ) :
    Dbqc Z (E⟦n⟧) := by
  have := Dqc_isTriangulated h06UQ Z
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (Perfectness.dbqc_iff _).1 hE
  refine (Perfectness.dbqc_iff _).2 ⟨⟨a - n, b - n, ?_, ?_⟩, (Dqc Z).le_shift n _ hq⟩
  · exact DerivedCategory.TStructure.t.isGE_shift E a n (a - n) (add_sub_cancel n a)
  · exact DerivedCategory.TStructure.t.isLE_shift E b n (b - n) (add_sub_cancel n b)

include h06UQ in
/-- **`D^b_coh` is closed under shifts.** -/
theorem dbCoh_shift {Z : AlgebraicSpaces B S hS} {E : D B S hS Z} (hE : DbCoh Z E) (n : ℤ) :
    DbCoh Z (E⟦n⟧) :=
  ⟨dbqc_shift h06UQ hE.1 n, RingedSite.isPseudoCoherentObject_shift _ hE.2 n⟩

include h06UQ in
open ZeroObject in
/-- **`D^b_coh(X)` is a triangulated subcategory of `D(𝒪_X)`**: it contains a zero object, is stable
under shifts, and is closed under extensions (the middle term of a distinguished triangle is the
cone of the inverse rotation, `dbCoh_obj₃`). -/
theorem isTriangulated_dbCoh (Z : AlgebraicSpaces B S hS) : (DbCoh Z).IsTriangulated where
  exists_zero := ⟨(0 : D B S hS Z), isZero_zero _, DbCoh_of_isZero (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun _ hE => dbCoh_shift h06UQ hE n⟩
  ext₂' _ hT h₁ h₃ := ObjectProperty.le_isoClosure _ _
    (dbCoh_obj₃ h06UQ (inv_rot_of_distTriang _ hT) (dbCoh_shift h06UQ h₃ (-1)) h₁)

end RelativeFM.Spaces.Dbcoh
