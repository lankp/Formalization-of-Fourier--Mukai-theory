/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.AppendixA.Gluing
import Spaces.AppendixA.CompactTStructure
import FourierMukai.Scheme.NeemanPreferred
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The glued and the standard `t`-structure along a recollement (proof of GL26 Lemma A.8)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Appendix A, the categorical steps of the proof of **Lemma A.8**
(`lem:etale_nbhd_preferred_class`), for a recollement `D_Z → D → D_U`
(`RelativeWeakApprox.Recollement`) with `t`-structures `sZ`, `sD`, `sU` (the standard ones in the
application) and `tZ`, `tU` (the compactly generated ones).

## Main results

* `RelativeFM.Spaces.AppendixA.le_jStar_of_le`: the bound `eq:i_shriek_right_amplitude`.
* `RelativeFM.Spaces.AppendixA.le_gluedLe_of_le`: the inclusion `eq:standard_below_glued`.
* `RelativeFM.Spaces.AppendixA.gluedLe_le_le`: the inclusion `eq:glued_below_standard`.
* `RelativeFM.Spaces.AppendixA.tStructureEquivalent_of_gluedLe`: hence the standard
  `t`-structure is equivalent to every `t`-structure whose aisle is the glued aisle.
* `RelativeFM.Spaces.AppendixA.inPreferredClass_of_recollement`: the categorical part of the
  proof of Lemma A.8, from the bound for `i^!` to the conclusion: `sD` is in the preferred
  equivalence class.

## Implementation notes

The recollement of GL26 Lemma A.4 is used in the order written in the manuscript: its closed part
`D_Z` is `D_{qc,|U| ∩ W}(U)`, with `i^* = Lj^*` and `i_* = Rj_*`, and its open part `D_U` is
`D_{qc,Z ∩ W}(X)`, with `j_!` the inclusion (the manuscript's `i_*`) and `j^*` its right adjoint
(the manuscript's `i^!`).  Compactness, generation and compactly generated aisles are those of
`Spaces/AppendixA/Gluing.lean`, for a coproduct universe `w`.

## Tags

recollement, t-structure, gluing
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated RelativeWeakApprox

namespace RelativeFM.Spaces.AppendixA

universe w vZ vD vU uZ uD uU

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]
  (R : Recollement DZ D DU) (sZ : TStructure DZ) (sD : TStructure D) (sU : TStructure DU)

/-- The bound `eq:i_shriek_right_amplitude` in the proof of GL26 **Lemma A.8**
(`lem:etale_nbhd_preferred_class`), for a recollement `D_Z → D → D_U` with `t`-structures
`sZ`, `sD`, `sU`: if `i^*` is right `t`-exact (`hi`), `i_*` has amplitude `a ≥ 0` (`ha`) and `j_!`
reflects the aisles (`hj`), then `j^*` sends `sD^{≤ n}` into `sU^{≤ n + a + 1}`.  As in the
manuscript: the gluing triangle `j_! j^* E → E → i_* i^* E →` gives
`j_! j^* E ∈ sD^{≤ n + a + 1}`.  (In the manuscript's notation `i^* = Lj^*`, `i_* = Rj_*`,
`j_!` is the inclusion called `i_*` there and `j^*` is the functor called `i^!` there.) -/
theorem le_jStar_of_le {a : ℤ} (ha0 : 0 ≤ a)
    (hi : ∀ (n : ℤ) (E : D), sD.le n E → sZ.le n (R.iStar.obj E))
    (ha : ∀ (n : ℤ) (F : DZ), sZ.le n F → sD.le (n + a) (R.iLower.obj F))
    (hj : ∀ (n : ℤ) (F : DU), sD.le n (R.jShriek.obj F) → sU.le n F)
    (n : ℤ) (E : D) (hE : sD.le n E) : sU.le (n + a + 1) (R.jStar.obj E) := by
  refine hj _ _ ?_
  have hT := inv_rot_of_distTriang _ (R.first_distinguished E)
  have h₁ : sD.IsLE (R.iLower.obj (R.iStar.obj E)) (n + a) := ⟨ha n _ (hi n E hE)⟩
  have h₁' : sD.IsLE ((R.iLower.obj (R.iStar.obj E))⟦(-1 : ℤ)⟧) (n + a + 1) :=
    sD.isLE_shift _ (n + a) (-1) (n + a + 1)
  have h₃ : sD.IsLE E (n + a + 1) := ⟨sD.le_monotone (by omega) _ hE⟩
  exact (sD.isLE₂ _ hT (n + a + 1) h₁' h₃).le

/-- The inclusion `eq:standard_below_glued` in the proof of GL26 **Lemma A.8**
(`lem:etale_nbhd_preferred_class`): if `sZ^{≤ -c_U} ⊆ tZ^{≤ 0}` and `sU^{≤ -c_Z} ⊆ tU^{≤ 0}`, and
`N ≥ max {c_U, a + 1 + c_Z}`, then `sD^{≤ -N}` lies in the glued aisle of `tZ` and `tU`. -/
theorem le_gluedLe_of_le {a cU cZ N : ℤ} (tZ : TStructure DZ) (tU : TStructure DU)
    (hi : ∀ (n : ℤ) (E : D), sD.le n E → sZ.le n (R.iStar.obj E))
    (hjs : ∀ (n : ℤ) (E : D), sD.le n E → sU.le (n + a + 1) (R.jStar.obj E))
    (hZ : sZ.le (-cU) ≤ tZ.le 0) (hU : sU.le (-cZ) ≤ tU.le 0)
    (hN₁ : cU ≤ N) (hN₂ : a + 1 + cZ ≤ N) :
    sD.le (-N) ≤ gluedLe R.iStar R.jStar tZ tU 0 := fun E hE =>
  ⟨hZ _ (sZ.le_monotone (by omega) _ (hi _ E hE)),
    hU _ (sU.le_monotone (by omega) _ (hjs _ E hE))⟩

/-- The inclusion `eq:glued_below_standard` in the proof of GL26 **Lemma A.8**
(`lem:etale_nbhd_preferred_class`): if `tZ^{≤ 0} ⊆ sZ^{≤ c_U}` and `tU^{≤ 0} ⊆ sU^{≤ c_Z}`, then
the glued aisle of `tZ` and `tU` lies in `sD^{≤ max {a + c_U, c_Z}}`, by the gluing triangle
`j_! j^* E → E → i_* i^* E →`. -/
theorem gluedLe_le_le {a cU cZ : ℤ} (tZ : TStructure DZ) (tU : TStructure DU)
    (ha : ∀ (n : ℤ) (F : DZ), sZ.le n F → sD.le (n + a) (R.iLower.obj F))
    (hj : ∀ (n : ℤ) (F : DU), sU.le n F → sD.le n (R.jShriek.obj F))
    (hZ : tZ.le 0 ≤ sZ.le cU) (hU : tU.le 0 ≤ sU.le cZ) :
    gluedLe R.iStar R.jStar tZ tU 0 ≤ sD.le (max (a + cU) cZ) := fun E hE => by
  have h₁ : sD.IsLE (R.jShriek.obj (R.jStar.obj E)) (max (a + cU) cZ) :=
    ⟨sD.le_monotone (le_max_right _ _) _ (hj _ _ (hU _ hE.2))⟩
  have h₃ : sD.IsLE (R.iLower.obj (R.iStar.obj E)) (max (a + cU) cZ) :=
    ⟨sD.le_monotone (by have := le_max_left (a + cU) cZ; omega) _ (ha _ _ (hZ _ hE.1))⟩
  exact (sD.isLE₂ _ (R.first_distinguished E) _ h₁ h₃).le

/-- The last step of the proof of GL26 **Lemma A.8** (`lem:etale_nbhd_preferred_class`): by the
inclusions `eq:standard_below_glued` and `eq:glued_below_standard`, the `t`-structure `sD` is
equivalent (Neeman 2024, Definition 2.9) to every `t`-structure `tD` whose aisle is the glued
aisle of `tZ` and `tU`. -/
theorem tStructureEquivalent_of_gluedLe {a cU cZ : ℤ} (ha0 : 0 ≤ a)
    (tZ : TStructure DZ) (tU : TStructure DU) (tD : TStructure D)
    (htD : tD.le 0 = gluedLe R.iStar R.jStar tZ tU 0)
    (hi : ∀ (n : ℤ) (E : D), sD.le n E → sZ.le n (R.iStar.obj E))
    (ha : ∀ (n : ℤ) (F : DZ), sZ.le n F → sD.le (n + a) (R.iLower.obj F))
    (hj : ∀ (n : ℤ) (F : DU), sD.le n (R.jShriek.obj F) ↔ sU.le n F)
    (hZ₁ : sZ.le (-cU) ≤ tZ.le 0) (hZ₂ : tZ.le 0 ≤ sZ.le cU)
    (hU₁ : sU.le (-cZ) ≤ tU.le 0) (hU₂ : tU.le 0 ≤ sU.le cZ) :
    NeemanPreferredM6.TStructureEquivalent sD tD := by
  have hjs := le_jStar_of_le R sZ sD sU ha0 hi ha (fun n F => (hj n F).1)
  refine ⟨max (max (max cU (a + 1 + cZ)) (max (a + cU) cZ)) 1, by omega, ?_, ?_⟩
  · rw [htD]
    refine le_trans (sD.le_monotone (by omega)) (le_gluedLe_of_le R sZ sD sU
      (N := max cU (a + 1 + cZ)) tZ tU hi hjs hZ₁ hU₁ (le_max_left _ _) (le_max_right _ _))
  · rw [htD]
    exact le_trans (gluedLe_le_le R sZ sD sU tZ tU ha (fun n F => (hj n F).2) hZ₂ hU₂)
      (sD.le_monotone (by omega))

/-! ### The categorical part of the proof of Lemma A.8 -/

section Shift

variable {C : Type uD} [Category.{vD} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [Pretriangulated C] in
/-- A shift of a compact object is compact. -/
lemma isCompactAb_shift {G : C} (hG : SumUniverse.IsCompactAb.{w} G) (m : ℤ) :
    SumUniverse.IsCompactAb.{w} (G⟦m⟧) :=
  have : (shiftEquiv C m).functor.Additive := inferInstanceAs (shiftFunctor C m).Additive
  (SumUniverse.isCompactAb_functor_obj_iff (shiftEquiv C m) G).2 hG

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The class `{G[n] : n ≥ n₀}` only depends on the isomorphism class of `G`. -/
lemma shiftTail_eq_of_iso {G G' : C} (e : G ≅ G') (n₀ : ℤ) : shiftTail G n₀ = shiftTail G' n₀ := by
  funext X
  exact propext ⟨fun ⟨n, hn, ⟨i⟩⟩ => ⟨n, hn, ⟨i ≪≫ (shiftFunctor C n).mapIso e⟩⟩,
    fun ⟨n, hn, ⟨i⟩⟩ => ⟨n, hn, ⟨i ≪≫ (shiftFunctor C n).mapIso e.symm⟩⟩⟩

end Shift

/-- `i^*(G'[m] ⊕ j_! G_U) ≅ (i^* G')[m]`, since `i^* j_! = 0`: the generator `i^* G` of
GL26 Lemma A.1 (`lem:BNP_weak_version_for_glueing`) is `(i^* G')[m]`. -/
noncomputable def iStarBiprodShiftIso (G' : D) (GU : DU) (m : ℤ) :
    R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU) ≅ (R.iStar.obj G')⟦m⟧ :=
  haveI : R.iStar.Additive := Functor.IsTriangulated.instAdditive _
  haveI := preservesBinaryBiproducts_of_preservesBiproducts R.iStar
  R.iStar.mapBiprod _ _ ≪≫
    (isoBiprodZero (IsZero.of_iso (Functor.zero_obj GU) (R.jShriekCompIStarIso.app GU))).symm ≪≫
    (R.iStar.commShiftIso m).app G'

/-- The categorical part of the proof of GL26 **Lemma A.8** (`lem:etale_nbhd_preferred_class`),
for a recollement `D_Z → D → D_U` with `t`-structures `sZ`, `sD`, `sU` (in the manuscript:
`D_{qc,|U| ∩ W}(U) → D_{qc,W}(X) → D_{qc,Z ∩ W}(X)` with the standard `t`-structures).  Assume

* `i^*` is right `t`-exact (`hi`), `i_*` has amplitude `a ≥ 0` (`ha`), `j_!` preserves and
  reflects the aisles (`hj`);
* `P` is a compact generator of `D` with `P ∈ sD^{≤ 0}`, and `i^* P` is a compact generator of
  `D_Z` (in the manuscript: GL26 Lemma A.7);
* `P_Z` is a compact object of `D_U` and `sU` is equivalent to the `t`-structure `tU` compactly
  generated by `P_Z` (in the manuscript: GL26 Lemma A.6 and P.E.C. for `Y`);
* `sZ` is equivalent to the `t`-structure compactly generated by any compact generator of `D_Z`
  (in the manuscript: P.E.C. for `U`).

Then `sD` is in the preferred equivalence class.  The proof is the manuscript's: the bound
`eq:i_shriek_right_amplitude` (`le_jStar_of_le`) gives `m > 0` with `j^* P ∈ tU^{≤ m}`; by
GL26 Lemma A.1 (`glued_tStructure_of_recollement`), `P[m] ⊕ j_! P_Z` is a compact generator of
`D` whose compactly generated `t`-structure is the gluing of the `t`-structure compactly
generated by `i^* P[m]` and `tU`; the inclusions `eq:standard_below_glued` and
`eq:glued_below_standard` (`tStructureEquivalent_of_gluedLe`) conclude. -/
theorem inPreferredClass_of_recollement [LocallySmall.{w} DZ] [HasCoproducts.{w} DZ]
    [LocallySmall.{w} D] [HasCoproducts.{w} D] {a : ℤ} (ha0 : 0 ≤ a)
    (hi : ∀ (n : ℤ) (E : D), sD.le n E → sZ.le n (R.iStar.obj E))
    (ha : ∀ (n : ℤ) (F : DZ), sZ.le n F → sD.le (n + a) (R.iLower.obj F))
    (hj : ∀ (n : ℤ) (F : DU), sD.le n (R.jShriek.obj F) ↔ sU.le n F)
    (P : D) (hPc : SumUniverse.IsCompactAb.{w} P) (hPg : IsPaperGenerator P) (hP0 : sD.le 0 P)
    (hiPc : SumUniverse.IsCompactAb.{w} (R.iStar.obj P)) (hiPg : IsPaperGenerator (R.iStar.obj P))
    (PZ : DU) (hPZc : SumUniverse.IsCompactAb.{w} PZ)
    (tU : TStructure DU) (htU : tU.le 0 = SumUniverse.Coprod.{w} (shiftTail PZ 0))
    (hU : NeemanPreferredM6.TStructureEquivalent sU tU)
    (hZ : ∀ GZ : DZ, SumUniverse.IsCompactAb.{w} GZ → IsPaperGenerator GZ →
      ∀ tZ : TStructure DZ, tZ.le 0 = SumUniverse.Coprod.{w} (shiftTail GZ 0) →
        NeemanPreferredM6.TStructureEquivalent sZ tZ) :
    SumUniverse.InPreferredClass.{w} sD := by
  -- the bound `eq:i_shriek_right_amplitude`
  have hjs := le_jStar_of_le R sZ sD sU ha0 hi ha (fun n F => (hj n F).1)
  -- the constant `c_Z`, and `m = a + 1 + c_Z > 0` with `j^* P ∈ tU^{≤ m}`
  obtain ⟨cZ, hcZ, hU₁, hU₂⟩ := hU
  have hjP : tU.le (a + 1 + cZ) (R.jStar.obj P) := by
    have h := NeemanPreferredM6.shift_aisle_inclusion hU₁ (-(a + 1 + cZ))
    rw [show -cZ - -(a + 1 + cZ) = 0 + a + 1 by omega,
      show (0 : ℤ) - -(a + 1 + cZ) = a + 1 + cZ by omega] at h
    exact h _ (hjs 0 P hP0)
  -- Lemma A.1 for the recollement, in the order written
  obtain ⟨hGc, hGg, -, -, hA1⟩ :=
    glued_tStructure_of_recollement R PZ hPZc P hPc hPg tU htU (a + 1 + cZ) hjP
  -- the `t`-structure on `D_Z` compactly generated by `i^* P[m]`, and the constant `c_U`
  obtain ⟨tZ, htZ⟩ := exists_tStructure_le_zero_eq_coprod.{w} ((R.iStar.obj P)⟦a + 1 + cZ⟧)
    (isCompactAb_shift hiPc _)
  obtain ⟨cU, -, hZ₁, hZ₂⟩ := hZ _ (isCompactAb_shift hiPc _) (isPaperGenerator_shift hiPg _)
    tZ htZ
  have htZ' : tZ.le 0 = SumUniverse.Coprod.{w}
      (shiftTail (R.iStar.obj (P⟦a + 1 + cZ⟧ ⊞ R.jShriek.obj PZ)) 0) := by
    rw [htZ, shiftTail_eq_of_iso (iStarBiprodShiftIso R P PZ (a + 1 + cZ)) 0]
  -- the `t`-structure compactly generated by `P[m] ⊕ j_! P_Z` is the glued one
  obtain ⟨tD, htD⟩ := exists_tStructure_le_zero_eq_coprod.{w} (P⟦a + 1 + cZ⟧ ⊞ R.jShriek.obj PZ)
    hGc
  exact ⟨_, tD, hGc, hGg, htD, tStructureEquivalent_of_gluedLe R sZ sD sU ha0 tZ tU tD
    (htD.trans (hA1 tZ htZ').1) hi ha hj hZ₁ hZ₂ hU₁ hU₂⟩

end RelativeFM.Spaces.AppendixA
