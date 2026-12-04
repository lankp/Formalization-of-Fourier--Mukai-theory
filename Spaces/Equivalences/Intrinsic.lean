/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Generation

/-!
# Equivalences restrict to intrinsically defined subcategories

Categorical lemmas for GL26 **Remark 2.6** (`rmk:equivalences_induced`): Guisado Villalgordo–Lank,
*Relative Fourier–Mukai theory for algebraic spaces*, §2.1.

For "(1) ⇒ (2) ⇒ (3) ⇒ (4)" (an equivalence `D_qc(Y₁) ≃ D_qc(Y₂)` restricts to `D^-_coh`, then
to `D^b_coh`, then to `Perf`), GL26 cites Canonaco–Haesemeyer–Neeman–Stellari, *The passage among
the subcategories of weakly approximable triangulated categories*, Theorem B, and gives the direct
argument, which is the one formalized: for Noetherian algebraic spaces each of these subcategories
is cut out of the previous one by a condition on `Hom` groups and shifts (`Spaces/Equivalences/`).
This file holds the part that is pure category theory.

## What is proved

For `F : C ⥤ D` restricting to an equivalence `P → Q` (`Statements.IsEquivalenceOn`):

* `isEquivalenceOn_inf`: if `I`, `J` are properties with `I X ↔ J (F X)` for `X` in `P`, then `F`
  restricts to an equivalence `P ∩ I → Q ∩ J`;
* `forall_shift_hom_eq_zero_iff`: for `G`, `X`, `G[t]` in `P`, every map `G[t] ⟶ X` is zero iff
  every map `(F G)[t] ⟶ F X` is zero (`F` commuting with shifts);
  `forall_shift_hom_eq_zero_iff_of_fullyFaithful`: the same for a fully faithful functor;
* `homBoundedBelow P`: the objects `X` such that for every `G` in `P`, `Hom(G[t], X) = 0` for
  `t ≫ 0`; `homologicallyFinite P`: the objects `E` such that for every `X` in `P`,
  `Hom(E[t], X) = 0` for `t ≪ 0` (that is, `Hom(E, X[n]) = 0` for `n ≫ 0`);
* `homBoundedBelow_iff`, `homologicallyFinite_iff`: these are preserved and reflected by `F` on
  `P`; hence `isEquivalenceOn_homBoundedBelow`, `isEquivalenceOn_homologicallyFinite`.

Nothing is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces.Statements RelativeFM.Spaces.DescentAscent

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- **Restriction of an equivalence to an intrinsic subclass**: if `F` restricts to an equivalence
`P → Q` and `I X ↔ J (F X)` for every `X` in `P`, then `F` restricts to an equivalence
`P ∩ I → Q ∩ J`. -/
theorem isEquivalenceOn_inf {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (hF : IsEquivalenceOn P Q F) (I : ObjectProperty C) (J : ObjectProperty D)
    [J.IsClosedUnderIsomorphisms] (hIJ : ∀ X, P X → (I X ↔ J (F.obj X))) :
    IsEquivalenceOn (fun X => P X ∧ I X) (fun Y => Q Y ∧ J Y) F := by
  have hff := DescentAscent.IsEquivalenceOn.fullyFaithfulOn hF
  refine isEquivalenceOn_of_fullyFaithfulOn
    (FullyFaithfulOn.mono hff (fun _ h => h.1) fun X hX =>
      ⟨hff.choose X hX.1, (hIJ X hX.1).1 hX.2⟩) fun Y hY => ?_
  obtain ⟨X, hX, ⟨e⟩⟩ := DescentAscent.IsEquivalenceOn.exists_iso hF hY.1
  exact ⟨X, ⟨hX, (hIJ X hX).2 (J.prop_of_iso e hY.2)⟩, ⟨e⟩⟩

section Shift

variable [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]

/-- For `F` fully faithful on `P` and commuting with shifts, and `G[t]`, `X` in `P`: every map
`G[t] ⟶ X` is zero iff every map `(F G)[t] ⟶ F X` is zero. -/
theorem forall_shift_hom_eq_zero_iff {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    [F.CommShift ℤ] [F.PreservesZeroMorphisms] (hF : FullyFaithfulOn P Q F) {G X : C} (t : ℤ)
    (hG : P (G⟦t⟧)) (hX : P X) :
    (∀ g : G⟦t⟧ ⟶ X, g = 0) ↔ ∀ g : (F.obj G)⟦t⟧ ⟶ F.obj X, g = 0 := by
  have hb := FullyFaithfulOn.map_bijective hF hG hX
  constructor
  · intro h g
    obtain ⟨a, ha⟩ := hb.2 ((F.commShiftIso t).hom.app G ≫ g)
    rw [h a, Functor.map_zero] at ha
    rw [← cancel_epi ((F.commShiftIso t).hom.app G), ← ha, comp_zero]
  · intro h g
    apply hb.1
    rw [Functor.map_zero, ← cancel_epi ((F.commShiftIso t).inv.app G), comp_zero]
    exact h _

/-- For a fully faithful functor `L` commuting with shifts: every map `H[n] ⟶ Y` is zero iff
every map `(L H)[n] ⟶ L Y` is zero. -/
theorem forall_shift_hom_eq_zero_iff_of_fullyFaithful {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] (L : C ⥤ D) [L.CommShift ℤ]
    [L.Full] [L.Faithful] [L.PreservesZeroMorphisms] (H Y : C) (n : ℤ) :
    (∀ f : H⟦n⟧ ⟶ Y, f = 0) ↔ ∀ g : (L.obj H)⟦n⟧ ⟶ L.obj Y, g = 0 := by
  constructor
  · intro h g
    have h1 := congrArg L.map (h (L.preimage ((L.commShiftIso n).hom.app H ≫ g)))
    rw [L.map_preimage, Functor.map_zero] at h1
    rw [← cancel_epi ((L.commShiftIso n).hom.app H), h1, comp_zero]
  · intro h f
    apply L.map_injective
    rw [Functor.map_zero, ← cancel_epi ((L.commShiftIso n).inv.app H), comp_zero]
    exact h _

/-- **Bounded below relative to `P`**: the objects `X` such that for every `G` in `P`,
`Hom(G[t], X) = 0` for `t ≫ 0` (equivalently `Hom(G, X[n]) = 0` for `n ≪ 0`). -/
def homBoundedBelow (P : ObjectProperty C) : ObjectProperty C := fun X =>
  ∀ G, P G → ∃ i : ℤ, ∀ t : ℤ, i ≤ t → ∀ g : G⟦t⟧ ⟶ X, g = 0

/-- **Homologically finite relative to `P`**: the objects `E` such that for every `X` in `P`,
`Hom(E[t], X) = 0` for `t ≪ 0` (equivalently `Hom(E, X[n]) = 0` for `n ≫ 0`). -/
def homologicallyFinite (P : ObjectProperty C) : ObjectProperty C := fun E =>
  ∀ X, P X → ∃ i : ℤ, ∀ t : ℤ, t ≤ i → ∀ g : E⟦t⟧ ⟶ X, g = 0

instance (P : ObjectProperty C) : (homBoundedBelow P).IsClosedUnderIsomorphisms :=
  ⟨fun {X Y} e h G hG => by
    obtain ⟨i, hi⟩ := h G hG
    refine ⟨i, fun t ht g => ?_⟩
    rw [← cancel_mono e.inv, zero_comp]
    exact hi t ht _⟩

instance (P : ObjectProperty C) : (homologicallyFinite P).IsClosedUnderIsomorphisms :=
  ⟨fun {X Y} e h Z hZ => by
    obtain ⟨i, hi⟩ := h Z hZ
    refine ⟨i, fun t ht g => ?_⟩
    rw [← cancel_epi ((shiftFunctor C t).map e.hom), comp_zero]
    exact hi t ht _⟩

variable {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} [F.CommShift ℤ]
  [F.PreservesZeroMorphisms]

/-- An equivalence `P → Q` commuting with shifts preserves and reflects boundedness below
relative to `P`, `Q`. -/
theorem homBoundedBelow_iff (hF : IsEquivalenceOn P Q F) (hP : ∀ G (t : ℤ), P G → P (G⟦t⟧))
    {X : C} (hX : P X) : homBoundedBelow P X ↔ homBoundedBelow Q (F.obj X) := by
  have hff := DescentAscent.IsEquivalenceOn.fullyFaithfulOn hF
  constructor
  · intro h G' hG'
    obtain ⟨G, hG, ⟨e⟩⟩ := DescentAscent.IsEquivalenceOn.exists_iso hF hG'
    obtain ⟨i, hi⟩ := h G hG
    refine ⟨i, fun t ht g => ?_⟩
    rw [← cancel_epi ((shiftFunctor D t).map e.inv), comp_zero]
    exact (forall_shift_hom_eq_zero_iff hff t (hP G t hG) hX).1 (hi t ht) _
  · intro h G hG
    obtain ⟨i, hi⟩ := h (F.obj G) (hff.choose G hG)
    exact ⟨i, fun t ht => (forall_shift_hom_eq_zero_iff hff t (hP G t hG) hX).2 (hi t ht)⟩

/-- An equivalence `P → Q` commuting with shifts preserves and reflects homological finiteness
relative to `P`, `Q`. -/
theorem homologicallyFinite_iff (hF : IsEquivalenceOn P Q F) (hP : ∀ G (t : ℤ), P G → P (G⟦t⟧))
    {E : C} (hE : P E) : homologicallyFinite P E ↔ homologicallyFinite Q (F.obj E) := by
  have hff := DescentAscent.IsEquivalenceOn.fullyFaithfulOn hF
  constructor
  · intro h X' hX'
    obtain ⟨X, hX, ⟨e⟩⟩ := DescentAscent.IsEquivalenceOn.exists_iso hF hX'
    obtain ⟨i, hi⟩ := h X hX
    refine ⟨i, fun t ht g => ?_⟩
    rw [← cancel_mono e.hom, zero_comp]
    exact (forall_shift_hom_eq_zero_iff hff t (hP E t hE) hX).1 (hi t ht) _
  · intro h X hX
    obtain ⟨i, hi⟩ := h (F.obj X) (hff.choose X hX)
    exact ⟨i, fun t ht => (forall_shift_hom_eq_zero_iff hff t (hP E t hE) hX).2 (hi t ht)⟩

/-- An equivalence `P → Q` commuting with shifts restricts to the objects bounded below
relative to `P`, `Q`. -/
theorem isEquivalenceOn_homBoundedBelow (hF : IsEquivalenceOn P Q F)
    (hP : ∀ G (t : ℤ), P G → P (G⟦t⟧)) :
    IsEquivalenceOn (fun X => P X ∧ homBoundedBelow P X) (fun Y => Q Y ∧ homBoundedBelow Q Y) F :=
  isEquivalenceOn_inf hF _ _ fun _ hX => homBoundedBelow_iff hF hP hX

/-- An equivalence `P → Q` commuting with shifts restricts to the homologically finite objects
relative to `P`, `Q`. -/
theorem isEquivalenceOn_homologicallyFinite (hF : IsEquivalenceOn P Q F)
    (hP : ∀ G (t : ℤ), P G → P (G⟦t⟧)) :
    IsEquivalenceOn (fun X => P X ∧ homologicallyFinite P X)
      (fun Y => Q Y ∧ homologicallyFinite Q Y) F :=
  isEquivalenceOn_inf hF _ _ fun _ hX => homologicallyFinite_iff hF hP hX

end Shift

end RelativeFM.Spaces.Equivalences
