/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.BaseChangeMates
import FourierMukai.Prelim.EssentiallyDense
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The unit of a localization splits when a complementary localization exists

Categorical lemmas for Lank 2026c, Proposition 1.4, as used in GL26 Lemma 7.20
(`lem:characterize_tor-independence`), (1) ⟹ (3) (`Spaces/Mates/ClopenSplit.lean`,
`Spaces/Mates/EssentiallyDense.lean`).  Mathlib and `FourierMukai/Prelim/BaseChangeMates.lean`
only; nothing is assumed.

* `PullPushData.isIso_counit_app_of_isIso_theta_app`: for the square `𝟙 ≫ i = 𝟙 ≫ i` (the
  kernel pair of a monomorphism `i`), the base change map
  `θ : Li^* Ri_* ⟶ R(𝟙)_* L(𝟙)^*` of GL26 Lemma-Definition 7.13 is the counit of
  `Li^* ⊣ Ri_*` up to isomorphisms; so the counit is invertible at `E` if `θ` is.
* `unitPair adj₁ adj₂ G : G ⟶ R₁L₁G ⊞ R₂L₂G`, the pair of units of two adjunctions;
  `isIso_map_unitPair`: `L₁` of it is invertible if the counit of `L₁ ⊣ R₁` is invertible at
  `L₁G` and `L₁R₂L₂G = 0`; `exists_section_unit_of_isIso_unitPair`: if the pair of units is
  invertible at `G`, the unit `G ⟶ R₁L₁G` has a section.
* `exists_retract_of_section`: a retract from a section and two isomorphisms;
  `nonempty_iso_biprod_of_isIso`: the same with a direct sum decomposition.
* `essentiallyDense₀_of_retract`: a functor every object of whose target is a retract of an
  object in its image is essentially dense (GL26 §2.1, `RelativeFM.EssentiallyDense₀`).

## Non-vacuity

The hypotheses are satisfied in `Spaces/Mates/ClopenSplit.lean` (two complementary open and
closed subspaces of an algebraic space).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace RelativeFM.BaseChangeMates.PullPushData

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

/-- `L(𝟙)^*` is fully faithful. -/
def fullyFaithfulPullId (U : S) : (P.pull (𝟙 U)).FullyFaithful :=
  (Functor.FullyFaithful.id (P.obj U)).ofIso (P.pullId U).symm

/-- `R(𝟙)_*` is fully faithful. -/
def fullyFaithfulPushId (U : S) : (P.push (𝟙 U)).FullyFaithful :=
  (Functor.FullyFaithful.id (P.obj U)).ofIso (P.pushId U).symm

/-- The base change map of the square `𝟙 ≫ i = 𝟙 ≫ i` is, up to isomorphisms, the counit
of `Li^* ⊣ Ri_*`: if `θ` is invertible at `E`, so is the counit `Li^* Ri_* E ⟶ E`. -/
theorem isIso_counit_app_of_isIso_theta_app {U W : S} (i : U ⟶ W)
    (sq : CommSq (𝟙 U) (𝟙 U) i i) (E : P.obj U) (h : IsIso ((P.theta sq).app E)) :
    IsIso ((P.adj i).counit.app E) := by
  have key : (P.theta sq).app E =
      (P.adj (𝟙 U)).unit.app ((P.pull i).obj ((P.push i).obj E)) ≫
        (P.push (𝟙 U)).map ((P.lam sq).hom.app ((P.push i).obj E)) ≫
        (P.push (𝟙 U)).map ((P.pull (𝟙 U)).map ((P.adj i).counit.app E)) := by
    simp [theta, mateEquiv]
  have : (P.pull (𝟙 U)).Full := (P.fullyFaithfulPullId U).full
  have : (P.pull (𝟙 U)).Faithful := (P.fullyFaithfulPullId U).faithful
  have hu : IsIso ((P.adj (𝟙 U)).unit.app ((P.pull i).obj ((P.push i).obj E))) :=
    inferInstance
  have hl : IsIso ((P.push (𝟙 U)).map ((P.lam sq).hom.app ((P.push i).obj E))) :=
    inferInstance
  rw [key] at h
  have h₁ := IsIso.of_isIso_comp_left
    ((P.adj (𝟙 U)).unit.app ((P.pull i).obj ((P.push i).obj E)))
    ((P.push (𝟙 U)).map ((P.lam sq).hom.app ((P.push i).obj E)) ≫
      (P.push (𝟙 U)).map ((P.pull (𝟙 U)).map ((P.adj i).counit.app E)))
  have h₂ := IsIso.of_isIso_comp_left
    ((P.push (𝟙 U)).map ((P.lam sq).hom.app ((P.push i).obj E)))
    ((P.push (𝟙 U)).map ((P.pull (𝟙 U)).map ((P.adj i).counit.app E)))
  have h₃ := (P.fullyFaithfulPushId U).isIso_of_isIso_map
    ((P.pull (𝟙 U)).map ((P.adj i).counit.app E))
  exact (P.fullyFaithfulPullId U).isIso_of_isIso_map ((P.adj i).counit.app E)

end RelativeFM.BaseChangeMates.PullPushData

namespace RelativeFM.Spaces.Mates

variable {T T₁ T₂ : Type*} [Category T] [Category T₁] [Category T₂] [Preadditive T]
  [HasBinaryBiproducts T]
  {L₁ : T ⥤ T₁} {R₁ : T₁ ⥤ T} {L₂ : T ⥤ T₂} {R₂ : T₂ ⥤ T}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- The map `G ⟶ R₁L₁G ⊞ R₂L₂G` given by the two units. -/
def unitPair (G : T) : G ⟶ R₁.obj (L₁.obj G) ⊞ R₂.obj (L₂.obj G) :=
  biprod.lift (X := R₁.obj (L₁.obj G)) (Y := R₂.obj (L₂.obj G)) (adj₁.unit.app G)
    (adj₂.unit.app G)

@[reassoc (attr := simp)]
lemma unitPair_fst (G : T) :
    unitPair adj₁ adj₂ G ≫
        (biprod.fst : R₁.obj (L₁.obj G) ⊞ R₂.obj (L₂.obj G) ⟶ _) =
      adj₁.unit.app G :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)]
lemma unitPair_snd (G : T) :
    unitPair adj₁ adj₂ G ≫
        (biprod.snd : R₁.obj (L₁.obj G) ⊞ R₂.obj (L₂.obj G) ⟶ _) =
      adj₂.unit.app G :=
  biprod.lift_snd _ _

/-- `L₁` of the pair of units is invertible when the counit of `L₁ ⊣ R₁` is invertible at
`L₁G` and `L₁R₂L₂G` is zero. -/
theorem isIso_map_unitPair [Preadditive T₁] [L₁.Additive] (G : T)
    [IsIso (adj₁.counit.app (L₁.obj G))]
    (hz : IsZero (L₁.obj (R₂.obj (L₂.obj G)))) :
    IsIso (L₁.map (unitPair adj₁ adj₂ G)) := by
  set fst : R₁.obj (L₁.obj G) ⊞ R₂.obj (L₂.obj G) ⟶ R₁.obj (L₁.obj G) := biprod.fst with hfst
  set snd : R₁.obj (L₁.obj G) ⊞ R₂.obj (L₂.obj G) ⟶ R₂.obj (L₂.obj G) := biprod.snd with hsnd
  set inl : R₁.obj (L₁.obj G) ⟶ R₁.obj (L₁.obj G) ⊞ R₂.obj (L₂.obj G) := biprod.inl with hinl
  set inr : R₂.obj (L₂.obj G) ⟶ R₁.obj (L₁.obj G) ⊞ R₂.obj (L₂.obj G) := biprod.inr with hinr
  set ε : L₁.obj (R₁.obj (L₁.obj G)) ⟶ L₁.obj G := adj₁.counit.app (L₁.obj G) with hε
  set η : G ⟶ R₁.obj (L₁.obj G) := adj₁.unit.app G with hηdef
  have hs : L₁.map snd = 0 := hz.eq_of_tgt _ _
  have h1 : L₁.map fst ≫ L₁.map inl = 𝟙 _ := by
    have ht : fst ≫ inl + snd ≫ inr = 𝟙 _ := biprod.total
    rw [← L₁.map_id, ← ht, L₁.map_add, L₁.map_comp, L₁.map_comp, hs, zero_comp, add_zero]
  have htri : L₁.map η ≫ ε = 𝟙 _ := adj₁.left_triangle_components G
  have hη : ε ≫ L₁.map η = 𝟙 _ := by
    rw [← cancel_mono ε, Category.assoc, htri, Category.comp_id, Category.id_comp]
  have hlift : unitPair adj₁ adj₂ G ≫ fst = η := unitPair_fst adj₁ adj₂ G
  have h2 : L₁.map (unitPair adj₁ adj₂ G) = L₁.map η ≫ L₁.map inl :=
    calc L₁.map (unitPair adj₁ adj₂ G)
        = L₁.map (unitPair adj₁ adj₂ G) ≫ (L₁.map fst ≫ L₁.map inl) := by
          rw [h1, Category.comp_id]
      _ = L₁.map η ≫ L₁.map inl := by rw [← Category.assoc, ← L₁.map_comp, hlift]
  refine ⟨L₁.map fst ≫ ε, ?_, ?_⟩
  · rw [← Category.assoc, ← L₁.map_comp, hlift, htri]
  · rw [h2, Category.assoc, ← Category.assoc ε, hη, Category.id_comp, h1]

/-- The two orders of the pair of units differ by the symmetry of the biproduct. -/
lemma unitPair_comp_braiding (G : T) :
    unitPair adj₁ adj₂ G ≫ (biprod.braiding _ _).hom = unitPair adj₂ adj₁ G := by
  apply biprod.hom_ext
  · simp
  · simp

/-- `L₂` of the pair of units is invertible when the counit of `L₂ ⊣ R₂` is invertible at `L₂G`
and `L₂R₁L₁G` is zero. -/
theorem isIso_map_unitPair' [Preadditive T₂] [L₂.Additive] (G : T)
    [IsIso (adj₂.counit.app (L₂.obj G))] (hz : IsZero (L₂.obj (R₁.obj (L₁.obj G)))) :
    IsIso (L₂.map (unitPair adj₁ adj₂ G)) := by
  have h := isIso_map_unitPair adj₂ adj₁ G hz
  rw [← unitPair_comp_braiding adj₁ adj₂ G, L₂.map_comp] at h
  exact IsIso.of_isIso_comp_right _ (L₂.map (biprod.braiding _ _).hom)

/-- If the pair of units is invertible at `G`, the unit of `L₁ ⊣ R₁` at `G` has a section. -/
theorem exists_section_unit_of_isIso_unitPair (G : T) [IsIso (unitPair adj₁ adj₂ G)] :
    ∃ τ : R₁.obj (L₁.obj G) ⟶ G, τ ≫ adj₁.unit.app G = 𝟙 _ :=
  ⟨(biprod.inl : R₁.obj (L₁.obj G) ⟶ R₁.obj (L₁.obj G) ⊞ R₂.obj (L₂.obj G)) ≫
      inv (unitPair adj₁ adj₂ G), by
    rw [← unitPair_fst adj₁ adj₂ G, Category.assoc, IsIso.inv_hom_id_assoc, biprod.inl_fst]⟩

/-- A retract from a section: for a natural transformation `θ : H ⟶ P ⋙ R` invertible at `F`,
a morphism `η : P F ⟶ M` with a section `τ`, and an isomorphism `R M ≅ F`, the object `F` is a
retract of `H F`. -/
theorem exists_retract_of_section {C D : Type*} [Category C] [Category D] {H : D ⥤ D}
    {P : D ⥤ C} {R : C ⥤ D} {θ : H ⟶ P ⋙ R} {F : D} (hθ : IsIso (θ.app F)) {M : C}
    (κ : R.obj M ≅ F) (τ : M ⟶ P.obj F) (η : P.obj F ⟶ M) (h : τ ≫ η = 𝟙 M) :
    ∃ (i : F ⟶ H.obj F) (r : H.obj F ⟶ F), i ≫ r = 𝟙 F :=
  ⟨κ.inv ≫ R.map τ ≫ inv (θ.app F), θ.app F ≫ R.map η ≫ κ.hom, by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← R.map_comp_assoc, h, R.map_id, Category.id_comp, Iso.inv_hom_id]⟩

/-- A direct summand from a decomposition: for `θ : H ⟶ P ⋙ R` invertible at `F`, a
decomposition `P F ≅ A ⊞ B` and an isomorphism `R A ≅ F`, with `R` additive, `H F ≅ F ⊞ R B`. -/
theorem nonempty_iso_biprod_of_isIso {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] {H : D ⥤ D} {P : D ⥤ C}
    {R : C ⥤ D} [R.Additive] {θ : H ⟶ P ⋙ R} {F : D} (hθ : IsIso (θ.app F)) {A B : C}
    (φ : P.obj F ≅ A ⊞ B) (κ : R.obj A ≅ F) : Nonempty (H.obj F ≅ F ⊞ R.obj B) :=
  haveI : PreservesBinaryBiproducts R := preservesBinaryBiproducts_of_preservesBiproducts R
  ⟨asIso (θ.app F) ≪≫ R.mapIso φ ≪≫ R.mapBiprod A B ≪≫ biprod.mapIso κ (Iso.refl _)⟩

section EssentiallyDense

open Pretriangulated

variable {C D : Type*} [Category C] [Category D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A functor `L` such that every object of the target is a retract of an object `L X` is
essentially dense in the sense of GL26 §2.1 (`RelativeFM.EssentiallyDense₀`: every object lies in
`⟨L(C)⟩₁`). -/
theorem essentiallyDense₀_of_retract (L : C ⥤ D)
    (h : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (L.obj X))) : EssentiallyDense₀ L := by
  rw [EssentiallyDense₀, ObjectProperty.triangEnvelopeIter_zero]
  refine le_antisymm le_top fun Y _ => ?_
  obtain ⟨X, ⟨r⟩⟩ := h Y
  exact ObjectProperty.prop_retractClosure
    (ObjectProperty.le_limitsClosure _ _ _
      (ObjectProperty.le_shiftClosure (A := ℤ) _ _ (L.obj_mem_essImage X))) r

end EssentiallyDense

end RelativeFM.Spaces.Mates
