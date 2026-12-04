/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Statements.Notions
import Spaces.Stacks.Bridges
import FourierMukai.Prelim.Neeman51
import FourierMukai.Prelim.Lemma25
import StacksFrontier.Homology.Devissage.CompactGeneratedNatTransLocallySmall

/-!
# GL26 Lemma 10.9, categorical core: testing full faithfulness on compacts and on a generator

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10
(`sec:fully_faithful_and_equivalences`).  The proof of **Lemma 10.9** (`lem:equivalences_induced`)
is categorical once the integral transform `Φ_K`, its right adjoint `Φ_{K'}` (Proposition 9.3)
and the subcategories `Perf ⊆ D^b_coh` are given.  This file proves that categorical part for
an adjunction `F ⊣ R` of pretriangulated categories with a compact generator, compactness being
against `Type w`-indexed direct sums (`SumUniverse.IsCompactAb.{w}`, Stacks 07LS; for `D_qc` of an
algebraic space, `w = u` while the Hom universe is `u + 1`).

## What is proved

* `isIso_of_bijective_postcomp_of_detects`: a morphism `f` such that postcomposition with `f` is
  bijective on morphisms out of every object of a shift-stable class detecting zero is an
  isomorphism (Stacks 09SJ, the criterion of AxiomMath's
  `IsWeakTriangulatedGenerator.isIso_of_bijective_comp_shiftClosure`, whose module is outside
  the `Spaces` closure; the proof is the tree's
  `ObjectProperty.isIso_of_localizingGenerator_postcomp_bijective` with zero detection in place of
  localizing generation); `isIso_of_bijective_postcomp`: the case of the compact objects.
* `isIso_unit_app_of_fullyFaithfulOn`: if `F` restricts to a fully faithful functor on compact
  objects, the unit of `F ⊣ R` is invertible at every compact object.
* `isIso_unit_of_generator`, `isIso_counit_of_generator`: the unit (counit) is invertible as soon
  as it is invertible at a compact generator `G` (AxiomMath's dévissage
  `isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`, Stacks 09SN, for
  `LocallySmall` categories; the shifts of `G` are handled by the compatibility of the unit with
  the shift).
* `fullyFaithful_tfae` and `isEquivalence_tfae`: **the categorical form of Lemma 10.9**.  Let
  `F` preserve compact objects, let `Q ⊇ (compacts)` and `Q' ⊇ (compacts)` with `F(Q) ⊆ Q'`
  (and `R(Q') ⊆ Q` for equivalences).  Then the following are equivalent: `F` is fully faithful
  (an equivalence); `F` restricts to a fully faithful functor (an equivalence) `Q → Q'`; `F`
  restricts to a fully faithful functor (an equivalence) on compact objects; the unit is
  invertible at `G₁` (and the counit at `G₂`) — GL26's "in particular" clause.
  `isEquivalence_of_isEquivalenceOn`: (2) ⇒ (1) for equivalences without `R(Q') ⊆ Q`.

## Relation to GL26's proof

GL26 proves "fully faithful on `Perf` ⇒ fully faithful" with the *left* adjoint `Φ_{K''}`
(Lemma 9.5).  Here the *right* adjoint is used: for `P, A` compact, `Hom(A, P) → Hom(A, RFP)` is
`Hom(A, P) → Hom(FA, FP)` followed by adjunction, so the unit at `P` is invertible by the
criterion above.  The right adjoint preserves coproducts because `F` preserves compact objects
(Neeman 1996, Theorem 5.1: `Adjunction.preservesColimitsOfShape_iff`, `Prelim/Neeman51.lean`), so
the iso-locus of the unit is all of the category (dévissage).  The equivalence case is GL26's
argument with the counit.  The comparison with the paper is recorded at Lemma 10.9
(`Spaces/DescentAscent/Lemma109.lean`).

## Hypotheses

Pretriangulated categories, `LocallySmall.{w}` with `Type w`-indexed coproducts, a compact
generator in the paper's sense (`IsPaperGenerator`: zero is detected by the shifts of `G`, GL26
§2.1), `F` triangulated.  No assumption beyond Mathlib, AxiomMath's dévissage and the tree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated RelativeWeakApprox

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces.Statements

universe w v₁ v₂ u₁ u₂

/-! ### Restriction to full subcategories through bijectivity on morphisms -/

section Restriction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- If `F` restricts to a fully faithful functor `P → Q`, then `F` is bijective on morphisms
between objects of `P`. -/
theorem FullyFaithfulOn.map_bijective {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (hF : FullyFaithfulOn P Q F) {X Y : C} (hX : P X) (hY : P Y) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  obtain ⟨h, hfull, hfaith⟩ := hF
  let Φ := Q.lift (P.ι ⋙ F) fun X => h X.obj X.property
  refine ⟨fun a b hab => ?_, fun φ => ?_⟩
  · have : Φ.map (ObjectProperty.homMk a : (⟨X, hX⟩ : P.FullSubcategory) ⟶ ⟨Y, hY⟩) =
        Φ.map (ObjectProperty.homMk b) := by
      ext
      exact hab
    exact congrArg (fun g => g.hom) (Φ.map_injective this)
  · refine ⟨(Φ.preimage (ObjectProperty.homMk φ : Φ.obj ⟨X, hX⟩ ⟶ Φ.obj ⟨Y, hY⟩)).hom, ?_⟩
    exact congrArg (fun g => g.hom) (Φ.map_preimage (ObjectProperty.homMk φ :
      Φ.obj ⟨X, hX⟩ ⟶ Φ.obj ⟨Y, hY⟩))

/-- Conversely, if `F` maps `P` into `Q` and is bijective on morphisms between objects of `P`,
it restricts to a fully faithful functor `P → Q`. -/
theorem fullyFaithfulOn_of_bijective {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (h : ∀ X, P X → Q (F.obj X))
    (hb : ∀ X Y, P X → P Y → Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) :
    FullyFaithfulOn P Q F := by
  refine ⟨h, ⟨fun {X Y} φ => ?_⟩, ⟨fun {X Y} a b hab => ?_⟩⟩
  · obtain ⟨a, ha⟩ := (hb X.obj Y.obj X.property Y.property).2 φ.hom
    exact ⟨ObjectProperty.homMk a, by ext; exact ha⟩
  · ext
    exact (hb X.obj Y.obj X.property Y.property).1 (congrArg (fun g => g.hom) hab)

/-- A fully faithful functor mapping `P` into `Q` restricts to a fully faithful functor
`P → Q`. -/
theorem fullyFaithfulOn_of_full_faithful {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} [F.Full] [F.Faithful] (h : ∀ X, P X → Q (F.obj X)) : FullyFaithfulOn P Q F :=
  fullyFaithfulOn_of_bijective h fun X Y _ _ =>
    (Functor.FullyFaithful.ofFullyFaithful F).map_bijective X Y

/-- If `F` restricts to a fully faithful functor `P → Q`, `P' ≤ P` and `F` maps `P'` into
`Q'`, then `F` restricts to a fully faithful functor `P' → Q'`. -/
theorem FullyFaithfulOn.mono {P P' : ObjectProperty C} {Q Q' : ObjectProperty D} {F : C ⥤ D}
    (hF : FullyFaithfulOn P Q F) (hP : P' ≤ P) (h : ∀ X, P' X → Q' (F.obj X)) :
    FullyFaithfulOn P' Q' F :=
  fullyFaithfulOn_of_bijective h fun _ _ hX hY =>
    FullyFaithfulOn.map_bijective hF (hP _ hX) (hP _ hY)

/-- An equivalence `P → Q` induced by `F` is in particular fully faithful. -/
theorem IsEquivalenceOn.fullyFaithfulOn {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hF : IsEquivalenceOn P Q F) : FullyFaithfulOn P Q F := by
  obtain ⟨h, _⟩ := hF
  exact ⟨h, inferInstance, inferInstance⟩

/-- If `F` induces an equivalence `P → Q`, every object of `Q` is isomorphic to `F A` for some
`A` in `P`. -/
theorem IsEquivalenceOn.exists_iso {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (hF : IsEquivalenceOn P Q F) {Y : D} (hY : Q Y) : ∃ X, P X ∧ Nonempty (Y ≅ F.obj X) := by
  obtain ⟨h, _⟩ := hF
  let Φ := Q.lift (P.ι ⋙ F) fun X => h X.obj X.property
  refine ⟨(Φ.objPreimage ⟨Y, hY⟩).obj, (Φ.objPreimage ⟨Y, hY⟩).property,
    ⟨(Q.ι.mapIso (Φ.objObjPreimageIso ⟨Y, hY⟩)).symm⟩⟩

/-- `F` induces an equivalence `P → Q` as soon as it restricts to a fully faithful functor
`P → Q` whose image meets every isomorphism class of `Q`. -/
theorem isEquivalenceOn_of_fullyFaithfulOn {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hF : FullyFaithfulOn P Q F)
    (hes : ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (Y ≅ F.obj X)) : IsEquivalenceOn P Q F := by
  obtain ⟨h, hfull, hfaith⟩ := hF
  refine ⟨h, { full := hfull, faithful := hfaith, essSurj := ⟨fun Y => ?_⟩ }⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := hes Y.obj Y.property
  exact ⟨⟨X, hX⟩, ⟨Q.isoMk e.symm⟩⟩

/-- `F` restricts to a fully faithful functor `P → Q` iff it maps `P` into `Q` and is bijective on
morphisms between objects of `P`. -/
theorem fullyFaithfulOn_iff {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} :
    FullyFaithfulOn P Q F ↔ (∀ X, P X → Q (F.obj X)) ∧
      ∀ X Y, P X → P Y → Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  ⟨fun hF => ⟨hF.choose, fun _ _ hX hY => FullyFaithfulOn.map_bijective hF hX hY⟩,
    fun ⟨h, hb⟩ => fullyFaithfulOn_of_bijective h hb⟩

/-- `F` induces an equivalence `P → Q` iff it restricts to a fully faithful functor `P → Q`
whose image meets every isomorphism class of `Q`. -/
theorem isEquivalenceOn_iff {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} :
    IsEquivalenceOn P Q F ↔
      FullyFaithfulOn P Q F ∧ ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (Y ≅ F.obj X) :=
  ⟨fun hF => ⟨IsEquivalenceOn.fullyFaithfulOn hF, fun _ hY => IsEquivalenceOn.exists_iso hF hY⟩,
    fun ⟨h, hes⟩ => isEquivalenceOn_of_fullyFaithfulOn h hes⟩

/-- On properties satisfied by every object, "fully faithful on `P → Q`" is "fully faithful". -/
theorem fullyFaithfulOn_iff_of_forall {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hP : ∀ X, P X) (hQ : ∀ Y, Q Y) : FullyFaithfulOn P Q F ↔ F.Full ∧ F.Faithful := by
  rw [fullyFaithfulOn_iff]
  refine ⟨fun ⟨_, hb⟩ => ⟨⟨fun {X Y} φ => (hb X Y (hP X) (hP Y)).2 φ⟩,
    ⟨fun {X Y} _ _ h => (hb X Y (hP X) (hP Y)).1 h⟩⟩, fun ⟨_, _⟩ => ⟨fun X _ => hQ _,
    fun X Y _ _ => (Functor.FullyFaithful.ofFullyFaithful F).map_bijective X Y⟩⟩

/-- On properties satisfied by every object, "an equivalence `P → Q`" is "an equivalence". -/
theorem isEquivalenceOn_iff_of_forall {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hP : ∀ X, P X) (hQ : ∀ Y, Q Y) : IsEquivalenceOn P Q F ↔ F.IsEquivalence := by
  rw [isEquivalenceOn_iff, fullyFaithfulOn_iff_of_forall hP hQ]
  refine ⟨fun ⟨⟨_, _⟩, hes⟩ => { essSurj := ⟨fun Y => ?_⟩ }, fun _ => ⟨⟨inferInstance,
    inferInstance⟩, fun Y _ => ⟨F.objPreimage Y, hP _, ⟨(F.objObjPreimageIso Y).symm⟩⟩⟩⟩
  obtain ⟨X, -, ⟨e⟩⟩ := hes Y (hQ Y)
  exact ⟨X, ⟨e.symm⟩⟩

/-- **Restriction along full subcategories.**  Let `F : C ⥤ D` and
`F' : P.FullSubcategory ⥤ P'.FullSubcategory` agree up to `e : F' ⋙ P'.ι ≅ P.ι ⋙ F`, and let
`Q ≤ P`, `Q'` closed under isomorphisms.  Then `F` restricts to a fully faithful functor `Q → Q'`
iff `F'` restricts to one on the corresponding properties of the full subcategories. -/
theorem fullyFaithfulOn_iff_of_iso {P : ObjectProperty C} {P' : ObjectProperty D} {F : C ⥤ D}
    {F' : P.FullSubcategory ⥤ P'.FullSubcategory} (e : F' ⋙ P'.ι ≅ P.ι ⋙ F)
    {Q : ObjectProperty C} {Q' : ObjectProperty D} [Q'.IsClosedUnderIsomorphisms]
    (hQ : Q ≤ P) :
    FullyFaithfulOn Q Q' F ↔
      FullyFaithfulOn (fun X : P.FullSubcategory => Q X.obj)
        (fun Y : P'.FullSubcategory => Q' Y.obj) F' := by
  rw [fullyFaithfulOn_iff, fullyFaithfulOn_iff]
  have hmap : ∀ {X Y : P.FullSubcategory} (g : X ⟶ Y),
      (F'.map g).hom = e.hom.app X ≫ F.map g.hom ≫ e.inv.app Y := fun {X Y} g => by
    have := e.hom.naturality g
    simp only [Functor.comp_map, ObjectProperty.ι_map] at this
    rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  refine and_congr ⟨fun h X hX => Q'.prop_of_iso (e.app X).symm (h X.obj hX),
    fun h X hX => Q'.prop_of_iso (e.app ⟨X, hQ X hX⟩) (h ⟨X, hQ X hX⟩ hX)⟩ ?_
  have key : ∀ (X Y : P.FullSubcategory), Function.Bijective (F'.map : (X ⟶ Y) → _) ↔
      Function.Bijective (F.map : (X.obj ⟶ Y.obj) → _) := fun X Y => by
    let a : (X ⟶ Y) ≃ (X.obj ⟶ Y.obj) :=
      ⟨fun g => g.hom, fun g => ObjectProperty.homMk g, fun _ => rfl, fun _ => rfl⟩
    let b : (F'.obj X ⟶ F'.obj Y) ≃ (F.obj X.obj ⟶ F.obj Y.obj) :=
      ⟨fun g => e.inv.app X ≫ g.hom ≫ e.hom.app Y,
        fun g => ObjectProperty.homMk (e.hom.app X ≫ g ≫ e.inv.app Y),
        fun g => by ext; simp, fun g => by simp⟩
    have hc : (F.map : (X.obj ⟶ Y.obj) → _) = b ∘ F'.map ∘ a.symm := by
      funext g
      simp [a, b, hmap]
    rw [hc, Function.Bijective.of_comp_iff' b.bijective, Function.Bijective.of_comp_iff _
      a.symm.bijective]
  exact ⟨fun h X Y hX hY => (key X Y).2 (h X.obj Y.obj hX hY),
    fun h X Y hX hY => (key ⟨X, hQ X hX⟩ ⟨Y, hQ Y hY⟩).1 (h _ _ hX hY)⟩

/-- **Restriction along full subcategories, equivalences**: as `fullyFaithfulOn_iff_of_iso`, with
`Q' ≤ P'`, for "an equivalence `Q → Q'`". -/
theorem isEquivalenceOn_iff_of_iso {P : ObjectProperty C} {P' : ObjectProperty D} {F : C ⥤ D}
    {F' : P.FullSubcategory ⥤ P'.FullSubcategory} (e : F' ⋙ P'.ι ≅ P.ι ⋙ F)
    {Q : ObjectProperty C} {Q' : ObjectProperty D} [Q'.IsClosedUnderIsomorphisms]
    (hQ : Q ≤ P) (hQ' : Q' ≤ P') :
    IsEquivalenceOn Q Q' F ↔
      IsEquivalenceOn (fun X : P.FullSubcategory => Q X.obj)
        (fun Y : P'.FullSubcategory => Q' Y.obj) F' := by
  rw [isEquivalenceOn_iff, isEquivalenceOn_iff, fullyFaithfulOn_iff_of_iso e hQ]
  refine and_congr Iff.rfl ⟨fun h Y hY => ?_, fun h Y hY => ?_⟩
  · obtain ⟨X, hX, ⟨i⟩⟩ := h Y.obj hY
    exact ⟨⟨X, hQ X hX⟩, hX, ⟨P'.isoMk (i ≪≫ (e.app ⟨X, hQ X hX⟩).symm)⟩⟩
  · obtain ⟨X, hX, ⟨i⟩⟩ := h ⟨Y, hQ' Y hY⟩ hY
    exact ⟨X.obj, hX, ⟨P'.ι.mapIso i ≪≫ e.app X⟩⟩

end Restriction

/-! ### Detecting isomorphisms on compact objects -/

section Criterion

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [Pretriangulated C] in
/-- A compact generator detects zero through the compact objects: an object receiving only zero
morphisms from compact objects is zero. -/
theorem isZero_of_forall_compact {G : C} (hGc : SumUniverse.IsCompactAb.{w} G)
    (hG : IsPaperGenerator G) {Y : C}
    (hY : ∀ A : C, SumUniverse.IsCompactAb.{w} A → ∀ a : A ⟶ Y, a = 0) : IsZero Y :=
  hG fun n g => hY _ (sumUniverse_isCompactAb_shift hGc n) g

/-- **A morphism is invertible if it induces bijections on morphisms out of a class detecting
zero** (Stacks 09SJ): for `P` stable under the shift such that an object receiving only zero
morphisms from objects of `P` is zero, a morphism `f` such that postcomposition with `f` is
bijective on morphisms out of every object of `P` is an isomorphism.  This is the criterion of
AxiomMath's `IsWeakTriangulatedGenerator.isIso_of_bijective_comp_shiftClosure` (outside the
`Spaces` closure); the proof is the one of the tree's
`ObjectProperty.isIso_of_localizingGenerator_postcomp_bijective`. -/
theorem isIso_of_bijective_postcomp_of_detects (P : ObjectProperty C) [P.IsStableUnderShift ℤ]
    (hP : ∀ Y : C, (∀ A : C, P A → ∀ a : A ⟶ Y, a = 0) → IsZero Y) {X Y : C} (f : X ⟶ Y)
    (hf : ∀ A : C, P A → Function.Bijective (fun a : A ⟶ X => a ≫ f)) : IsIso f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).1
  refine hP _ fun A hA a => ?_
  have hf₁ := ObjectProperty.bijective_postcomp_shift (P := P) f hf A hA (1 : ℤ)
  have ha : a ≫ h = 0 := by
    apply hf₁.1
    have hz : h ≫ f⟦1⟧' = 0 := comp_distTriang_mor_zero₃₁ (Triangle.mk f g h) hT
    dsimp
    rw [Category.assoc, hz, comp_zero, zero_comp]
  obtain ⟨b, rfl⟩ := Triangle.coyoneda_exact₃ _ hT a ha
  obtain ⟨c, rfl⟩ := (hf A hA).2 b
  have hz : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ (Triangle.mk f g h) hT
  change (c ≫ f) ≫ g = 0
  rw [Category.assoc, hz, comp_zero]

/-- **A morphism is invertible if it induces bijections on morphisms out of compact objects**,
in a pretriangulated category with a compact generator: `isIso_of_bijective_postcomp_of_detects`
for the compact objects (`isZero_of_forall_compact`). -/
theorem isIso_of_bijective_postcomp {G : C} (hGc : SumUniverse.IsCompactAb.{w} G)
    (hG : IsPaperGenerator G) {X Y : C} (f : X ⟶ Y)
    (hf : ∀ A : C, SumUniverse.IsCompactAb.{w} A →
      Function.Bijective (fun a : A ⟶ X => a ≫ f)) : IsIso f :=
  isIso_of_bijective_postcomp_of_detects (sumCompactObjects.{w} C)
    (fun _ hY => isZero_of_forall_compact hGc hG hY) f hf

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The paper's generation by `G`, in the form of the hypothesis of AxiomMath's dévissage. -/
theorem rightOrthogonal_isZero_of_isPaperGenerator {G : C} (hG : IsPaperGenerator G) (Y : C)
    (hY : ((ObjectProperty.ofObj fun _ : PUnit.{w + 1} => G).shiftClosure ℤ).rightOrthogonal Y) :
    IsZero Y := by
  have heq : ObjectProperty.ofObj (fun _ : PUnit.{w + 1} => G) = ObjectProperty.singleton G := by
    ext K
    simp [ObjectProperty.ofObj_iff]
  rw [heq] at hY
  exact (Stacks.isWeakTriangulatedGenerator_singleton_iff G).2 hG Y hY

end Criterion

/-! ### The unit and the counit -/

section Adjunction

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R) [F.CommShift ℤ] [F.IsTriangulated]

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.CommShift ℤ] [F.IsTriangulated] in
include adj in
/-- If `F` restricts to a fully faithful functor on compact objects (`Type w`-indexed sums), the
unit of `F ⊣ R` is invertible at every compact object: for compact `A`, postcomposition with
`η_P` on `Hom(A, P)` is `F` on morphisms followed by the adjunction. -/
theorem isIso_unit_app_of_fullyFaithfulOn {G : C} (hGc : SumUniverse.IsCompactAb.{w} G)
    (hG : IsPaperGenerator G)
    (hF : FullyFaithfulOn (sumCompactObjects.{w} C) (sumCompactObjects.{w} D) F) {P : C}
    (hP : SumUniverse.IsCompactAb.{w} P) : IsIso (adj.unit.app P) := by
  refine isIso_of_bijective_postcomp hGc hG (adj.unit.app P : P ⟶ R.obj (F.obj P))
    fun A hA => ?_
  have key : (fun a : A ⟶ P => a ≫ (adj.unit.app P : P ⟶ R.obj (F.obj P))) =
      adj.homEquiv A (F.obj P) ∘ F.map := by
    funext a
    simp [Adjunction.homEquiv_unit]
  exact (congrArg Function.Bijective key).mpr
    ((adj.homEquiv A (F.obj P)).bijective.comp (FullyFaithfulOn.map_bijective hF hA hP))

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.IsTriangulated] in
/-- The unit is invertible at every shift of an object at which it is invertible (it commutes
with the shift, `Adjunction.commShift_of_leftAdjoint`). -/
theorem isIso_unit_app_shift {X : C} (hX : IsIso (adj.unit.app X)) (n : ℤ) :
    IsIso (adj.unit.app (X⟦n⟧)) := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  rw [NatTrans.app_shift adj.unit n X]
  infer_instance

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.IsTriangulated] in
/-- The counit is invertible at every shift of an object at which it is invertible. -/
theorem isIso_counit_app_shift {Y : D} (hY : IsIso (adj.counit.app Y)) (n : ℤ) :
    IsIso (adj.counit.app (Y⟦n⟧)) := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  rw [NatTrans.app_shift adj.counit n Y]
  infer_instance

/-- **The unit is tested on a compact generator** (GL26, proof of Lemma 10.9, last claim): if
`R` preserves `Type w`-indexed coproducts and the unit is invertible at a compact generator `G`,
it is invertible (AxiomMath's dévissage, Stacks 09SN). -/
theorem isIso_unit_of_generator [LocallySmall.{w} C] [HasCoproducts.{w} C]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R] {G : C}
    (hGc : SumUniverse.IsCompactAb.{w} G) (hG : IsPaperGenerator G)
    (hη : IsIso (adj.unit.app G)) : IsIso adj.unit := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : R.IsTriangulated := adj.isTriangulated_rightAdjoint
  have : PreservesColimitsOfSize.{w, w} F := adj.leftAdjoint_preservesColimits
  have : ∀ X, IsIso (adj.unit.app X) := fun X =>
    StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
      adj.unit (fun _ : PUnit.{w + 1} => G)
      (fun _ => (Stacks.isCompactObject_iff_sumUniverse_isCompactAb G).2 hGc)
      (rightOrthogonal_isZero_of_isPaperGenerator hG) (fun _ n => isIso_unit_app_shift adj hη n) X
  exact NatIso.isIso_of_isIso_app _

/-- **The counit is tested on a compact generator**: if `R` preserves `Type w`-indexed coproducts
and the counit is invertible at a compact generator `G` of `D`, it is invertible. -/
theorem isIso_counit_of_generator [LocallySmall.{w} D] [HasCoproducts.{w} D]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R] {G : D}
    (hGc : SumUniverse.IsCompactAb.{w} G) (hG : IsPaperGenerator G)
    (hε : IsIso (adj.counit.app G)) : IsIso adj.counit := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : R.IsTriangulated := adj.isTriangulated_rightAdjoint
  have : PreservesColimitsOfSize.{w, w} F := adj.leftAdjoint_preservesColimits
  have : ∀ X, IsIso (adj.counit.app X) := fun X =>
    StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
      adj.counit (fun _ : PUnit.{w + 1} => G)
      (fun _ => (Stacks.isCompactObject_iff_sumUniverse_isCompactAb G).2 hGc)
      (rightOrthogonal_isZero_of_isPaperGenerator hG)
      (fun _ n => isIso_counit_app_shift adj hε n) X
  exact NatIso.isIso_of_isIso_app _

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.CommShift ℤ] [F.IsTriangulated] in
include adj in
/-- If `F` preserves compact objects and `C` has a compact generator, `R` preserves
`Type w`-indexed coproducts (Neeman 1996, Theorem 5.1,
`Adjunction.preservesColimitsOfShape_iff`). -/
theorem preservesCoproducts_of_compact [HasCoproducts.{w} C] [HasCoproducts.{w} D] {G : C}
    (hGc : SumUniverse.IsCompactAb.{w} G) (hG : IsPaperGenerator G)
    (hFc : ∀ A : C, SumUniverse.IsCompactAb.{w} A → SumUniverse.IsCompactAb.{w} (F.obj A))
    (J : Type w) : PreservesColimitsOfShape (Discrete J) R :=
  (RelativeFM.Adjunction.preservesColimitsOfShape_iff.{w} adj
    fun _ hY => isZero_of_forall_compact hGc hG hY).2 hFc J

/-! ### Lemma 10.9, categorical form -/

variable [LocallySmall.{w} C] [HasCoproducts.{w} C] [LocallySmall.{w} D] [HasCoproducts.{w} D]

omit [LocallySmall.{w} D] in
/-- **GL26 Lemma 10.9** (`lem:equivalences_induced`), **fully faithful case, categorical form**.
Let `F ⊣ R` be an adjunction of pretriangulated categories with `F` triangulated and preserving
compact objects, `C` with a compact generator `G₁`.  Let `Q ⊇ (compacts)` in `C`, `Q'` in `D` with
`F(Q) ⊆ Q'` (in the application `Q = D^b_coh`, `Q' = D^b_coh`).  The following are equivalent:
1. `F` is fully faithful;
2. `F` restricts to a fully faithful functor `Q → Q'`;
3. `F` restricts to a fully faithful functor on compact objects;
4. the unit of `F ⊣ R` is invertible at `G₁`. -/
theorem fullyFaithful_tfae
    (hFc : ∀ A : C, SumUniverse.IsCompactAb.{w} A → SumUniverse.IsCompactAb.{w} (F.obj A))
    (Q : ObjectProperty C) (Q' : ObjectProperty D) (hQ : sumCompactObjects.{w} C ≤ Q)
    (hFQ : ∀ A, Q A → Q' (F.obj A)) {G₁ : C} (hG₁c : SumUniverse.IsCompactAb.{w} G₁)
    (hG₁ : IsPaperGenerator G₁) :
    List.TFAE [F.Full ∧ F.Faithful, FullyFaithfulOn Q Q' F,
      FullyFaithfulOn (sumCompactObjects.{w} C) (sumCompactObjects.{w} D) F,
      IsIso (adj.unit.app G₁)] := by
  tfae_have 1 → 2 := fun ⟨_, _⟩ => fullyFaithfulOn_of_full_faithful hFQ
  tfae_have 2 → 3 := fun h => FullyFaithfulOn.mono h hQ hFc
  tfae_have 3 → 4 := fun h => isIso_unit_app_of_fullyFaithfulOn adj hG₁c hG₁ h hG₁c
  tfae_have 4 → 1 := fun h => by
    have := preservesCoproducts_of_compact adj hG₁c hG₁ hFc
    have := isIso_unit_of_generator adj hG₁c hG₁ h
    exact ⟨(adj.fullyFaithfulLOfIsIsoUnit).full, (adj.fullyFaithfulLOfIsIsoUnit).faithful⟩
  tfae_finish

omit [LocallySmall.{w} D] in
include adj in
/-- If `F` induces an equivalence `Q → Q'` with `Q`, `Q'` containing the compact objects, the
unit is invertible at a compact generator `G₁` of `C` and the counit at every object of `Q'`. -/
theorem isIso_unit_counit_of_isEquivalenceOn
    (hFc : ∀ A : C, SumUniverse.IsCompactAb.{w} A → SumUniverse.IsCompactAb.{w} (F.obj A))
    {Q : ObjectProperty C} {Q' : ObjectProperty D} (hQ : sumCompactObjects.{w} C ≤ Q)
    (hF : IsEquivalenceOn Q Q' F) {G₁ : C} (hG₁c : SumUniverse.IsCompactAb.{w} G₁)
    (hG₁ : IsPaperGenerator G₁) :
    IsIso adj.unit ∧ ∀ Y, Q' Y → IsIso (adj.counit.app Y) := by
  have hff := (fullyFaithful_tfae adj hFc Q Q' hQ (IsEquivalenceOn.fullyFaithfulOn hF).choose hG₁c
    hG₁).out 2 4
  have hη : IsIso (adj.unit.app G₁) := hff.1 (IsEquivalenceOn.fullyFaithfulOn hF)
  have := preservesCoproducts_of_compact adj hG₁c hG₁ hFc
  have hu := isIso_unit_of_generator adj hG₁c hG₁ hη
  refine ⟨hu, fun Y hY => ?_⟩
  have := adj.fullyFaithfulLOfIsIsoUnit.full
  have := adj.fullyFaithfulLOfIsIsoUnit.faithful
  obtain ⟨X, -, ⟨e⟩⟩ := IsEquivalenceOn.exists_iso hF hY
  exact adj.isIso_counit_app_of_iso e

/-- **GL26 Lemma 10.9** (`lem:equivalences_induced`), **equivalence case, categorical form**.
Let `F ⊣ R` be an adjunction of pretriangulated categories with `F` triangulated and preserving
compact objects, `C` and `D` with compact generators `G₁`, `G₂`.  Let `Q ⊇ (compacts)` in `C` and
`Q' ⊇ (compacts)` in `D` with `F(Q) ⊆ Q'` and `R(Q') ⊆ Q` (in the application `Q = Q' = D^b_coh`,
`R(D^b_coh) ⊆ D^b_coh` being Corollary 9.4).  The following are equivalent:
1. `F` is an equivalence;
2. `F` restricts to an equivalence `Q → Q'`;
3. `F` restricts to an equivalence of the compact objects;
4. the unit is invertible at `G₁` and the counit at `G₂`. -/
theorem isEquivalence_tfae
    (hFc : ∀ A : C, SumUniverse.IsCompactAb.{w} A → SumUniverse.IsCompactAb.{w} (F.obj A))
    (Q : ObjectProperty C) (Q' : ObjectProperty D) (hQ : sumCompactObjects.{w} C ≤ Q)
    (hQ' : sumCompactObjects.{w} D ≤ Q') (hFQ : ∀ A, Q A → Q' (F.obj A))
    (hRQ : ∀ B, Q' B → Q (R.obj B)) {G₁ : C} (hG₁c : SumUniverse.IsCompactAb.{w} G₁)
    (hG₁ : IsPaperGenerator G₁) {G₂ : D} (hG₂c : SumUniverse.IsCompactAb.{w} G₂)
    (hG₂ : IsPaperGenerator G₂) :
    List.TFAE [F.IsEquivalence, IsEquivalenceOn Q Q' F,
      IsEquivalenceOn (sumCompactObjects.{w} C) (sumCompactObjects.{w} D) F,
      IsIso (adj.unit.app G₁) ∧ IsIso (adj.counit.app G₂)] := by
  tfae_have 1 → 2 := fun _ => isEquivalenceOn_of_fullyFaithfulOn
    (fullyFaithfulOn_of_full_faithful hFQ) fun Y hY =>
      ⟨R.obj Y, hRQ Y hY, ⟨(asIso (adj.counit.app Y)).symm⟩⟩
  tfae_have 1 → 3 := fun _ => by
    have : F.Additive := RelativeFM.Adjunction.left_adjoint_additive_of_pretriangulated adj
    refine isEquivalenceOn_of_fullyFaithfulOn (fullyFaithfulOn_of_full_faithful hFc)
      fun Y hY => ⟨R.obj Y, ?_, ⟨(asIso (adj.counit.app Y)).symm⟩⟩
    have : (adj.toEquivalence).functor.Additive := ‹F.Additive›
    exact (SumUniverse.isCompactAb_functor_obj_iff adj.toEquivalence (R.obj Y)).1
      (SumUniverse.isCompactAb_of_iso (asIso (adj.counit.app Y)).symm hY)
  tfae_have 2 → 4 := fun h => by
    obtain ⟨hu, hc⟩ := isIso_unit_counit_of_isEquivalenceOn adj hFc hQ h hG₁c hG₁
    exact ⟨inferInstance, hc G₂ (hQ' _ hG₂c)⟩
  tfae_have 3 → 4 := fun h => by
    obtain ⟨hu, hc⟩ := isIso_unit_counit_of_isEquivalenceOn adj hFc le_rfl h hG₁c hG₁
    exact ⟨inferInstance, hc G₂ hG₂c⟩
  tfae_have 4 → 1 := fun ⟨hη, hε⟩ => by
    have := preservesCoproducts_of_compact adj hG₁c hG₁ hFc
    have := isIso_unit_of_generator adj hG₁c hG₁ hη
    have := isIso_counit_of_generator adj hG₂c hG₂ hε
    exact adj.toEquivalence.isEquivalence_functor
  tfae_finish

include adj in
/-- **Lemma 10.9, (2) ⇒ (1) for equivalences, without `R(Q') ⊆ Q`**: if `F` preserves compact
objects and induces an equivalence `Q → Q'` with `Q`, `Q'` containing the compact objects, then
`F` is an equivalence (the implications (2) ⇒ (4) ⇒ (1) of `isEquivalence_tfae`, which do not
use `R(Q') ⊆ Q`). -/
theorem isEquivalence_of_isEquivalenceOn
    (hFc : ∀ A : C, SumUniverse.IsCompactAb.{w} A → SumUniverse.IsCompactAb.{w} (F.obj A))
    {Q : ObjectProperty C} {Q' : ObjectProperty D} (hQ : sumCompactObjects.{w} C ≤ Q)
    (hQ' : sumCompactObjects.{w} D ≤ Q') (hF : IsEquivalenceOn Q Q' F) {G₁ : C}
    (hG₁c : SumUniverse.IsCompactAb.{w} G₁) (hG₁ : IsPaperGenerator G₁) {G₂ : D}
    (hG₂c : SumUniverse.IsCompactAb.{w} G₂) (hG₂ : IsPaperGenerator G₂) : F.IsEquivalence := by
  obtain ⟨hu, hc⟩ := isIso_unit_counit_of_isEquivalenceOn adj hFc hQ hF hG₁c hG₁
  have := preservesCoproducts_of_compact adj hG₁c hG₁ hFc
  have := isIso_counit_of_generator adj hG₂c hG₂ (hc G₂ (hQ' _ hG₂c))
  exact adj.toEquivalence.isEquivalence_functor

end Adjunction

end RelativeFM.Spaces.DescentAscent
