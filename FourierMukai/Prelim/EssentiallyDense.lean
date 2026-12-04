/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.Thickness

/-!
# Lemma 2.3(3): essentially dense functors detect isomorphisms

This file formalizes Lemma 2.3(3) of

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.

GL26 calls a triangulated functor `L : C ⥤ D` *essentially dense* (§2.1, `main.tex` l. 577)
when for every object `Y` of `D` there is an object `X` of `C` with `Y ∈ ⟨L(X)⟩₁`, where
`⟨S⟩₁ = add(S)` is the closure of `S` under shifts, finite coproducts and direct summands.  In
Mathlib `⟨S⟩₁` is stage `0` of the triangulated envelope, `S.triangEnvelopeIter 0`; the notion is
`IsEssentiallyDense`.  Lemma 2.3(3) is proved as in GL26, as an immediate application of
Lemma 2.3(2): the iso-locus of `η` is a thick triangulated subcategory, so it contains `⟨L(X)⟩₁`
as soon as it contains `L(X)`.

For `C` with binary biproducts (e.g. triangulated) the notion is equivalent to
`EssentiallyDense₀ L`, "every object lies in `⟨L(C)⟩₁`"
(`isEssentiallyDense_iff_essentiallyDense₀`), since `L(X₁)`, `L(X₂)` are retracts of
`L(X₁ ⊞ X₂)`.  The lemma is also proved under `EssentiallyDense₀ L` and under the weaker
condition "some finite stage `n` of the envelope of `L(C)` is everything" (`EssentiallyDense`,
`isIso_app_of_precomp_triangEnvelopeIter`); these are variants.

## Main definitions

* `RelativeFM.IsEssentiallyDense`: GL26's essentially dense functors.
* `RelativeFM.EssentiallyDense`, `RelativeFM.EssentiallyDense₀`: the conditions
  `⟨L(C)⟩₂ = D`, `⟨L(C)⟩₁ = D` on the essential image.

## Main results

* `RelativeFM.Trinatural.isIso_iff_of_precomp_isEssentiallyDense`: **Lemma 2.3(3)** as printed.
* `RelativeFM.isEssentiallyDense_iff_essentiallyDense₀`: the two forms of essential density
  agree when `C` has binary biproducts.
* `RelativeFM.Trinatural.isIso_iff_of_precomp_essentiallyDense₀`,
  `RelativeFM.Trinatural.isIso_app_of_precomp_triangEnvelopeIter`: variants.
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory Limits Pretriangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
  [Preadditive D] [Preadditive E]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor E n).Additive]
  [Pretriangulated D] [Pretriangulated E]

section Closure

variable {D' : Type*} [Category D']

/-- The closure under retracts of a property closed under binary products is closed under
binary products. -/
theorem retractClosure_isClosedUnderBinaryProducts [HasBinaryProducts D']
    (Q : ObjectProperty D') [Q.IsClosedUnderBinaryProducts] :
    Q.retractClosure.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have e : X ≅ p.diag.obj ⟨.left⟩ ⨯ p.diag.obj ⟨.right⟩ :=
      IsLimit.conePointUniqueUpToIso
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit) (limit.isLimit _)
    obtain ⟨Z₁, h₁, ⟨r₁⟩⟩ := p.prop_diag_obj ⟨.left⟩
    obtain ⟨Z₂, h₂, ⟨r₂⟩⟩ := p.prop_diag_obj ⟨.right⟩
    exact Q.retractClosure.prop_of_iso e.symm
      ⟨Z₁ ⨯ Z₂, Q.prop_prod _ _ h₁ h₂,
        ⟨{ i := prod.map r₁.i r₂.i
           r := prod.map r₁.r r₂.r
           retract := by simp }⟩⟩

end Closure

/-- Stage `1` of the triangulated envelope of the essential image of `L` is all of the target
(`⟨L(C)⟩₂ = D`): a condition weaker than GL26's essential density (`IsEssentiallyDense`), under
which Lemma 2.3(3) also holds. -/
def EssentiallyDense (L : C ⥤ D) : Prop :=
  L.essImage.triangEnvelopeIter 1 = ⊤

/-- Every object of the target lies in `⟨L(C)⟩₁`: it is a retract of a finite product of shifts
of objects in the essential image of `L` (stage `0` of Mathlib's envelope filtration).  For `C`
with binary biproducts this is GL26's essential density
(`isEssentiallyDense_iff_essentiallyDense₀`). -/
def EssentiallyDense₀ (L : C ⥤ D) : Prop :=
  L.essImage.triangEnvelopeIter 0 = ⊤

/-- `⟨P⟩₁` (`P.triangEnvelopeIter 0`) is closed under binary products. -/
instance triangEnvelopeIter_zero_isClosedUnderBinaryProducts (P : ObjectProperty D) :
    (P.triangEnvelopeIter 0).IsClosedUnderBinaryProducts := by
  rw [ObjectProperty.triangEnvelopeIter_zero]
  exact retractClosure_isClosedUnderBinaryProducts _

/-- If `Y ∈ ⟨P⟩₁` then `⟨Y⟩₁ ⊆ ⟨P⟩₁`. -/
theorem singleton_triangEnvelopeIter_zero_le {P : ObjectProperty D} {Y : D}
    (hY : P.triangEnvelopeIter 0 Y) :
    (ObjectProperty.singleton Y).triangEnvelopeIter 0 ≤ P.triangEnvelopeIter 0 := by
  conv_lhs => rw [ObjectProperty.triangEnvelopeIter_zero]
  rw [ObjectProperty.retractClosure_le_iff]
  refine ObjectProperty.limitsClosure_le ?_
  rw [ObjectProperty.shiftClosure_le_iff, ObjectProperty.singleton_le_iff]
  exact hY

/-- **Essentially dense functors** (GL26 §2.1, `main.tex` l. 577): `L : C ⥤ D` is
essentially dense if for every object `Y` of `D` there is an object `X` of `C` with
`Y ∈ ⟨L(X)⟩₁`, where `⟨S⟩₁ = add(S)` (GL26 §2.1) is the closure of `S` under shifts, finite
coproducts and direct summands, Mathlib's
`(ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0`. -/
def IsEssentiallyDense (L : C ⥤ D) : Prop :=
  ∀ Y : D, ∃ X : C, (ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0 Y

/-- An essentially dense functor (GL26's per-object notion) satisfies `EssentiallyDense₀`: every
object lies in `⟨L(C)⟩₁`. -/
theorem IsEssentiallyDense.essentiallyDense₀ {L : C ⥤ D} (hL : IsEssentiallyDense L) :
    EssentiallyDense₀ L := by
  refine le_antisymm le_top fun Y _ => ?_
  obtain ⟨X, hX⟩ := hL Y
  exact ObjectProperty.monotone_triangEnvelopeIter
    ((ObjectProperty.singleton_le_iff).2 (L.obj_mem_essImage X)) 0 Y hX

/-- For `C` with binary biproducts, `EssentiallyDense₀ L` (every object lies in `⟨L(C)⟩₁`)
implies GL26's per-object essential density: `⟨L(X₁), L(X₂)⟩₁ ⊆ ⟨L(X₁ ⊞ X₂)⟩₁`, since each
`L(Xᵢ)` is a retract of `L(X₁ ⊞ X₂)`. -/
theorem EssentiallyDense₀.isEssentiallyDense [Preadditive C] [HasBinaryBiproducts C]
    {L : C ⥤ D} (hL : EssentiallyDense₀ L) : IsEssentiallyDense L := by
  let Q : ObjectProperty D := fun Y =>
    ∃ X : C, (ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0 Y
  have hQr : Q.IsStableUnderRetracts :=
    ⟨fun r ⟨X, hX⟩ => ⟨X, ObjectProperty.IsStableUnderRetracts.of_retract r hX⟩⟩
  have hQp : Q.IsClosedUnderBinaryProducts := ⟨by
    rintro Y ⟨p⟩
    obtain ⟨X₁, h₁⟩ := p.prop_diag_obj ⟨.left⟩
    obtain ⟨X₂, h₂⟩ := p.prop_diag_obj ⟨.right⟩
    have hle : ∀ (X : C) (r : Retract X (X₁ ⊞ X₂)),
        (ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0 ≤
          (ObjectProperty.singleton (L.obj (X₁ ⊞ X₂))).triangEnvelopeIter 0 := fun X r =>
      singleton_triangEnvelopeIter_zero_le
        (ObjectProperty.IsStableUnderRetracts.of_retract (r.map L)
          (ObjectProperty.le_triangEnvelopeIter _ 0 _ ((ObjectProperty.singleton_iff _ _).2 rfl)))
    refine ⟨X₁ ⊞ X₂, ObjectProperty.prop_of_isLimit _ p.isLimit ?_⟩
    rintro ⟨_ | _⟩
    · exact hle X₁ (BinaryBiproduct.bicone X₁ X₂).retract_left _ h₁
    · exact hle X₂ (BinaryBiproduct.bicone X₁ X₂).retract_right _ h₂⟩
  intro Y
  have hY : L.essImage.triangEnvelopeIter 0 Y := by rw [hL]; trivial
  rw [ObjectProperty.triangEnvelopeIter_zero] at hY
  refine (ObjectProperty.retractClosure_le_iff _ Q).2
    (ObjectProperty.limitsClosure_le ?_) Y hY
  rintro Z ⟨W, n, e, ⟨X, ⟨e'⟩⟩⟩
  refine ⟨X, ?_⟩
  rw [ObjectProperty.triangEnvelopeIter_zero]
  exact ObjectProperty.le_retractClosure _ _ (ObjectProperty.le_limitsClosure _ _ _
    ⟨L.obj X, n, e ≪≫ (shiftFunctor D n).mapIso e'.symm,
      (ObjectProperty.singleton_iff _ _).2 rfl⟩)

/-- For `C` with binary biproducts, GL26's per-object essential density (`IsEssentiallyDense`) is
equivalent to `EssentiallyDense₀` (every object lies in `⟨L(C)⟩₁`). -/
theorem isEssentiallyDense_iff_essentiallyDense₀ [Preadditive C] [HasBinaryBiproducts C]
    (L : C ⥤ D) : IsEssentiallyDense L ↔ EssentiallyDense₀ L :=
  ⟨IsEssentiallyDense.essentiallyDense₀, EssentiallyDense₀.isEssentiallyDense⟩

/-- Non-vacuity: the identity functor is essentially dense. -/
theorem isEssentiallyDense_id : IsEssentiallyDense (𝟭 D) := fun Y =>
  ⟨Y, ObjectProperty.le_triangEnvelopeIter _ 0 _ ((ObjectProperty.singleton_iff _ _).2 rfl)⟩

namespace Trinatural

variable {F G : D ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

/-- If one finite stage of the triangulated envelope of the essential image of
`L` is all of `D`, and every component of `η` on the image of `L` is an
isomorphism, then every component of `η` is an isomorphism. -/
theorem isIso_app_of_precomp_triangEnvelopeIter (η : Trinatural F G) (L : C ⥤ D)
    (n : ℕ) (hL : L.essImage.triangEnvelopeIter n = ⊤)
    (hη : ∀ X : C, IsIso (η.toNatTrans.app (L.obj X)))
    (Y : D) : IsIso (η.toNatTrans.app Y) := by
  have himage : L.essImage ≤ η.isoLocus := by
    rintro Z ⟨X, ⟨e⟩⟩
    exact η.isoLocus.prop_of_iso e (hη X)
  have henv : L.essImage.triangEnvelope ≤ η.isoLocus :=
    (ObjectProperty.triangEnvelope_le_iff
      (P := L.essImage) (Q := η.isoLocus)).mpr himage
  have htop : (⊤ : ObjectProperty D) ≤ η.isoLocus := by
    rw [← hL]
    exact (L.essImage.triangEnvelopeIter_le_triangEnvelope n).trans henv
  exact htop Y trivial

/-- **Lemma 2.3(3), component form.** -/
theorem isIso_app_of_precomp_essentiallyDense (η : Trinatural F G) (L : C ⥤ D)
    (hL : EssentiallyDense L) (hη : ∀ X : C, IsIso (η.toNatTrans.app (L.obj X)))
    (Y : D) : IsIso (η.toNatTrans.app Y) :=
  η.isIso_app_of_precomp_triangEnvelopeIter L 1 hL hη Y

/-- **Lemma 2.3(3)**, reflection direction: a trinatural transformation which
becomes an isomorphism after precomposition with an essentially dense functor is
itself an isomorphism. -/
theorem isIso_of_precomp_essentiallyDense (η : Trinatural F G) (L : C ⥤ D)
    (hL : EssentiallyDense L) (hη : ∀ X : C, IsIso (η.toNatTrans.app (L.obj X))) :
    IsIso (show F ⟶ G from η.toNatTrans) := by
  have : ∀ Y : D, IsIso (η.toNatTrans.app Y) :=
    η.isIso_app_of_precomp_essentiallyDense L hL hη
  exact NatIso.isIso_of_isIso_app η.toNatTrans

/-- **Lemma 2.3(3)**, reflection direction, under `EssentiallyDense₀ L` (every object lies in
`⟨L(C)⟩₁`). -/
theorem isIso_of_precomp_essentiallyDense₀ (η : Trinatural F G) (L : C ⥤ D)
    (hL : EssentiallyDense₀ L) (hη : ∀ X : C, IsIso (η.toNatTrans.app (L.obj X))) :
    IsIso (show F ⟶ G from η.toNatTrans) := by
  have : ∀ Y : D, IsIso (η.toNatTrans.app Y) :=
    η.isIso_app_of_precomp_triangEnvelopeIter L 0 hL hη
  exact NatIso.isIso_of_isIso_app η.toNatTrans

/-- **Lemma 2.3(3)** (`lem:prewhiskering_by_ess_dense_reflects_isos`), variant with the
hypothesis `EssentiallyDense₀ L` (every object lies in `⟨L(C)⟩₁`), for any functor `L`; for `C`
with binary biproducts it is GL26's hypothesis (`isEssentiallyDense_iff_essentiallyDense₀`). -/
@[paper GL26 "lem:prewhiskering_by_ess_dense_reflects_isos" "EssentiallyDense₀ form"]
theorem isIso_iff_of_precomp_essentiallyDense₀ (η : Trinatural F G) (L : C ⥤ D)
    (hL : EssentiallyDense₀ L) :
    IsIso (show F ⟶ G from η.toNatTrans) ↔
      ∀ X : C, IsIso (η.toNatTrans.app (L.obj X)) := by
  refine ⟨fun h X => ?_, η.isIso_of_precomp_essentiallyDense₀ L hL⟩
  have := h
  infer_instance

/-- **Lemma 2.3(3)** (`lem:prewhiskering_by_ess_dense_reflects_isos`).  Let `L : C ⥤ D` be an
essentially dense triangulated functor (`IsEssentiallyDense`) and `η : F ⟶ G` a trinatural
transformation of triangulated functors `D ⥤ E`.  Then `η` is an isomorphism if and only if
`ηL` is, i.e. every component `η_{L(X)}` is an isomorphism.

As in GL26, this is an application of Lemma 2.3(2): the iso-locus of `η` is a thick
triangulated subcategory (`isoLocus_isTriangulated`, `isoLocus_isStableUnderRetracts`), so if
it contains `L(X)` it contains `⟨L(X)⟩₁`, and every object lies in some `⟨L(X)⟩₁`. -/
@[paper GL26 "lem:prewhiskering_by_ess_dense_reflects_isos"]
theorem isIso_iff_of_precomp_isEssentiallyDense [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated] (hL : IsEssentiallyDense L)
    (η : Trinatural F G) :
    IsIso (show F ⟶ G from η.toNatTrans) ↔ ∀ X : C, IsIso (η.toNatTrans.app (L.obj X)) := by
  refine ⟨fun h X => inferInstance, fun hη => ?_⟩
  have h : ∀ Y : D, IsIso (η.toNatTrans.app Y) := fun Y => by
    obtain ⟨X, hX⟩ := hL Y
    have hle : (ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0 ≤ η.isoLocus :=
      ((ObjectProperty.singleton (L.obj X)).triangEnvelopeIter_le_triangEnvelope 0).trans
        ((ObjectProperty.triangEnvelope_le_iff _).2 (ObjectProperty.singleton_le_iff.2 (hη X)))
    exact hle Y hX
  exact NatIso.isIso_of_isIso_app η.toNatTrans

end Trinatural

end RelativeFM
