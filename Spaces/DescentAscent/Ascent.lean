/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Generation

/-!
# Base change of full faithfulness along adjoint squares (GL26 §10, categorical part)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.
Consider a square of categories

```
A  --Φ-->  B
t₁|        |t₂
A' --Φ'--> B'
```

with adjunctions `t₁ ⊣ u₁`, `t₂ ⊣ u₂` and a 2-cell `α : t₂ ∘ Φ ⟶ Φ' ∘ t₁` whose mate is
`β : Φ ∘ u₁ ⟶ u₂ ∘ Φ'` (GL26: `α^K` of Lemma 6.11 and `β^K` of Lemma 10.1, mates by Lemma 10.2).

## What is proved

* `app_comp_map_eq`: the Hom-set form of the mate relation (Lemma 7.4, `lem:morph_adj`): for
  `g : t₁ B₀ ⟶ X`, `α_{B₀} ≫ Φ'(g)` is the adjunct of `Φ(g^♭) ≫ β_X`.
* `bijective_map_of_mates`: if `α_{B₀}` and `β_X` are invertible and `Φ` is bijective on
  `Hom(B₀, u₁ X)`, then `Φ'` is bijective on `Hom(t₁ B₀, X)`.
* `isIso_mateEquiv_symm_of_isIso`: **the categorical content of Proposition 10.5**
  (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`): for adjunctions `Φ ⊣ R`,
  `Φ' ⊣ R'` and a 2-cell `α : t₁ ∘ R ⟶ R' ∘ t₂` whose mate `β` under `t_i ⊣ u_i` is invertible,
  the left mate `λ` of `α` under `Φ ⊣ R`, `Φ' ⊣ R'` is invertible: `λ` is the conjugate of `β`
  under the composite adjunctions (Mathlib's `iterated_mateEquiv_conjugateEquiv_symm`).  GL26
  proves this by the same Hom-set computation.
* `fullyFaithful_of_mates`, `isEquivalence_of_mates`: **the ascent step of Proposition 10.12**
  (`prop:ascending`): in pretriangulated categories, with `u₁` (resp. `u₁` and `u₂`) reflecting
  zero objects and `t_i` commuting with the shift, if `α` and `β` are invertible and `Φ` is fully
  faithful (resp. an equivalence), then so is `Φ'`.

## Proof of the ascent

GL26's proof of Proposition 10.12.  The unit `η'` of any right adjoint `R'` of `Φ'` is tested on
the essential image of `t₁`, which detects zero because `u₁` reflects zero objects (the "first
fact"; GL26 Lemma 3.2 for `t₁` quasi-affine): for `A = t₁ B₀`, postcomposition with `η'_X` on
`Hom(A, X)` is `Φ'` on `Hom(t₁ B₀, X)` followed by the adjunction, and `Φ'` is bijective there by
`bijective_map_of_mates` (the "second fact", Lemma 7.4 (4)) because `Φ` is fully faithful.  For
equivalences the counit `ε'_Y` is tested on the essential image of `t₂`, which lies in the
essential image of `Φ'` when `Φ` is essentially surjective (`α` is invertible).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace RelativeFM.Spaces.DescentAscent

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Mates

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']
  {Φ : A ⥤ B} {Φ' : A' ⥤ B'} {t₁ : A ⥤ A'} {u₁ : A' ⥤ A} {t₂ : B ⥤ B'} {u₂ : B' ⥤ B}
  (pp₁ : t₁ ⊣ u₁) (pp₂ : t₂ ⊣ u₂) (α : TwoSquare Φ t₁ t₂ Φ')

/-- **The mate relation on Hom sets** (GL26 Lemma 7.4, `lem:morph_adj`): for `g : t₁ B₀ ⟶ X`,
`α_{B₀} ≫ Φ'(g)` is the adjunct (under `t₂ ⊣ u₂`) of `Φ(g^♭) ≫ β_X`, where `g^♭ : B₀ ⟶ u₁ X` is
the adjunct of `g` and `β` the mate of `α`. -/
theorem app_comp_map_eq (B₀ : A) (X : A') (g : t₁.obj B₀ ⟶ X) :
    α.app B₀ ≫ Φ'.map g = (pp₂.homEquiv _ _).symm
      (Φ.map (pp₁.homEquiv _ _ g) ≫ (mateEquiv pp₁ pp₂ α).app X) := by
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    mateEquiv_counit pp₁ pp₂ α X]
  have hn := α.naturality (pp₁.homEquiv _ _ g)
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc, hn, Category.assoc, ← Φ'.map_comp]
  congr 2
  exact (Equiv.symm_apply_apply _ g).symm.trans (Adjunction.homEquiv_counit _ _ _ _)

/-- **Full faithfulness along an adjoint square, on one Hom set**: if `α_{B₀}` and `β_X` are
invertible and `Φ` is bijective on `Hom(B₀, u₁ X)`, then `Φ'` is bijective on `Hom(t₁ B₀, X)`. -/
theorem bijective_map_of_mates {B₀ : A} {X : A'} (hα : IsIso (α.app B₀))
    (hβ : IsIso ((mateEquiv pp₁ pp₂ α).app X))
    (hΦ : Function.Bijective (Φ.map : (B₀ ⟶ u₁.obj X) → _)) :
    Function.Bijective (Φ'.map : (t₁.obj B₀ ⟶ X) → _) := by
  have key : (Φ'.map : (t₁.obj B₀ ⟶ X) → _) =
      (fun k => inv (α.app B₀) ≫ k) ∘ (pp₂.homEquiv _ _).symm ∘
        (fun k => k ≫ (mateEquiv pp₁ pp₂ α).app X) ∘ Φ.map ∘ (pp₁.homEquiv _ _) := by
    funext g
    simp only [Function.comp_apply, ← app_comp_map_eq, IsIso.inv_hom_id_assoc]
  rw [key]
  refine Function.Bijective.comp ?_ ((pp₂.homEquiv _ _).symm.bijective.comp
    (Function.Bijective.comp ?_ (hΦ.comp (pp₁.homEquiv _ _).bijective)))
  · exact ⟨fun a b h => (cancel_epi (inv (α.app B₀))).1 h, fun k => ⟨α.app B₀ ≫ k, by simp⟩⟩
  · exact ⟨fun a b h => (cancel_mono ((mateEquiv pp₁ pp₂ α).app X)).1 h,
      fun k => ⟨k ≫ inv ((mateEquiv pp₁ pp₂ α).app X), by simp⟩⟩

end Mates

/-! ### Proposition 10.5, categorical form -/

section Proposition105

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']
  {Φ : A ⥤ B} {R : B ⥤ A} {Φ' : A' ⥤ B'} {R' : B' ⥤ A'} {t₁ : A ⥤ A'} {u₁ : A' ⥤ A}
  {t₂ : B ⥤ B'} {u₂ : B' ⥤ B}

/-- **GL26 Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`),
**categorical form**.  Let `Φ ⊣ R`, `Φ' ⊣ R'`, `t₁ ⊣ u₁`, `t₂ ⊣ u₂` and
`α : t₁ ∘ R ⟶ R' ∘ t₂` (GL26: `α^{K'}`, Lemma 6.11 for `K'`).  If the mate
`β = mateEquiv pp₂ pp₁ α : R ∘ u₂ ⟶ u₁ ∘ R'` of `α` under `t_i ⊣ u_i` is invertible (GL26:
`β^{K'}`, Lemma 10.1, the mate by Lemma 10.2), then the left mate
`λ : Φ' ∘ t₁ ⟶ t₂ ∘ Φ` of `α` under `Φ ⊣ R`, `Φ' ⊣ R'` is invertible.  (`λ` is the conjugate of
`β` under the composite adjunctions; GL26 Remark 10.6: invertibility of `α` alone would not
suffice.) -/
theorem isIso_mateEquiv_symm_of_isIso (adj : Φ ⊣ R) (adj' : Φ' ⊣ R') (pp₁ : t₁ ⊣ u₁)
    (pp₂ : t₂ ⊣ u₂) (α : TwoSquare R t₂ t₁ R') (hβ : IsIso (mateEquiv pp₂ pp₁ α)) :
    IsIso ((mateEquiv adj adj').symm α) := by
  have hα : α = (mateEquiv pp₂ pp₁).symm (mateEquiv pp₂ pp₁ α) :=
    (Equiv.symm_apply_apply _ α).symm
  rw [hα, iterated_mateEquiv_conjugateEquiv_symm]
  exact conjugateEquiv_symm_iso _ _ _

end Proposition105

/-! ### Ascent of full faithfulness and of equivalences -/

section Ascent

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] [Preadditive A'] [HasZeroObject A'] [HasShift A' ℤ]
  [∀ n : ℤ, (shiftFunctor A' n).Additive] [Pretriangulated A']
  {B' : Type u₄} [Category.{v₄} B'] [Preadditive B'] [HasZeroObject B'] [HasShift B' ℤ]
  [∀ n : ℤ, (shiftFunctor B' n).Additive] [Pretriangulated B']
  [HasShift A ℤ] [HasShift B ℤ]
  {Φ : A ⥤ B} {Φ' : A' ⥤ B'} {t₁ : A ⥤ A'} {u₁ : A' ⥤ A} {t₂ : B ⥤ B'} {u₂ : B' ⥤ B}
  [t₁.CommShift ℤ] [t₂.CommShift ℤ]
  (pp₁ : t₁ ⊣ u₁) (pp₂ : t₂ ⊣ u₂) (α : TwoSquare Φ t₁ t₂ Φ')

omit [Preadditive A'] [HasZeroObject A'] [∀ n : ℤ, (shiftFunctor A' n).Additive]
  [Pretriangulated A'] in
/-- The essential image of a functor commuting with the shift is stable under the shift. -/
theorem essImage_isStableUnderShift (F : A ⥤ A') [F.CommShift ℤ] :
    F.essImage.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ ⟨Y, ⟨e⟩⟩ =>
    ⟨Y⟦n⟧, ⟨(F.commShiftIso n).app Y ≪≫ (shiftFunctor A' n).mapIso e⟩⟩⟩

omit [HasZeroObject A'] [HasShift A' ℤ] [∀ n : ℤ, (shiftFunctor A' n).Additive]
  [Pretriangulated A'] [HasShift A ℤ] [t₁.CommShift ℤ] in
include pp₁ in
/-- If the right adjoint `u₁` of `t₁` reflects zero objects, the essential image of `t₁` detects
zero: an object receiving only zero morphisms from it is zero. -/
theorem isZero_of_forall_essImage [Preadditive A] [t₁.Additive]
    (hcons : ∀ Y : A', IsZero (u₁.obj Y) → IsZero Y) {Y : A'}
    (h : ∀ X : A', t₁.essImage X → ∀ a : X ⟶ Y, a = 0) : IsZero Y := by
  have : u₁.Additive := pp₁.right_adjoint_additive
  refine hcons Y ?_
  rw [IsZero.iff_id_eq_zero]
  have h0 := h _ (t₁.obj_mem_essImage (u₁.obj Y)) (pp₁.counit.app Y)
  have : 𝟙 (u₁.obj Y) = pp₁.homEquiv _ _ (pp₁.counit.app Y) := by
    rw [Adjunction.homEquiv_unit, pp₁.right_triangle_components]
  rw [this, h0, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

omit [HasZeroObject A'] [∀ n : ℤ, (shiftFunctor A' n).Additive] [Pretriangulated A'] in
/-- Precomposition with an isomorphism is bijective. -/
theorem bijective_precomp_iso {C : Type*} [Category C] {X Y : C} (e : X ≅ Y) (Z : C) :
    Function.Bijective (fun a : Y ⟶ Z => e.hom ≫ a) :=
  ⟨fun a b h => (cancel_epi e.hom).1 h, fun k => ⟨e.inv ≫ k, by simp⟩⟩

omit [Preadditive B'] [HasZeroObject B'] [HasShift B' ℤ] [∀ n : ℤ, (shiftFunctor B' n).Additive]
  [Pretriangulated B'] [HasShift B ℤ] [t₂.CommShift ℤ] in
include pp₁ pp₂ in
/-- **Ascent of full faithfulness** (the ascent step of GL26 Proposition 10.12, `prop:ascending`,
for "fully faithful"; module docstring).  If `α` and its mate `β` are invertible, `u₁` reflects
zero objects and `Φ` is fully faithful, then `Φ'` is fully faithful, for any right adjoint `R'` of
`Φ'`: its unit is invertible, by the criterion `isIso_of_bijective_postcomp_of_detects` on the
essential image of `t₁`. -/
theorem fullyFaithful_of_mates [Preadditive A] [t₁.Additive]
    (hα : ∀ B₀, IsIso (α.app B₀)) (hβ : ∀ X, IsIso ((mateEquiv pp₁ pp₂ α).app X))
    (hcons : ∀ Y : A', IsZero (u₁.obj Y) → IsZero Y) {R' : B' ⥤ A'} (adj' : Φ' ⊣ R')
    [Φ.Full] [Φ.Faithful] : Φ'.Full ∧ Φ'.Faithful := by
  have := essImage_isStableUnderShift t₁
  have hη : ∀ X, IsIso (adj'.unit.app X) := fun X => by
    refine isIso_of_bijective_postcomp_of_detects t₁.essImage
      (fun _ hY => isZero_of_forall_essImage pp₁ hcons hY)
      (adj'.unit.app X : X ⟶ R'.obj (Φ'.obj X)) fun A ⟨B₀, ⟨e⟩⟩ => ?_
    have hb := bijective_map_of_mates pp₁ pp₂ α (hα B₀) (hβ X)
      ((Functor.FullyFaithful.ofFullyFaithful Φ).map_bijective _ _)
    have key : (fun a : A ⟶ X => a ≫ (adj'.unit.app X : X ⟶ R'.obj (Φ'.obj X))) =
        adj'.homEquiv _ _ ∘ (fun k => Φ'.map e.inv ≫ k) ∘ Φ'.map ∘ (fun a => e.hom ≫ a) := by
      funext a
      simp [Adjunction.homEquiv_unit, ← Φ'.map_comp_assoc]
    exact (congrArg Function.Bijective key).mpr ((adj'.homEquiv _ _).bijective.comp
      ((bijective_precomp_iso (Φ'.mapIso e.symm) _).comp
        (hb.comp (bijective_precomp_iso e X))))
  have : IsIso adj'.unit := NatIso.isIso_of_isIso_app _
  exact ⟨adj'.fullyFaithfulLOfIsIsoUnit.full, adj'.fullyFaithfulLOfIsIsoUnit.faithful⟩

include pp₁ pp₂ in
/-- **Ascent of equivalences** (the ascent step of GL26 Proposition 10.12, `prop:ascending`, for
"an equivalence"; module docstring).  If `α` and its mate `β` are invertible, `u₁` and `u₂`
reflect zero objects and `Φ` is an equivalence, then `Φ'` is an equivalence: it is fully faithful
(`fullyFaithful_of_mates`), and the counit of `Φ' ⊣ R'` is invertible by the criterion
`isIso_of_bijective_postcomp_of_detects` on the essential image of `t₂`, which lies in the
essential image of `Φ'` (`t₂ Φ ≅ Φ' t₁` through `α`). -/
theorem isEquivalence_of_mates [Preadditive A] [t₁.Additive] [Preadditive B] [t₂.Additive]
    (hα : ∀ B₀, IsIso (α.app B₀)) (hβ : ∀ X, IsIso ((mateEquiv pp₁ pp₂ α).app X))
    (hcons₁ : ∀ Y : A', IsZero (u₁.obj Y) → IsZero Y)
    (hcons₂ : ∀ Y : B', IsZero (u₂.obj Y) → IsZero Y) {R' : B' ⥤ A'} (adj' : Φ' ⊣ R')
    [Φ.IsEquivalence] : Φ'.IsEquivalence := by
  obtain ⟨_, _⟩ := fullyFaithful_of_mates pp₁ pp₂ α hα hβ hcons₁ adj'
  have hη : IsIso adj'.unit := adj'.unit_isIso_of_L_fully_faithful
  have := essImage_isStableUnderShift t₂
  have hε : ∀ Y, IsIso (adj'.counit.app Y) := fun Y => by
    refine isIso_of_bijective_postcomp_of_detects t₂.essImage
      (fun _ hY => isZero_of_forall_essImage pp₂ hcons₂ hY) (adj'.counit.app Y)
      fun A ⟨B₁, ⟨e⟩⟩ => ?_
    let A₀ := Φ.objPreimage B₁
    let e' : Φ'.obj (t₁.obj A₀) ≅ A :=
      (asIso (α.app A₀)).symm ≪≫ t₂.mapIso (Φ.objObjPreimageIso B₁) ≪≫ e
    have key : (fun a : A ⟶ Φ'.obj (R'.obj Y) => a ≫ adj'.counit.app Y) =
        (fun k => e'.inv ≫ k) ∘ (adj'.homEquiv _ _).symm ∘
          (Functor.FullyFaithful.ofFullyFaithful Φ').preimage ∘ (fun a => e'.hom ≫ a) := by
      funext a
      simp [Adjunction.homEquiv_counit]
    exact (congrArg Function.Bijective key).mpr
      ((bijective_precomp_iso e'.symm _).comp ((adj'.homEquiv _ _).symm.bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful Φ').homEquiv.symm.bijective.comp
          (bijective_precomp_iso e' _))))
  have : IsIso adj'.counit := NatIso.isIso_of_isIso_app _
  exact adj'.toEquivalence.isEquivalence_functor

end Ascent

end RelativeFM.Spaces.DescentAscent
