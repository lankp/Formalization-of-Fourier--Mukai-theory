/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# A spanning-family criterion for an endofunctor to be an equivalence

Auxiliary to the Seidel–Thomas twist theorem (`FourierMukai/SphericalTwist/Twist.lean`).

Let `C` be a pretriangulated category, `X : ι → C` a family of objects that is stable under
`[1]` and `[-1]` up to isomorphism, and `X^⊥` the class of objects `F` with `Hom(X i, F) = 0` for
all `i`.

## Main results

* `RelativeFM.SphericalTwist.isIso_of_spanning`: a morphism `η : A ⟶ B` such that
  `Hom(ω, A) ⟶ Hom(ω, B)` is bijective for every `ω` among the `X i` and every `ω ∈ X^⊥` is an
  isomorphism.
* `RelativeFM.SphericalTwist.isEquivalence_of_spanning`: a functor `T : C ⥤ C` with a right
  adjoint is an equivalence as soon as `Hom(ω, A) ⟶ Hom(T ω, T A)` is bijective for every object
  `A` and every `ω` among the `X i` or in `X^⊥`, each `X i` is isomorphic to some `T (X j)`, and
  each `F ∈ X^⊥` is isomorphic to `T F`.

## Implementation notes

This is the argument of Bridgeland, Theorem 2.3 (full faithfulness can be tested on a spanning
class, Definition 2.1), for the class `{X i} ∪ X^⊥`, applied to the unit and
to the counit of the adjunction.  Compared with Bridgeland, `T` and its adjoint are not assumed
to be exact, nor to commute with the shift; in exchange the bijectivity is asked for every `A`,
not only for `A` in the spanning class.  The equivalence is not obtained from Bridgeland's
Theorem 3.3 (which asks for an indecomposable target) but from the same cone argument for the
counit, using the two conditions on the essential image.

Orthogonality is written out (`∀ (i : ι) (a : X i ⟶ F), a = 0`) in the statements, the form in
which the criterion is applied.

## References

* T. Bridgeland, *Equivalences of triangulated categories and Fourier–Mukai transforms*

## Tags

spanning class, fully faithful, equivalence, triangulated category
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace RelativeFM.SphericalTwist

section Category

variable {C : Type u} [Category.{v} C]

/-- Bijectivity of `Hom(ω, A) ⟶ Hom(ω, B)` only depends on the isomorphism class of `ω`. -/
theorem bijective_comp_of_iso {ω ω' A B : C} (e : ω ≅ ω') (η : A ⟶ B)
    (h : Function.Bijective fun a : ω ⟶ A => a ≫ η) :
    Function.Bijective fun a : ω' ⟶ A => a ≫ η := by
  have : (fun a : ω' ⟶ A => a ≫ η) =
      e.homFromEquiv ∘ (fun a : ω ⟶ A => a ≫ η) ∘ e.homFromEquiv.symm := by
    funext a
    simp
  rw [this]
  exact e.homFromEquiv.bijective.comp (h.comp e.homFromEquiv.symm.bijective)

end Category

section Shift

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasShift C ℤ] {ι : Type w}
  (X : ι → C)

/-- If the family `X` is stable under `[1]` up to isomorphism, then `X^⊥` is stable under
`[-1]`: a morphism `X i ⟶ F[-1]` is zero if all morphisms `X j ⟶ F` are. -/
theorem hom_shift_neg_one_eq_zero (hsh : ∀ i, ∃ j, Nonempty ((X i)⟦(1 : ℤ)⟧ ≅ X j)) {F : C}
    (hF : ∀ (i : ι) (a : X i ⟶ F), a = 0) (i : ι) (a : X i ⟶ F⟦(-1 : ℤ)⟧) : a = 0 := by
  obtain ⟨j, ⟨e⟩⟩ := hsh i
  let c := shiftFunctorCompIsoId C (-1 : ℤ) 1 (by norm_num)
  have h1 : e.inv ≫ a⟦(1 : ℤ)⟧' ≫ c.hom.app F = 0 := hF j _
  have h2 : a⟦(1 : ℤ)⟧' = 0 := by
    rw [← cancel_epi e.inv, ← cancel_mono (c.hom.app F), Category.assoc, h1, comp_zero, zero_comp]
  exact (shiftFunctor C (1 : ℤ)).map_injective (by rw [h2, Functor.map_zero])

end Shift

section Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `A ⟶ B ⟶ K ⟶ A[1]` be a distinguished triangle and `ω` an object such that
`Hom(ω, A) ⟶ Hom(ω, B)` is surjective and `Hom(ω[-1], A) ⟶ Hom(ω[-1], B)` is injective.  Then
`Hom(ω, K) = 0`. -/
theorem hom_eq_zero_of_distTriang {A B K : C} (η : A ⟶ B) (p : B ⟶ K) (δ : K ⟶ A⟦(1 : ℤ)⟧)
    (h : Triangle.mk η p δ ∈ distTriang C) (ω : C)
    (hsurj : ∀ g : ω ⟶ B, ∃ g' : ω ⟶ A, g = g' ≫ η)
    (hinj : ∀ g : ω⟦(-1 : ℤ)⟧ ⟶ A, g ≫ η = 0 → g = 0) (f : ω ⟶ K) : f = 0 := by
  have h31 : δ ≫ η⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ h
  have h1 : f ≫ δ = 0 := by
    let c := shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)
    have hnat : (η⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫ c.hom.app B = c.hom.app A ≫ η := c.hom.naturality η
    have h3 : (f ≫ δ)⟦(-1 : ℤ)⟧' ≫ c.hom.app A = 0 := hinj _ (by
      rw [Category.assoc, ← hnat, ← Functor.map_comp_assoc, Category.assoc, h31, comp_zero,
        Functor.map_zero, zero_comp])
    have h4 : (f ≫ δ)⟦(-1 : ℤ)⟧' = 0 := by
      rw [← cancel_mono (c.hom.app A), h3, zero_comp]
    exact (shiftFunctor C (-1 : ℤ)).map_injective (by rw [h4, Functor.map_zero])
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ h f h1
  obtain ⟨v, rfl⟩ := hsurj u
  have h12 : η ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ h
  rw [hu]
  change (v ≫ η) ≫ p = 0
  rw [Category.assoc, h12, comp_zero]

variable {ι : Type w} (X : ι → C)

/-- **Spanning-family criterion for an isomorphism.**  Let `X` be a family of objects of a
pretriangulated category, stable under `[1]` and `[-1]` up to isomorphism.  A morphism
`η : A ⟶ B` such that `Hom(ω, A) ⟶ Hom(ω, B)` is bijective for every `ω = X i` and for every
`ω` with `Hom(X i, ω) = 0` for all `i`, is an isomorphism. -/
theorem isIso_of_spanning (hsh : ∀ i, ∃ j, Nonempty ((X i)⟦(1 : ℤ)⟧ ≅ X j))
    (hsh' : ∀ i, ∃ j, Nonempty ((X i)⟦(-1 : ℤ)⟧ ≅ X j)) {A B : C} (η : A ⟶ B)
    (hX : ∀ i, Function.Bijective fun a : X i ⟶ A => a ≫ η)
    (horth : ∀ F : C, (∀ (i : ι) (a : X i ⟶ F), a = 0) →
      Function.Bijective fun a : F ⟶ A => a ≫ η) : IsIso η := by
  obtain ⟨K, p, δ, h⟩ := distinguished_cocone_triangle η
  have key : ∀ ω : C, (Function.Bijective fun a : ω ⟶ A => a ≫ η) →
      (Function.Bijective fun a : ω⟦(-1 : ℤ)⟧ ⟶ A => a ≫ η) → ∀ f : ω ⟶ K, f = 0 :=
    fun ω h₁ h₂ f => hom_eq_zero_of_distTriang η p δ h ω
      (fun g => (h₁.2 g).imp fun _ hg => hg.symm)
      (fun g hg => h₂.1 (by simpa only [zero_comp] using hg)) f
  have hK : ∀ (i : ι) (a : X i ⟶ K), a = 0 := fun i => by
    obtain ⟨j, ⟨e⟩⟩ := hsh' i
    exact key _ (hX i) (bijective_comp_of_iso e.symm η (hX j))
  have hK0 : 𝟙 K = 0 := key K (horth K hK) (horth _ (hom_shift_neg_one_eq_zero X hsh hK)) _
  exact (Triangle.isZero₃_iff_isIso₁ _ h).1 ((IsZero.iff_id_eq_zero K).2 hK0)

/-- **Spanning-family criterion for an equivalence.**  Let `X` be a family of objects of a
pretriangulated category `C`, stable under `[1]` and `[-1]` up to isomorphism, and let
`T : C ⥤ C` have a right adjoint.  Suppose that for every object `A` the map
`Hom(ω, A) ⟶ Hom(T ω, T A)` is bijective for `ω = X i` and for every `ω` with `Hom(X i, ω) = 0`
for all `i`; that every `X i` is isomorphic to some `T (X j)`; and that every such `ω` is
isomorphic to `T ω`.  Then `T` is an equivalence.  (`T` is not assumed to be exact.) -/
theorem isEquivalence_of_spanning (hsh : ∀ i, ∃ j, Nonempty ((X i)⟦(1 : ℤ)⟧ ≅ X j))
    (hsh' : ∀ i, ∃ j, Nonempty ((X i)⟦(-1 : ℤ)⟧ ≅ X j)) (T : C ⥤ C) [T.IsLeftAdjoint]
    (hX : ∀ (i : ι) (A : C), Function.Bijective fun a : X i ⟶ A => T.map a)
    (horth : ∀ F : C, (∀ (i : ι) (a : X i ⟶ F), a = 0) →
      ∀ A : C, Function.Bijective fun a : F ⟶ A => T.map a)
    (himX : ∀ i, ∃ j, Nonempty (X i ≅ T.obj (X j)))
    (himorth : ∀ F : C, (∀ (i : ι) (a : X i ⟶ F), a = 0) → Nonempty (F ≅ T.obj F)) :
    T.IsEquivalence := by
  let adj := Adjunction.ofIsLeftAdjoint T
  -- the unit is an isomorphism
  have hunit : ∀ (ω A : C), (Function.Bijective fun a : ω ⟶ A => T.map a) →
      Function.Bijective fun a : ω ⟶ A => a ≫ adj.unit.app A := fun ω A hω => by
    have : (fun a : ω ⟶ A => a ≫ adj.unit.app A) =
        adj.homEquiv ω (T.obj A) ∘ fun a : ω ⟶ A => T.map a := by
      funext a
      simp [Adjunction.homEquiv_unit]
    rw [this]
    exact (adj.homEquiv ω (T.obj A)).bijective.comp hω
  have : ∀ A : C, IsIso (adj.unit.app A) := fun A =>
    isIso_of_spanning X hsh hsh' _ (fun i => hunit _ _ (hX i A))
      (fun F hF => hunit _ _ (horth F hF A))
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  -- hence `T` is fully faithful, and the counit is an isomorphism
  let ff : T.FullyFaithful := adj.fullyFaithfulLOfIsIsoUnit
  have hcounit : ∀ (A₀ B : C),
      Function.Bijective fun g : T.obj A₀ ⟶ T.obj (T.rightAdjoint.obj B) =>
        g ≫ adj.counit.app B := fun A₀ B => by
    have : (fun g : T.obj A₀ ⟶ T.obj (T.rightAdjoint.obj B) => g ≫ adj.counit.app B) =
        (adj.homEquiv A₀ B).symm ∘ ff.homEquiv.symm := by
      funext g
      obtain ⟨g₀, rfl⟩ := ff.map_surjective g
      simp [Adjunction.homEquiv_counit]
    rw [this]
    exact (adj.homEquiv A₀ B).symm.bijective.comp ff.homEquiv.symm.bijective
  have : ∀ B : C, IsIso (adj.counit.app B) := fun B =>
    isIso_of_spanning X hsh hsh' _
      (fun i => by
        obtain ⟨j, ⟨e⟩⟩ := himX i
        exact bijective_comp_of_iso e.symm _ (hcounit (X j) B))
      (fun F hF => by
        obtain ⟨e⟩ := himorth F hF
        exact bijective_comp_of_iso e.symm _ (hcounit F B))
  exact adj.toEquivalence.isEquivalence_functor

end Pretriangulated

end RelativeFM.SphericalTwist
