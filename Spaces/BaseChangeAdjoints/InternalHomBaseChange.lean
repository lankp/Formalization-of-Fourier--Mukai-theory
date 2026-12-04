/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.BidualityPush
import StacksFrontier.CategoryTheory.Monoidal.Rigid
import Spaces.BaseChangeAdjoints.MonoidalMate

/-!
# Internal Homs, monoidal functors and the trace: categorical steps of GL26 Lemma 9.2

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9,
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`).  GL26's proof compares two duality
isomorphisms through the commutative diagram `diag:relative_dual_base_change_compatibility`, using
Stacks 0E5L (compatibility of the base change map `β` with traces) and the uniqueness of the
morphism adjoint to a given pairing.  This file records the steps that are pure category theory,
in the language of `Spaces/QuasiPerfectRest/BidualityPush.lean`: an *internal Hom from `K` to `L`*
is an object `I` with an evaluation `e : I ⊗ K ⟶ L` such that `g ↦ g ▷ K ≫ e` is bijective on
`Hom(T, I)` for every `T`.

## Main results

* `isIso_of_whiskerRight_comp_eq`: a morphism between two internal Homs from `K` to `L` commuting
  with the evaluations is an isomorphism.
* `bijective_map_evaluation`: a monoidal functor `F` carries an internal Hom from a dualizable `K`
  into `𝟙` to an internal Hom from `F K` into `𝟙`, with evaluation
  `F I ⊗ F K ⟶ F(I ⊗ K) ⟶ F 𝟙 ⟶ 𝟙` (duals are preserved: AxiomMath's `ExactPairing.map`).
* `pushPairing_eq_μ`: the pairing `G I ⊗ G K ⟶ G (I ⊗ K)` of `BidualityPush.lean` (projection
  map, then counit) is the tensorator of the lax monoidal structure of the right adjoint `G`
  (Mathlib's `Adjunction.rightAdjointLaxMonoidal`), i.e. the relative cup product (Stacks 0B6C).
* `isIso_map_of_evaluation`: **the pushed-forward step of Lemma 9.2**: for monoidal adjunctions
  `F ⊣ G ⊣ a`, `F' ⊣ G' ⊣ a'`, monoidal `u`, `v`, a base change map `θ` compatible with the cup
  products and a `β` compatible with the traces, `G'(θ_K)` is invertible when `G K` is dualizable.
* `twistEvaluation_map`, `isIso_map_whiskerRight_of_isIso_map`: the twisted comparison
  `φ ▷ v P'` is the comparison `θ_{P ⊗ K}` for the twist, up to isomorphisms of internal Homs
  (GL26: `θ_E ⊗^L L(g')^*P` identifies with `θ_K`, `K = P^∨ ⊗ E`).
* `mateEquiv_inv_trace`: **Stacks 0E5L, categorically**: for adjunctions `G₁ ⊣ a₁`, `G₂ ⊣ a₂`
  (`Rp_* ⊣ p^×`, `Rp'_* ⊣ (p')^×`) and an invertible `θ` (`θ_□`), the base change map
  `β = mate(θ⁻¹)` is compatible with the traces (the counits): `θ ≫ G₂(β_M) ≫ Tr₂ = u(Tr₁)`.
* `isIso_map_of_mates`: the pushed-forward step for `θ = mate(α)` with `α` monoidal and
  `β = mate(θ⁻¹)`: the cup-product and trace compatibilities are then automatic
  (`isMonoidal_mateEquiv`, `mateEquiv_inv_trace`).

Mathlib and AxiomMath's monoidal-category statements only; nothing is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor

namespace RelativeFM.Spaces.BaseChangeAdjoints

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section InternalHom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- **A morphism between internal Homs commuting with the evaluations is an isomorphism.**  If
`e₁ : I₁ ⊗ K ⟶ L` and `e₂ : I₂ ⊗ K ⟶ L` exhibit `I₁`, `I₂` as internal Homs from `K` to `L` and
`φ ▷ K ≫ e₂ = e₁`, then `φ : I₁ ⟶ I₂` is an isomorphism. -/
theorem isIso_of_whiskerRight_comp_eq {K L I₁ I₂ : C} {e₁ : I₁ ⊗ K ⟶ L} {e₂ : I₂ ⊗ K ⟶ L}
    (h₁ : ∀ T : C, Function.Bijective fun g : T ⟶ I₁ => g ▷ K ≫ e₁)
    (h₂ : ∀ T : C, Function.Bijective fun g : T ⟶ I₂ => g ▷ K ≫ e₂)
    (φ : I₁ ⟶ I₂) (hφ : φ ▷ K ≫ e₂ = e₁) : IsIso φ := by
  obtain ⟨e, he⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective e₁ e₂ h₁ h₂
  have : φ = e.hom := (h₂ I₁).injective (hφ.trans he.symm)
  rw [this]
  infer_instance

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- **A monoidal functor carries an internal Hom into `𝟙` out of a dualizable object to an internal
Hom into `𝟙`.**  If `K` has a left dual `K'` and `e : I ⊗ K ⟶ 𝟙` exhibits `I` as an internal Hom
from `K` to `𝟙`, then `F I` is an internal Hom from `F K` to `𝟙`, with evaluation
`F I ⊗ F K ⟶ F(I ⊗ K) ⟶ F 𝟙 ⟶ 𝟙`.  (`I ≅ K'` compatibly with the evaluations, and `F K'` is a
left dual of `F K`, AxiomMath's `ExactPairing.map`.) -/
theorem bijective_map_evaluation (F : C ⥤ D) [F.Monoidal] {K I : C} (K' : C) [ExactPairing K K']
    {e : I ⊗ K ⟶ 𝟙_ C} (h : ∀ T : C, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e) (T : D) :
    Function.Bijective fun g : T ⟶ F.obj I =>
      g ▷ F.obj K ≫ LaxMonoidal.μ F I K ≫ F.map e ≫ OplaxMonoidal.η F := by
  obtain ⟨i, hi⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective e (ε_ K K') h
    (QuasiPerfectRest.bijective_whiskerRight_comp_evaluation K K')
  let := ExactPairing.map F K K'
  have hf : (fun g : T ⟶ F.obj I =>
      g ▷ F.obj K ≫ LaxMonoidal.μ F I K ≫ F.map e ≫ OplaxMonoidal.η F) =
      (fun g' : T ⟶ F.obj K' => g' ▷ F.obj K ≫ ε_ (F.obj K) (F.obj K')) ∘
        fun g => g ≫ F.map i.hom := by
    funext g
    simp only [Function.comp_apply, ExactPairing.map_evaluation, comp_whiskerRight,
      Category.assoc, ← hi, Functor.map_comp, LaxMonoidal.μ_natural_left_assoc]
  rw [hf]
  exact (QuasiPerfectRest.bijective_whiskerRight_comp_evaluation (F.obj K) (F.obj K') T).comp
    ⟨fun a b hab => by simpa using congrArg (· ≫ F.map i.inv) hab,
      fun y => ⟨y ≫ F.map i.inv, by simp [← Functor.map_comp]⟩⟩

/-- Composing the evaluation of an internal Hom with an isomorphism `L ≅ L'` gives an internal Hom
into `L'`. -/
theorem bijective_whiskerRight_comp_iso {K I L L' : C} {e : I ⊗ K ⟶ L}
    (h : ∀ T : C, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e) (s : L ⟶ L') [IsIso s]
    (T : C) : Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e ≫ s := by
  have hf : (fun g : T ⟶ I => g ▷ K ≫ e ≫ s) = (fun w => w ≫ s) ∘ fun g => g ▷ K ≫ e := by
    funext g
    simp
  rw [hf]
  exact Function.Bijective.comp ⟨fun a b hab => by simpa using congrArg (· ≫ inv s) hab,
    fun y => ⟨y ≫ inv s, by simp⟩⟩ (h T)

/-- Precomposing the evaluation of an internal Hom from `K` with `I ◁ t` for an isomorphism
`t : K' ≅ K` gives an internal Hom from `K'`. -/
theorem bijective_whiskerRight_whiskerLeft_comp {K K' I L : C} {e : I ⊗ K ⟶ L}
    (h : ∀ T : C, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e) (t : K' ⟶ K) [IsIso t]
    (T : C) : Function.Bijective fun g : T ⟶ I => g ▷ K' ≫ I ◁ t ≫ e := by
  have hf : (fun g : T ⟶ I => g ▷ K' ≫ I ◁ t ≫ e) =
      (fun w => T ◁ t ≫ w) ∘ fun g => g ▷ K ≫ e := by
    funext g
    simp [whisker_exchange_assoc]
  rw [hf]
  exact Function.Bijective.comp ⟨fun a b hab => by simpa using congrArg (T ◁ inv t ≫ ·) hab,
    fun y => ⟨T ◁ inv t ≫ y, by simp [← MonoidalCategory.whiskerLeft_comp_assoc]⟩⟩ (h T)

section Twist

open Functor.LaxMonoidal Functor.OplaxMonoidal QuasiPerfectRest

variable (v : C ⥤ D) [v.Monoidal]

/-- A monoidal functor preserves the contraction `(I ⊗ P') ⊗ P ⟶ I ⊗ (P' ⊗ P) ⟶ I` of an exact
pairing `P ⊣ P'` (the morphism `(tensorRightHomEquiv _ P P' I).symm 𝟙` of `twistEvaluation`),
followed by any `φ : v I ⟶ I'`. -/
theorem map_contraction_comp {I : C} {I' : D} (φ : v.obj I ⟶ I') (P P' : C) [ExactPairing P P'] :
    letI := ExactPairing.map v P P'
    μ v (I ⊗ P') P ≫ v.map ((tensorRightHomEquiv (I ⊗ P') P P' I).symm (𝟙 _)) ≫ φ =
      (δ v I P' ≫ φ ▷ v.obj P') ▷ v.obj P ≫
        (tensorRightHomEquiv (I' ⊗ v.obj P') (v.obj P) (v.obj P') I').symm (𝟙 _) := by
  let := ExactPairing.map v P P'
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, id_whiskerRight, Category.id_comp,
    Functor.map_comp, Monoidal.map_associator, Monoidal.map_whiskerLeft,
    Monoidal.map_rightUnitor, ExactPairing.map_evaluation, Category.assoc, Monoidal.μ_δ_assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, ← associator_naturality_left_assoc]
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- **Twisting commutes with the comparison of internal Homs.**  If `φ : v I ⟶ I'` is adjoint to
`v I ⊗ v K ⟶ v(I ⊗ K) ⟶ v L ⟶ L'` (`hφ`), then `v(I ⊗ P') ≅ v I ⊗ v P' ⟶ I' ⊗ v P'` is adjoint,
for the twisted evaluations (`QuasiPerfectRest.twistEvaluation`) and `v(P ⊗ K) ≅ v P ⊗ v K`, to
`v(I ⊗ P') ⊗ v(P ⊗ K) ⟶ v((I ⊗ P') ⊗ (P ⊗ K)) ⟶ v L ⟶ L'`.  (GL26: `Q ⊗ θ_E` identifies with
`θ_{P ⊗ E}`, Stacks 08J9, 08JJ.) -/
theorem twistEvaluation_map {K I L : C} (e : I ⊗ K ⟶ L) {I' L' : D} (e' : I' ⊗ v.obj K ⟶ L')
    (φ : v.obj I ⟶ I') (w : v.obj L ⟶ L') (hφ : φ ▷ v.obj K ≫ e' = μ v I K ≫ v.map e ≫ w)
    (P P' : C) [ExactPairing P P'] :
    letI := ExactPairing.map v P P'
    (δ v I P' ≫ φ ▷ v.obj P') ▷ v.obj (P ⊗ K) ≫ (I' ⊗ v.obj P') ◁ δ v P K ≫
        twistEvaluation e' (v.obj P) (v.obj P') =
      μ v (I ⊗ P') (P ⊗ K) ≫ v.map (twistEvaluation e P P') ≫ w := by
  let := ExactPairing.map v P P'
  have hk := map_contraction_comp v φ P P'
  simp only [twistEvaluation, Functor.map_comp, Monoidal.map_associator_inv, Category.assoc,
    Monoidal.μ_δ_assoc]
  rw [← μ_natural_left_assoc, ← hφ, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← hk]
  simp only [comp_whiskerRight, Category.assoc]

/-- **The twisted comparison of internal Homs is the comparison for the twist** (GL26, proof of
Lemma 9.2: "under these isomorphisms, the morphism `θ_E ⊗^L L(g')^*P` identifies with `θ_K`").  Let
`φ : v I ⟶ I'` be adjoint to `v I ⊗ v K ⟶ v(I ⊗ K) ⟶ v L ⟶ L'` (`hφ`), let `J` be an internal Hom
from `P ⊗ K` to `L`, `J'` one from `v(P ⊗ K)` to `L'`, and `φ_J : v J ⟶ J'` adjoint to
`v J ⊗ v(P ⊗ K) ⟶ v(J ⊗ (P ⊗ K)) ⟶ v L ⟶ L'` (`hφJ`).  Since `I ⊗ P'` and `I' ⊗ v P'` are also
internal Homs from `P ⊗ K` and `v(P ⊗ K)` (`bijective_twistEvaluation`), there are isomorphisms
`J ≅ I ⊗ P'`, `J' ≅ I' ⊗ v P'` under which `φ_J` is `v(I ⊗ P') ≅ v I ⊗ v P' ⟶ I' ⊗ v P'`
(`twistEvaluation_map`).  Hence, for every functor `H`, if `H φ_J` is an isomorphism then so is
`H(φ ▷ v P')`. -/
theorem isIso_map_whiskerRight_of_isIso_map {K I L : C} {e : I ⊗ K ⟶ L}
    (hI : ∀ T : C, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e)
    {I' L' : D} {e' : I' ⊗ v.obj K ⟶ L'}
    (hI' : ∀ T : D, Function.Bijective fun g : T ⟶ I' => g ▷ v.obj K ≫ e')
    (φ : v.obj I ⟶ I') (w : v.obj L ⟶ L') (hφ : φ ▷ v.obj K ≫ e' = μ v I K ≫ v.map e ≫ w)
    (P P' : C) [ExactPairing P P'] {J : C} {eJ : J ⊗ (P ⊗ K) ⟶ L}
    (hJ : ∀ T : C, Function.Bijective fun g : T ⟶ J => g ▷ (P ⊗ K) ≫ eJ)
    {J' : D} {eJ' : J' ⊗ v.obj (P ⊗ K) ⟶ L'}
    (hJ' : ∀ T : D, Function.Bijective fun g : T ⟶ J' => g ▷ v.obj (P ⊗ K) ≫ eJ')
    (φJ : v.obj J ⟶ J') (hφJ : φJ ▷ v.obj (P ⊗ K) ≫ eJ' = μ v J (P ⊗ K) ≫ v.map eJ ≫ w)
    {E : Type*} [Category E] (H : D ⥤ E) (hH : IsIso (H.map φJ)) :
    IsIso (H.map (φ ▷ v.obj P')) := by
  let := ExactPairing.map v P P'
  have hI₂ := bijective_twistEvaluation hI P P'
  have hI'₂ := bijective_whiskerRight_whiskerLeft_comp
    (bijective_twistEvaluation hI' (v.obj P) (v.obj P')) (δ v P K)
  obtain ⟨ψ, hψ⟩ := (hI₂ J).2 eJ
  obtain ⟨ψ', hψ'⟩ := (hI'₂ J').2 eJ'
  dsimp only at hψ hψ'
  have : IsIso ψ := isIso_of_whiskerRight_comp_eq hJ hI₂ ψ hψ
  have key : v.map ψ ≫ δ v I P' ≫ φ ▷ v.obj P' = φJ ≫ ψ' := by
    apply (hI'₂ (v.obj J)).1
    dsimp only
    rw [comp_whiskerRight, Category.assoc, twistEvaluation_map v e e' φ w hφ P P',
      μ_natural_left_assoc, ← v.map_comp_assoc, hψ, comp_whiskerRight, Category.assoc, hψ',
      hφJ]
  have h := congrArg H.map key
  simp only [Functor.map_comp] at h
  have : IsIso (H.map (v.map ψ) ≫ H.map (δ v I P') ≫ H.map (φ ▷ v.obj P')) := by
    rw [h]
    have : IsIso ψ' := isIso_of_whiskerRight_comp_eq hJ' hI'₂ ψ' hψ'
    infer_instance
  have := IsIso.of_isIso_comp_left (H.map (v.map ψ)) (H.map (δ v I P') ≫ H.map (φ ▷ v.obj P'))
  exact IsIso.of_isIso_comp_left (H.map (δ v I P')) (H.map (φ ▷ v.obj P'))

end Twist

end InternalHom

section CupProduct

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} [F.Braided] {G : D ⥤ C} (adj : F ⊣ G)

/-- **The pairing of `BidualityPush.lean` is the relative cup product**: `pushPairing adj I K`
(the projection map `G I ⊗ G K ⟶ G (F G I ⊗ K)` followed by `G` of the counit) is the tensorator
`μ G I K` of the lax monoidal structure `Adjunction.rightAdjointLaxMonoidal` of the right adjoint
`G` (Stacks 0B6C: both are adjoint to `F(G I ⊗ G K) ≅ F G I ⊗ F G K ⟶ I ⊗ K`). -/
theorem pushPairing_eq_μ (I K : D) :
    letI := adj.rightAdjointLaxMonoidal
    QuasiPerfectRest.pushPairing adj I K = LaxMonoidal.μ G I K := by
  let := adj.rightAdjointLaxMonoidal
  apply MonoidalProjectionFormula.ext_of_counit adj
  rw [map_rightAdjointLaxMonoidal_μ_comp_counit, QuasiPerfectRest.pushPairing, Functor.map_comp,
    Category.assoc, MonoidalProjectionFormula.counit_naturality',
    MonoidalProjectionFormula.map_projectionFormulaMap_comp_counit_assoc, whisker_exchange,
    tensorHom_def]

end CupProduct

/-! ### Stacks 0E5L for functors -/

section Trace

variable {C₁ : Type u₁} {D₁ : Type u₂} {C₂ : Type u₃} {D₂ : Type u₄} [Category.{v₁} C₁]
  [Category.{v₂} D₁] [Category.{v₃} C₂] [Category.{v₄} D₂]
  {G₁ : D₁ ⥤ C₁} {a₁ : C₁ ⥤ D₁} {G₂ : D₂ ⥤ C₂} {a₂ : C₂ ⥤ D₂} {u : C₁ ⥤ C₂} {v : D₁ ⥤ D₂}

/-- **Stacks 0E5L** (the base change map is compatible with the traces), for functors: for
adjunctions `G₁ ⊣ a₁`, `G₂ ⊣ a₂` (`Rf_* ⊣ f^×`, `Rf'_* ⊣ (f')^×`) and an invertible
`θ : G₁ ⋙ u ⟶ v ⋙ G₂` (`θ_□ : Lg^* Rf_* ⟶ Rf'_* L(g')^*`), the base change map
`β = mate(θ⁻¹) : a₁ ⋙ v ⟶ u ⋙ a₂` satisfies `θ_{a₁ M} ≫ G₂(β_M) ≫ Tr₂ = u(Tr₁ M)`. -/
theorem mateEquiv_inv_trace (cp : G₁ ⊣ a₁) (cp' : G₂ ⊣ a₂) (θ : G₁ ⋙ u ⟶ v ⋙ G₂) [IsIso θ]
    (M : C₁) :
    θ.app (a₁.obj M) ≫ G₂.map ((mateEquiv cp cp' (inv θ)).app M) ≫ cp'.counit.app (u.obj M) =
      u.map (cp.counit.app M) := by
  have h := mateEquiv_counit cp cp' (inv θ) M
  simp only [Functor.comp_obj] at h
  rw [h, NatIso.isIso_inv_app, IsIso.hom_inv_id_assoc]

end Trace

/-! ### The pushed-forward step of Lemma 9.2 -/

section PushedForward

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {CX : Type u₁} [Category.{v₁} CX] [MonoidalCategory CX] [BraidedCategory CX]
  {CY : Type u₂} [Category.{v₂} CY] [MonoidalCategory CY] [BraidedCategory CY]
  {CX' : Type u₃} [Category.{v₃} CX'] [MonoidalCategory CX'] [BraidedCategory CX']
  {CY' : Type u₄} [Category.{v₄} CY'] [MonoidalCategory CY'] [BraidedCategory CY']
  {F : CX ⥤ CY} [F.Braided] {G : CY ⥤ CX} (adj : F ⊣ G) {a : CX ⥤ CY} (adj' : G ⊣ a)
  {F' : CX' ⥤ CY'} [F'.Braided] {G' : CY' ⥤ CX'} (adj₂ : F' ⊣ G') {a' : CX' ⥤ CY'}
  (adj₂' : G' ⊣ a')
  {u : CX ⥤ CX'} [u.Monoidal] {v : CY ⥤ CY'} [v.Monoidal]
  (θ : G ⋙ u ⟶ v ⋙ G') (β : a ⋙ v ⟶ u ⋙ a') (c : u.obj (𝟙_ CX) ≅ 𝟙_ CX')

/-- **The pushed-forward step of Lemma 9.2** (`lem:base_change_relative_dualizing_complex`),
categorically.  Data: monoidal adjunctions `F ⊣ G ⊣ a` and `F' ⊣ G' ⊣ a'` (for `Lf^* ⊣ Rf_* ⊣ f^×`
and `L(f')^* ⊣ Rf'_* ⊣ (f')^×`), monoidal functors `u`, `v` (for `Lg^*`, `L(g')^*`), a base
change map `θ : G ⋙ u ⟶ v ⋙ G'` compatible with the cup products (`htensor`, Stacks 0H9A:
`mate_comparison_tensor`), a map `β : a ⋙ v ⟶ u ⋙ a'` compatible with the traces at `𝟙` (`htrace`,
Stacks 0E5L: `mateEquiv_inv_trace`) and `c : u 𝟙 ≅ 𝟙`.  Let `I` be an
internal Hom from `K` to `a 𝟙` (`I = 𝐑𝓗om(K, f^×𝒪)`), `I'` one from `v K` to `a' 𝟙`, and
`φ : v I ⟶ I'` the morphism adjoint to `v I ⊗ v K ⟶ v(I ⊗ K) ⟶ v a 𝟙 ⟶ a' u 𝟙 ≅ a' 𝟙` (`hφ`;
GL26's `θ_K`).  If `G K` is dualizable, the projection maps of `K` and `v K` are invertible and
`θ` is invertible at `I` and `K` (`hθI`, `hθK`), then **`G' φ` is an isomorphism**.

GL26's argument through the diagram `diag:relative_dual_base_change_compatibility`: `u(G I)` and
`G'(I')` are both internal Homs from `u(G K) ≅ G'(v K)` to `𝟙` (Stacks 0GG5 as
`QuasiPerfectRest.bijective_pushEvaluation`, transported along `u` by `bijective_map_evaluation`),
and `θ_I ≫ G' φ` commutes with the two evaluations (the cup product, the naturality of `θ`, the
trace), so it is invertible (`isIso_of_whiskerRight_comp_eq`). -/
theorem isIso_map_of_evaluation
    (htensor : ∀ A A' : CY,
      letI := adj.rightAdjointLaxMonoidal
      letI := adj₂.rightAdjointLaxMonoidal
      μ u (G.obj A) (G.obj A') ≫ u.map (μ G A A') ≫ θ.app (A ⊗ A') =
        (θ.app A ⊗ₘ θ.app A') ≫ μ G' (v.obj A) (v.obj A') ≫ G'.map (μ v A A'))
    (htrace : θ.app (a.obj (𝟙_ CX)) ≫ G'.map (β.app (𝟙_ CX)) ≫
      adj₂'.counit.app (u.obj (𝟙_ CX)) = u.map (adj'.counit.app (𝟙_ CX)))
    {K I : CY} {e : I ⊗ K ⟶ a.obj (𝟙_ CX)}
    (hI : ∀ T : CY, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e)
    {I' : CY'} {e' : I' ⊗ v.obj K ⟶ a'.obj (𝟙_ CX')}
    (hI' : ∀ T : CY', Function.Bijective fun g : T ⟶ I' => g ▷ v.obj K ≫ e')
    (φ : v.obj I ⟶ I')
    (hφ : φ ▷ v.obj K ≫ e' = μ v I K ≫ v.map e ≫ β.app (𝟙_ CX) ≫ a'.map c.hom)
    (K' : CX) [ExactPairing (G.obj K) K']
    [∀ Z : CX, IsIso (MonoidalProjectionFormula.projectionFormulaMap adj K Z)]
    [∀ Z : CX', IsIso (MonoidalProjectionFormula.projectionFormulaMap adj₂ (v.obj K) Z)]
    (hθI : IsIso (θ.app I)) (hθK : IsIso (θ.app K)) : IsIso (G'.map φ) := by
  have := hθI
  have := hθK
  let := adj.rightAdjointLaxMonoidal
  let := adj₂.rightAdjointLaxMonoidal
  -- `u (G I)` is an internal Hom from `u (G K)` to `𝟙`
  have h₁ := bijective_whiskerRight_comp_iso
    (bijective_map_evaluation u K' (QuasiPerfectRest.bijective_pushEvaluation adj adj' hI))
    (inv (η u) ≫ c.hom)
  -- `G' I'` is an internal Hom from `u (G K)` to `𝟙`, through `θ_K`
  have h₂ := bijective_whiskerRight_whiskerLeft_comp
    (QuasiPerfectRest.bijective_pushEvaluation adj₂ adj₂' hI') (θ.app K)
  have hψ := isIso_of_whiskerRight_comp_eq h₁ h₂ (θ.app I ≫ G'.map φ) ?_
  · exact IsIso.of_isIso_comp_left (θ.app I) (G'.map φ)
  simp only [pushPairing_eq_μ, IsIso.hom_inv_id_assoc, Category.assoc]
  have hn := θ.naturality e
  simp only [Functor.comp_map] at hn
  rw [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, μ_natural_left_assoc,
    ← G'.map_comp_assoc, hφ, ← tensorHom_def_assoc, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, ← reassoc_of% (htensor I K),
    ← reassoc_of% hn, adj₂'.counit_naturality, reassoc_of% htrace]
  simp only [Functor.map_comp, Category.assoc]

/-- **The pushed-forward step of Lemma 9.2, for base change maps that are mates** (the form used
on `D_qc`): as `isIso_map_of_evaluation`, with `θ = mate(α)` the mate of a monoidal
`α : u ⋙ F' ⟶ F ⋙ v` (`λ_□`) under `F ⊣ G`, `F' ⊣ G'`, and `β = mate(θ⁻¹)` under `G ⊣ a`,
`G' ⊣ a'`.  The compatibilities with the cup products (Stacks 0H9A) and with the traces (Stacks
0E5L) are then automatic (`isMonoidal_mateEquiv`, `mateEquiv_inv_trace`). -/
theorem isIso_map_of_mates (α : u ⋙ F' ⟶ F ⋙ v) [NatTrans.IsMonoidal α]
    (hθ : IsIso (mateEquiv adj adj₂ α)) (c : u.obj (𝟙_ CX) ≅ 𝟙_ CX')
    {K I : CY} {e : I ⊗ K ⟶ a.obj (𝟙_ CX)}
    (hI : ∀ T : CY, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e)
    {I' : CY'} {e' : I' ⊗ v.obj K ⟶ a'.obj (𝟙_ CX')}
    (hI' : ∀ T : CY', Function.Bijective fun g : T ⟶ I' => g ▷ v.obj K ≫ e')
    (φ : v.obj I ⟶ I')
    (hφ : φ ▷ v.obj K ≫ e' = μ v I K ≫ v.map e ≫
      (mateEquiv adj' adj₂' (inv (mateEquiv adj adj₂ α))).app (𝟙_ CX) ≫ a'.map c.hom)
    (K' : CX) [ExactPairing (G.obj K) K']
    [∀ Z : CX, IsIso (MonoidalProjectionFormula.projectionFormulaMap adj K Z)]
    [∀ Z : CX', IsIso (MonoidalProjectionFormula.projectionFormulaMap adj₂ (v.obj K) Z)] :
    IsIso (G'.map φ) := by
  let := adj.rightAdjointLaxMonoidal
  let := adj₂.rightAdjointLaxMonoidal
  have hmon := isMonoidal_mateEquiv adj adj₂ α
  exact isIso_map_of_evaluation adj adj' adj₂ adj₂' (mateEquiv adj adj₂ α)
    (mateEquiv adj' adj₂' (inv (mateEquiv adj adj₂ α))) c
    (fun A A' => by simpa only [LaxMonoidal.comp_μ, Category.assoc] using hmon.tensor A A')
    (mateEquiv_inv_trace adj' adj₂' (mateEquiv adj adj₂ α) (𝟙_ CX)) hI hI' φ hφ K'
    (NatIso.isIso_app_of_isIso _ _) (NatIso.isIso_app_of_isIso _ _)

end PushedForward

end RelativeFM.Spaces.BaseChangeAdjoints
