/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.SphericalTwist.Family
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Evaluation data from an adjunction (category theory)

Used for GL26 Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`), to supply the functor `G`
of the twist theorem (`RelativeFM.SphericalTwist.EvaluationData`,
`FourierMukai/SphericalTwist/Family.lean`; Seidel–Thomas, Definition 2.9 and Proposition 2.10).

Let `L ⊣ R` be an adjunction of additive functors between preadditive categories (for the
theorem: `Lπ^* ⊣ Rπ_*` between `D^b_coh(Spec K)` and `D^b_coh(C)`), `G` an endofunctor with
`ev : G ⟶ 𝟭`, and `lam : R ⋙ L ≅ G` a natural isomorphism with `lam ≫ ev` the counit.  Let
`N n` (`𝒪_{Spec K}[n]`) be objects with `Hom(N n, N m) = 0` for `n ≠ m`, such that every `R F` is a
finite coproduct of objects `N n`, and let `X n ≅ L (N n)` (`𝒪_C[n]`) be objects all of whose
endomorphisms come from endomorphisms of `N n`.  Then:

* `adjunctionEvaluationData`: `G`, `ev` and the maps `a ↦ L(a^♭) ≫ lam` form evaluation data for
  the family `X`: `G F` is the coproduct of the `X n` along a basis of the `Hom(X n, F)`;
* `finite_of_adjunction`, `bounded_of_adjunction`: each `Hom(X n, F)` is finitely generated over
  `End(X n)`, and zero for all but finitely many `n`.
-/

open CategoryTheory CategoryTheory.Limits

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.SphericalTwist

universe v₁ v₂ u₁ u₂

variable {P₀ : Type u₁} {C : Type u₂} [Category.{v₁} P₀] [Category.{v₂} C] [Preadditive P₀]
  [Preadditive C] {L : P₀ ⥤ C} {R : C ⥤ P₀} (adj : L ⊣ R) [L.Additive] [R.Additive]
  {G : C ⥤ C} (ev : G ⟶ 𝟭 C) (lam : R ⋙ L ⟶ G)
  (hlam : ∀ F : C, lam.app F ≫ ev.app F = adj.counit.app F)
  {N : ℤ → P₀} {X : ℤ → C} (j : ∀ n : ℤ, L.obj (N n) ≅ X n)

/-- The morphism `X n ⟶ X m` induced by `g : N n ⟶ N m`. -/
def indHom {n m : ℤ} (g : N n ⟶ N m) : X n ⟶ X m :=
  (j n).inv ≫ L.map g ≫ (j m).hom

/-- The morphism `X n ⟶ F` adjoint to `c : N n ⟶ R F`. -/
def adjHom {n : ℤ} {F : C} (c : N n ⟶ R.obj F) : X n ⟶ F :=
  (j n).inv ≫ L.map c ≫ adj.counit.app F

omit [Preadditive P₀] [Preadditive C] [L.Additive] [R.Additive] in
theorem indHom_comp_adjHom {n m : ℤ} {F : C} (g : N n ⟶ N m) (c : N m ⟶ R.obj F) :
    indHom j g ≫ adjHom adj j c = adjHom adj j (g ≫ c) := by
  simp only [indHom, adjHom, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

/-- **The coevaluation** `Hom(X n, F) ⟶ Hom(X n, G F)`: `a ↦ L(a^♭) ≫ lam`, `a^♭ : N n ⟶ R F` the
transpose of `a`. -/
def adjCoev (F : C) (n : ℤ) : (X n ⟶ F) →+ (X n ⟶ G.obj F) where
  toFun a := (j n).inv ≫ L.map (adj.unit.app (N n) ≫ R.map ((j n).hom ≫ a)) ≫ lam.app F
  map_zero' := by simp
  map_add' a b := by
    simp only [Preadditive.comp_add, Functor.map_add, Preadditive.add_comp]

theorem adjCoev_apply (F : C) (n : ℤ) (a : X n ⟶ F) :
    adjCoev adj lam j F n a =
      (j n).inv ≫ L.map (adj.unit.app (N n) ≫ R.map ((j n).hom ≫ a)) ≫ lam.app F :=
  rfl

/-- The coevaluation of the morphism adjoint to `c : N n ⟶ R F` is `L c ≫ lam`. -/
theorem adjCoev_adjHom {n : ℤ} {F : C} (c : N n ⟶ R.obj F) :
    adjCoev adj lam j F n (adjHom adj j c) = (j n).inv ≫ L.map c ≫ lam.app F := by
  have h : adj.unit.app (N n) ≫ R.map (L.map c ≫ adj.counit.app F) = c := by
    have h' := (adj.homEquiv (N n) F).apply_symm_apply c
    rwa [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit] at h'
  rw [adjCoev_apply, adjHom, Iso.hom_inv_id_assoc, h]

omit [Preadditive P₀] [Preadditive C] [L.Additive] [R.Additive] in
/-- Every morphism `a : X n ⟶ F` is adjoint to its transpose. -/
theorem adjHom_transpose {n : ℤ} {F : C} (a : X n ⟶ F) :
    adjHom adj j (adj.unit.app (N n) ≫ R.map ((j n).hom ≫ a)) = a := by
  rw [adjHom, Functor.map_comp, Category.assoc, adj.counit_naturality,
    adj.left_triangle_components_assoc, Iso.inv_hom_id_assoc]

/-- The coevaluation is compatible with the morphisms induced from the `N n`. -/
theorem adjCoev_indHom_comp {n m : ℤ} (F : C) (g : N n ⟶ N m) (a : X m ⟶ F) :
    adjCoev adj lam j F n (indHom j g ≫ a) = indHom j g ≫ adjCoev adj lam j F m a := by
  have h : adj.unit.app (N n) ≫ R.map ((j n).hom ≫ indHom j g ≫ a) =
      g ≫ adj.unit.app (N m) ≫ R.map ((j m).hom ≫ a) := by
    rw [indHom, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, R.map_comp,
      ← Category.assoc, ← Category.assoc g]
    exact congrArg (· ≫ R.map ((j m).hom ≫ a)) (adj.unit.naturality g).symm
  rw [adjCoev_apply, adjCoev_apply, h, L.map_comp, indHom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

include hlam in
theorem adjCoev_ev (F : C) (n : ℤ) (a : X n ⟶ F) :
    adjCoev adj lam j F n a ≫ ev.app F = a := by
  rw [adjCoev_apply, Category.assoc, Category.assoc, hlam]
  exact adjHom_transpose adj j a

theorem adjCoev_natural {F F' : C} (φ : F ⟶ F') (n : ℤ) (a : X n ⟶ F) :
    adjCoev adj lam j F n a ≫ G.map φ = adjCoev adj lam j F' n (a ≫ φ) := by
  have h := lam.naturality φ
  simp only [Functor.comp_map] at h
  simp only [adjCoev_apply, Category.assoc, Functor.map_comp]
  rw [← h]

section Decomposition

variable {ι : Type} {F : C} {n : ι → ℤ} {c : ∀ i, N (n i) ⟶ R.obj F}
  (hc : IsColimit (Cofan.mk (R.obj F) c))

omit [R.Additive] in
include hc in
/-- **Every morphism `X m ⟶ F` is a combination of the morphisms adjoint to the summands of
`R F`**, for a finite coproduct decomposition `R F = ∐ᵢ N (n i)`. -/
theorem exists_eq_sum_adjHom [Fintype ι] {m : ℤ} (a : X m ⟶ F) :
    ∃ g : ∀ i, N m ⟶ N (n i), a = ∑ i, adjHom adj j (g i ≫ c i) := by
  have htot := IsBilimit.total (biconeIsBilimitOfColimitCoconeOfIsColimit hc)
  refine ⟨fun i => (adj.unit.app (N m) ≫ R.map ((j m).hom ≫ a)) ≫
    (Bicone.ofColimitCocone hc).π i, ?_⟩
  have h : (adj.unit.app (N m) ≫ R.map ((j m).hom ≫ a)) =
      ∑ i, ((adj.unit.app (N m) ≫ R.map ((j m).hom ≫ a)) ≫
        (Bicone.ofColimitCocone hc).π i) ≫ c i := by
    conv_lhs => rw [← Category.comp_id (adj.unit.app (N m) ≫ R.map ((j m).hom ≫ a))]
    erw [← htot]
    rw [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => (Category.assoc _ _ _).symm
  conv_lhs => rw [← adjHom_transpose adj j a, h]
  simp only [adjHom, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]

variable (hvan : ∀ n m : ℤ, n ≠ m → ∀ g : N n ⟶ N m, g = 0)

omit [R.Additive] in
include adj j hc hvan in
/-- `Hom(X m, F) = 0` unless `m` is one of the degrees of the decomposition of `R F`. -/
theorem eq_zero_of_notMem_range [Finite ι] {m : ℤ} (hm : m ∉ Set.range n) (a : X m ⟶ F) :
    a = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨g, rfl⟩ := exists_eq_sum_adjHom adj j hc a
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hvan m (n i) (fun h => hm ⟨i, h.symm⟩) (g i), Limits.zero_comp, adjHom, Functor.map_zero,
    Limits.zero_comp, Limits.comp_zero]

omit [R.Additive] in
include adj j hc hvan in
/-- **`Hom(X m, F)` is finitely generated over `End(X m)`**, for a finite coproduct decomposition
`R F = ∐ᵢ N (n i)`. -/
theorem finite_of_isColimit [Finite ι] (m : ℤ) :
    ∃ s : Finset (X m ⟶ F), ∀ b : X m ⟶ F,
      ∃ k : (X m ⟶ F) → (X m ⟶ X m), b = ∑ a ∈ s, k a ≫ a := by
  classical
  have := Fintype.ofFinite ι
  -- the generators: the morphisms adjoint to the summands of degree `m`
  let a' : ι → (X m ⟶ F) := fun i =>
    if h : n i = m then adjHom adj j (eqToHom (by rw [h]) ≫ c i) else 0
  refine ⟨Finset.univ.image a', fun b => ?_⟩
  obtain ⟨g, rfl⟩ := exists_eq_sum_adjHom adj j hc b
  let k' : ι → (X m ⟶ X m) := fun i =>
    if h : n i = m then indHom j (g i ≫ eqToHom (by rw [h])) else 0
  have hterm : ∀ i, adjHom adj j (g i ≫ c i) = k' i ≫ a' i := fun i => by
    by_cases h : n i = m
    · simp only [k', a', h, ↓reduceDIte]
      rw [indHom_comp_adjHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [hvan m (n i) (fun h' => h h'.symm) (g i)]
      simp only [k', a', h, ↓reduceDIte, Limits.zero_comp, adjHom, Functor.map_zero,
        Limits.comp_zero]
  refine ⟨fun a => ∑ i with a' i = a, k' i, ?_⟩
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  refine (Finset.sum_image' (fun i => k' i ≫ a' i) (fun i _ => ?_) :
    ∑ a ∈ Finset.univ.image a', (∑ i with a' i = a, k' i) ≫ a = ∑ i, k' i ≫ a' i).symm
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i' hi' => by rw [(Finset.mem_filter.1 hi').2]

variable [IsIso (lam.app F)]

include hc hvan in
/-- **The universal property of `G F`**: for a finite coproduct decomposition `R F = ∐ᵢ N (n i)`
and `lam` invertible at `F`, morphisms `G F ⟶ Z` correspond to families of `End(X m)`-linear maps
`Hom(X m, F) ⟶ Hom(X m, Z)`. -/
theorem existsUnique_desc_of_isColimit [Finite ι] (Z : C)
    (f : ∀ m : ℤ, (X m ⟶ F) →+ (X m ⟶ Z))
    (hf : ∀ (m : ℤ) (t : X m ⟶ X m) (a : X m ⟶ F), f m (t ≫ a) = t ≫ f m a) :
    ∃! ψ : G.obj F ⟶ Z, ∀ (m : ℤ) (a : X m ⟶ F), adjCoev adj lam j F m a ≫ ψ = f m a := by
  have := Fintype.ofFinite ι
  -- `f` is compatible with all morphisms induced from the `N n`
  have hf' : ∀ (m m' : ℤ) (g : N m ⟶ N m') (a : X m' ⟶ F),
      f m (indHom j g ≫ a) = indHom j g ≫ f m' a := fun m m' g a => by
    by_cases h : m = m'
    · subst h
      exact hf m _ a
    · rw [hvan m m' h g]
      simp only [indHom, Functor.map_zero, Limits.zero_comp, Limits.comp_zero, map_zero]
  -- the morphism out of `G F`
  let z : ∀ i, N (n i) ⟶ R.obj Z := fun i =>
    adj.homEquiv _ _ ((j (n i)).hom ≫ f (n i) (adjHom adj j (c i)))
  have hfac : ∀ i, c i ≫ Cofan.IsColimit.desc hc z = z i := fun i =>
    Cofan.IsColimit.fac hc z i
  let ψ : G.obj F ⟶ Z := inv (lam.app F) ≫ (adj.homEquiv _ _).symm (Cofan.IsColimit.desc hc z)
  have hψ : ∀ i, adjCoev adj lam j F (n i) (adjHom adj j (c i)) ≫ ψ =
      f (n i) (adjHom adj j (c i)) := fun i => by
    rw [adjCoev_adjHom]
    simp only [ψ, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← adj.homEquiv_naturality_left_symm, hfac, Equiv.symm_apply_apply,
      Iso.inv_hom_id_assoc]
  refine ⟨ψ, fun m a => ?_, fun ψ' hψ' => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_eq_sum_adjHom adj j hc a
    rw [map_sum, map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← indHom_comp_adjHom, adjCoev_indHom_comp, Category.assoc, hψ, hf']
  · rw [← cancel_epi (lam.app F)]
    apply (adj.homEquiv _ _).injective
    refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    have e1 : c i ≫ adj.homEquiv (R.obj F) Z (lam.app F ≫ ψ') =
        adj.homEquiv _ _ (L.map (c i) ≫ lam.app F ≫ ψ') :=
      (adj.homEquiv_naturality_left _ _).symm
    have e2 : c i ≫ adj.homEquiv (R.obj F) Z (lam.app F ≫ ψ) =
        adj.homEquiv _ _ (L.map (c i) ≫ lam.app F ≫ ψ) :=
      (adj.homEquiv_naturality_left _ _).symm
    refine e1.trans (Eq.trans (congrArg _ ?_) e2.symm)
    rw [← cancel_epi (j (n i)).inv]
    have h1 := hψ' (n i) (adjHom adj j (c i))
    rw [adjCoev_adjHom] at h1
    have h2 := hψ i
    rw [adjCoev_adjHom] at h2
    simp only [Category.assoc] at h1 h2
    exact h1.trans h2.symm

end Decomposition

variable (hvan : ∀ n m : ℤ, n ≠ m → ∀ g : N n ⟶ N m, g = 0)
  (hfull : ∀ (n : ℤ) (t : X n ⟶ X n), ∃ s : N n ⟶ N n, t = indHom j s)
  (hdec : ∀ F : C, ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (c : ∀ i, N (n i) ⟶ R.obj F),
    Nonempty (IsColimit (Cofan.mk (R.obj F) c)))
  [∀ F : C, IsIso (lam.app F)]

/-- **Evaluation data from an adjunction** (module docstring): `G` with `ev` and the coevaluation
maps `adjCoev`, for the family `X n ≅ L (N n)`. -/
def adjunctionEvaluationData : EvaluationData X where
  G := G
  ev := ev
  coev := adjCoev adj lam j
  coev_comp F n t a := by
    obtain ⟨s, rfl⟩ := hfull n t
    exact adjCoev_indHom_comp adj lam j F s a
  coev_ev := adjCoev_ev adj ev lam hlam j
  coev_natural := adjCoev_natural adj lam j
  existsUnique_desc F Z f hf := by
    obtain ⟨ι, _, n, c, ⟨hc⟩⟩ := hdec F
    exact existsUnique_desc_of_isColimit adj lam j hc hvan Z f hf

omit [R.Additive] in
include adj j hvan hdec in
/-- Each `Hom(X m, F)` is finitely generated over `End(X m)`. -/
theorem finite_of_adjunction (F : C) (m : ℤ) :
    ∃ s : Finset (X m ⟶ F), ∀ b : X m ⟶ F,
      ∃ k : (X m ⟶ F) → (X m ⟶ X m), b = ∑ a ∈ s, k a ≫ a := by
  obtain ⟨ι, _, n, c, ⟨hc⟩⟩ := hdec F
  exact finite_of_isColimit adj j hc hvan m

omit [R.Additive] in
include adj j hvan hdec in
/-- `Hom(X m, F) = 0` for all but finitely many `m`. -/
theorem bounded_of_adjunction (F : C) : {m : ℤ | ∃ b : X m ⟶ F, b ≠ 0}.Finite := by
  obtain ⟨ι, _, n, c, ⟨hc⟩⟩ := hdec F
  refine (Set.finite_range n).subset fun m ⟨b, hb⟩ => ?_
  by_contra hm
  exact hb (eq_zero_of_notMem_range adj j hc hvan hm b)

end RelativeFM.Spaces.Elliptic
