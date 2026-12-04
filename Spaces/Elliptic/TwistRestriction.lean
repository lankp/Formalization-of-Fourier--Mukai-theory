/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.EvaluationOfAdjunction
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Restriction of a twist triangle to a triangulated subcategory (category theory)

Used for GL26 Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`).  Let `𝒟` be a pretriangulated
category and `Q` a triangulated subcategory (for the theorem: `D^b_coh(C)` in `D(𝒪_C)`).  Let
`G, M, T` be endofunctors of `𝒟`, `G` and `T` preserving `Q`, with natural transformations
`α : G ⟶ M`, `β : M ⟶ T`, `γ : T ⟶ G[1]` forming distinguished triangles on `Q`, and `τ : M ⟶ 𝟭`
invertible on `Q` (the transforms with kernels `𝒪`, `RΔ_*𝒪`, `C_π` and Lemma 2.25).  Then on
`Q.FullSubcategory`:

* `resEval : G ⟶ 𝟭`, `resUnit : 𝟭 ⟶ T`, `resConn : T ⟶ G[1]` are natural transformations of the
  restricted functors, and `res_distinguished`: `G F ⟶ F ⟶ T F ⟶ (G F)[1]` is distinguished;
* `isEquivalence_resFunctor_of_twist`: with evaluation data for `G` from an adjunction
  (`adjunctionEvaluationData`), a spherical family and a right adjoint of `T`, the restriction of
  `T` is an equivalence (the twist theorem, `EvaluationData.isEquivalence_of_isSphericalFamily`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.SphericalTwist

variable {D₀ : Type*} [Category D₀] [Preadditive D₀] [HasZeroObject D₀] [HasShift D₀ ℤ]
  [∀ n : ℤ, (shiftFunctor D₀ n).Additive] [Pretriangulated D₀]
  (Q : ObjectProperty D₀) [Q.IsTriangulated]

/-- The restriction to `Q` of an endofunctor preserving `Q`. -/
abbrev resFunctor (F : D₀ ⥤ D₀) (hF : ∀ A, Q A → Q (F.obj A)) :
    Q.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (Q.ι ⋙ F) fun A => hF A.obj A.property

variable {G M T : D₀ ⥤ D₀} (hG : ∀ A, Q A → Q (G.obj A)) (hT : ∀ A, Q A → Q (T.obj A))
  (α : G ⟶ M) (β : M ⟶ T) (γ : T ⟶ G ⋙ shiftFunctor D₀ (1 : ℤ))
  (τ : M ⟶ 𝟭 D₀) (hτ : ∀ A, Q A → IsIso (τ.app A))

/-- The evaluation `G ⟶ 𝟭` on `Q`: `α` followed by `τ`. -/
def resEval : resFunctor Q G hG ⟶ 𝟭 Q.FullSubcategory where
  app A := ObjectProperty.homMk (α.app A.obj ≫ τ.app A.obj)
  naturality A A' φ := by
    ext
    have h1 := α.naturality φ.hom
    have h2 := τ.naturality φ.hom
    simp only [Functor.id_obj, Functor.id_map] at h2
    change G.map φ.hom ≫ α.app A'.obj ≫ τ.app A'.obj = (α.app A.obj ≫ τ.app A.obj) ≫ φ.hom
    rw [reassoc_of% h1, h2, Category.assoc]

include hτ in
/-- The morphism `𝟭 ⟶ T` on `Q`: the inverse of `τ` followed by `β`. -/
def resUnit : 𝟭 Q.FullSubcategory ⟶ resFunctor Q T hT where
  app A :=
    haveI := hτ A.obj A.property
    ObjectProperty.homMk (inv (τ.app A.obj) ≫ β.app A.obj)
  naturality A A' φ := by
    have := hτ A.obj A.property
    have := hτ A'.obj A'.property
    ext
    have h1 := β.naturality φ.hom
    have h2 := τ.naturality φ.hom
    simp only [Functor.id_obj, Functor.id_map] at h2
    change φ.hom ≫ inv (τ.app A'.obj) ≫ β.app A'.obj =
      (inv (τ.app A.obj) ≫ β.app A.obj) ≫ T.map φ.hom
    rw [Category.assoc, ← h1, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [IsIso.comp_inv_eq, Category.assoc, h2, IsIso.inv_hom_id_assoc]

/-- The connecting morphism `T ⟶ G[1]` on `Q`. -/
def resConn : resFunctor Q T hT ⟶ resFunctor Q G hG ⋙ shiftFunctor Q.FullSubcategory (1 : ℤ) where
  app A := Q.fullyFaithfulι.preimage
    (γ.app A.obj ≫ (Q.ι.commShiftIso (1 : ℤ)).inv.app ((resFunctor Q G hG).obj A))
  naturality A A' φ := by
    apply Q.ι.map_injective
    have h1 := γ.naturality φ.hom
    have h2 := (Q.ι.commShiftIso (1 : ℤ)).inv.naturality ((resFunctor Q G hG).map φ)
    simp only [Functor.comp_map] at h1 h2
    rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.map_preimage,
      Functor.FullyFaithful.map_preimage]
    have h1' : T.map φ.hom ≫ γ.app A'.obj ≫
          (Q.ι.commShiftIso (1 : ℤ)).inv.app ((resFunctor Q G hG).obj A') =
        γ.app A.obj ≫ (shiftFunctor D₀ (1 : ℤ)).map (G.map φ.hom) ≫
          (Q.ι.commShiftIso (1 : ℤ)).inv.app ((resFunctor Q G hG).obj A') :=
      (Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ (Q.ι.commShiftIso (1 : ℤ)).inv.app ((resFunctor Q G hG).obj A')) h1).trans
          (Category.assoc _ _ _))
    exact h1'.trans ((congrArg (γ.app A.obj ≫ ·) h2).trans (Category.assoc _ _ _).symm)

include hτ in
/-- **The restricted triangles are distinguished**: `G A ⟶ A ⟶ T A ⟶ (G A)[1]` in `Q`, if
`G A ⟶ M A ⟶ T A ⟶ (G A)[1]` is distinguished for `A ∈ Q`. -/
theorem res_distinguished
    (hdist : ∀ A, Q A → Triangle.mk (α.app A) (β.app A) (γ.app A) ∈ distTriang D₀)
    (A : Q.FullSubcategory) :
    Triangle.mk ((resEval Q hG α τ).app A) ((resUnit Q hT β τ hτ).app A)
        ((resConn Q hG hT γ).app A) ∈ distTriang Q.FullSubcategory := by
  have := hτ A.obj A.property
  change Q.ι.mapTriangle.obj _ ∈ distTriang D₀
  refine isomorphic_distinguished _ (hdist A.obj A.property) _
    (Triangle.isoMk _ _ (Iso.refl _) (asIso (τ.app A.obj)).symm (Iso.refl _) ?_ ?_ ?_)
  · change (α.app A.obj ≫ τ.app A.obj) ≫ inv (τ.app A.obj) = 𝟙 _ ≫ α.app A.obj
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change (inv (τ.app A.obj) ≫ β.app A.obj) ≫ 𝟙 _ = inv (τ.app A.obj) ≫ β.app A.obj
    rw [Category.comp_id]
  · have h : Q.ι.map ((resConn Q hG hT γ).app A) = γ.app A.obj ≫
        (Q.ι.commShiftIso (1 : ℤ)).inv.app ((resFunctor Q G hG).obj A) :=
      Q.fullyFaithfulι.map_preimage _
    change (Q.ι.map ((resConn Q hG hT γ).app A) ≫
        (Q.ι.commShiftIso (1 : ℤ)).hom.app ((resFunctor Q G hG).obj A)) ≫
          (shiftFunctor D₀ (1 : ℤ)).map (𝟙 (G.obj A.obj)) = 𝟙 (T.obj A.obj) ≫ γ.app A.obj
    refine (congrArg (fun t => (t ≫ (Q.ι.commShiftIso (1 : ℤ)).hom.app ((resFunctor Q G hG).obj A))
      ≫ (shiftFunctor D₀ (1 : ℤ)).map (𝟙 (G.obj A.obj))) h).trans ?_
    refine (congrArg (_ ≫ ·) ((shiftFunctor D₀ (1 : ℤ)).map_id _)).trans
      ((Category.comp_id _).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (γ.app A.obj ≫ ·) ((Q.ι.commShiftIso (1 : ℤ)).inv_hom_id_app _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

include hτ in
/-- **The restricted twist is an equivalence** (the twist theorem of Seidel–Thomas,
`EvaluationData.isEquivalence_of_isSphericalFamily`, for the restricted functors): if the
restriction of `G` with `resEval` carries the evaluation data of an adjunction `L ⊣ R`
(`adjunctionEvaluationData`) for a spherical family `X n ≅ L (N n)`, and the restriction of `T`
has a right adjoint, then the restriction of `T` is an equivalence. -/
theorem isEquivalence_resFunctor_of_twist
    (hdist : ∀ A, Q A → Triangle.mk (α.app A) (β.app A) (γ.app A) ∈ distTriang D₀)
    {P₀ : Type*} [Category P₀] [Preadditive P₀] {L : P₀ ⥤ Q.FullSubcategory}
    {R : Q.FullSubcategory ⥤ P₀} (adj : L ⊣ R) [L.Additive] [R.Additive]
    (lam : R ⋙ L ⟶ resFunctor Q G hG)
    (hlam : ∀ A, lam.app A ≫ (resEval Q hG α τ).app A = adj.counit.app A)
    [∀ A, IsIso (lam.app A)] {N : ℤ → P₀} {X : ℤ → Q.FullSubcategory}
    (j : ∀ n : ℤ, L.obj (N n) ≅ X n)
    (hvan : ∀ n m : ℤ, n ≠ m → ∀ g : N n ⟶ N m, g = 0)
    (hfull : ∀ (n : ℤ) (t : X n ⟶ X n), ∃ s : N n ⟶ N n, t = indHom j s)
    (hdec : ∀ A, ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (c : ∀ i, N (n i) ⟶ R.obj A),
      Nonempty (IsColimit (Cofan.mk (R.obj A) c)))
    {d : ℤ} {θ : ∀ k : ℤ, X k ⟶ X (k + d)} (hX : IsSphericalFamily X d θ)
    [(resFunctor Q T hT).IsLeftAdjoint] : (resFunctor Q T hT).IsEquivalence :=
  (adjunctionEvaluationData adj (resEval Q hG α τ) lam hlam j hvan hfull
      hdec).isEquivalence_of_isSphericalFamily
    (resFunctor Q T hT) (resUnit Q hT β τ hτ) (resConn Q hG hT γ)
    (res_distinguished Q hG hT α β γ τ hτ hdist) hX

end RelativeFM.Spaces.Elliptic
