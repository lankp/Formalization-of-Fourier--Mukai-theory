/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.TorIndependent
import Spaces.NonVacuity

/-!
# GL26 Lemma 6.13: fibres away from the image of the support of the kernel

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Lemma 6.13** (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`): let
`f₁ : Y₁ ⟶ S` and `f₂ : Y₂ ⟶ S` be morphisms of algebraic spaces and `K ∈ D_qc(Y₁ ×_S Y₂)`.  For
`p ∉ (f₁ ∘ p₁)(Supp(K))` and any representative `t : Spec(k) ⟶ S` of `p`, with the cube
(`diag:fm_cube_pullback`) obtained by base change along `t`, `L(t')^*K` is relatively perfect over
`Y₁ ×_S Spec(k)` (resp. `Y₂ ×_S Spec(k)`).  Moreover `L(t')^*K ≅ 0`; in particular
`Φ_{L(t')^*K}(E) ≅ 0` for all `E ∈ D_qc(Y₁ ×_S Spec(k))`.  Here `p₁ = pullback.fst f₁ f₂`.

## What is proved

* `ptsMap_hom_eq`: a representative `x : Spec(k) ⟶ X` of a point sends every point of `Spec(k)`
  to `[x] ∈ |X|` (a field-valued point of `Spec(k)` composed with `x` dominates `x`; Stacks
  03BT).  No input.
* `isZero_baseChangeKernel`: the claim "`L(t')^*K ≅ 0`": the image of `|t'|` is disjoint from
  `Supp(K)`, since `f₁ ∘ p₁ ∘ t'` factors through `t`, whose image is `{p}`; then Stacks 08GF and
  04K5 (AxiomMath's `isZero_smallEtaleDerivedModulePullback_of_disjoint`, the tagged input
  `LP26.PullbackDisjointInput`), as in GL26's proof.
* `isRelPerfOver_and_isZero_fibreTransform_of_notMem`: the relative perfectness over both factors
  and the vanishing of `Φ_{L(t')^*K}`.

## Implementation notes

More general than the manuscript: `K` is any object of `D(𝒪)` (GL26: `K ∈ D_qc`), and
`Φ_{L(t')^*K}(E) ≅ 0` is proved for every `E ∈ D(𝒪)` (GL26: `E ∈ D_qc`).  The statement as printed
is its corollary `SpacesVerified.baseChangeKernel_trivial_of_not_mem_image_supp`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Points -/

/-- `|g ∘ f| = |g| ∘ |f|` (AxiomMath's `pointsMap_comp`). -/
theorem ptsMap_comp_apply {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) (q : Pts X) :
    ptsMap (f ≫ g) q = ptsMap g (ptsMap f q) :=
  congrFun (pointsMap_comp B S hS X.1 f.hom g.hom) q

/-- **A representative `x : Spec(k) ⟶ X` sends every point of `Spec(k)` to `[x]`** (Stacks 03BT):
a field-valued point `y : Spec(ℓ) ⟶ Spec(k)` composed with `x` is dominated by `x` through `y`,
so it has the same class. -/
theorem ptsMap_hom_eq {X : AlgebraicSpaces B S hS} (x : Representative X) (q : Pts x.space) :
    ptsMap x.hom q = x.point := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep q
  refine Quot.sound ⟨_, FieldValuedPoint.dominates_refl B S hS X.1 _, ⟨y.value, ?_⟩⟩
  exact (yonedaEquiv_symm_app_apply x.value _ y.value).symm

/-! ### Lemma 6.13 -/

section Cube

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **`L(t')^*K ≅ 0`** for a representative `t = x.hom` of a point `p ∉ (f₁ ∘ p₁)(Supp(K))`:
the second sentence of Lemma 6.13
(`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`). -/
theorem isZero_baseChangeKernel (hdisj : LP26.PullbackDisjointInput B S hS)
    (K : D B S hS (pullback f₁ f₂)) (x : Representative S')
    (hx : x.point ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) :
    IsZero (baseChangeKernel f₁ f₂ x.hom K) := by
  refine hdisj (cubeMap f₁ f₂ x.hom) (supp _ K) K
    ((cohomologySupportedOn_iff_supp_subset _ _ K).2 subset_rfl)
    (Set.disjoint_left.2 ?_)
  rintro _ ⟨q, rfl⟩ hq
  refine hx ⟨_, hq, ?_⟩
  have e : cubeMap f₁ f₂ x.hom ≫ pullback.fst f₁ f₂ ≫ f₁ =
      (pullback.fst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) ≫
        pullback.snd f₁ x.hom) ≫ x.hom := by
    rw [cubeMap_fst_assoc, pullback.condition, Category.assoc]
  have h := ptsMap_comp_apply (cubeMap f₁ f₂ x.hom) (pullback.fst f₁ f₂ ≫ f₁) q
  rw [e, ptsMap_comp_apply, ptsMap_hom_eq] at h
  exact h.symm

/-- **Lemma 6.13** (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`).  Let
`f₁`, `f₂` be morphisms, `K ∈ D(Y₁ ×_{S'} Y₂)`, `p ∉ (f₁ ∘ p₁)(Supp(K))` (`p₁ = pullback.fst f₁ f₂`)
and `x` a representative of `p`, `t = x.hom`.  Then `L(t')^*K` is relatively perfect over
`Y₁ ×_{S'} Spec(k)` and over `Y₂ ×_{S'} Spec(k)`, and `Φ_{L(t')^*K}(E) ≅ 0` for every
`E ∈ D(Y₁ ×_{S'} Spec(k))`.  The vanishing `L(t')^*K ≅ 0` is `isZero_baseChangeKernel`.

More general than the manuscript: `K` and `E` range over `D(𝒪)`, not only `D_qc` (module
docstring, "Implementation notes").  Input:
`LP26.PullbackDisjointInput` (Stacks 08GF, 04K5). -/
theorem isRelPerfOver_and_isZero_fibreTransform_of_notMem (hdisj : LP26.PullbackDisjointInput B S
    hS)
    (K : D B S hS (pullback f₁ f₂)) (p : Pts S')
    (hp : p ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) (x : Representative S')
    (hx : x.Represents p) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ∧
      ∀ E : D B S hS (pullback f₁ x.hom), IsZero ((fibreTransform f₁ f₂ x.hom K).obj E) := by
  have hz := isZero_baseChangeKernel f₁ f₂ hdisj K x (hx ▸ hp)
  exact ⟨isRelativelyPerfect_of_isZero _ hz, isRelativelyPerfect_of_isZero _ hz,
    fun E => isZero_spanTransform_obj _ _ hz E⟩

end Cube

end RelativeFM.Spaces.Dbcoh
