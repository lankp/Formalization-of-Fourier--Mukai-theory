/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.IntegralTransform
import Spaces.LP26.Recollement
import Spaces.Mates.Qcqs
import Spaces.QuasiPerfectRest.Proposition512

/-!
# GL26 Definition C.3: 2-morphisms induced by morphisms of kernels

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), Appendix C,
**Definition C.3** (`cmp:def:induced`).  Let `f_i : Y_i ⟶ S` be proper flat morphisms of Noetherian
algebraic spaces and `f'₂ : Y₁ ×_S Y₂ ⟶ Y₁`, `f'₁ : Y₁ ×_S Y₂ ⟶ Y₂` the projections.  A morphism
`w : M ⟶ N` in `D_qc(Y₁ ×_S Y₂)` induces `Φ_w : Φ_M ⇒ Φ_N` with components
`(Φ_w)_A = R(f'₁)_*(L(f'₂)^*A ⊗^L w)`; a 2-morphism `Φ_M ⇒ Φ_N` is **induced by a morphism of
kernels** if it is of the form `Φ_w`.

## What is defined

* `spanTransformMap p q w : spanTransform p q M ⟶ spanTransform p q N` for a span
  `Y₁ ←p− W −q→ Y₂`, and `transformOverMap g₁ g₂ w` for `W = Y₁ ×_Z Y₂`: GL26's `Φ_w`, with
  components `Rq_*(Lp^*A ⊗^L w)` (`transformOverMap_app`).  It is functorial in `w`
  (`transformOverMap_id`, `transformOverMap_comp`).
* `IsInducedByKernelMorphism α`: `α = Φ_w` for some `w`.
* `spanTransform_commShift`, `transformOver_commShift`: `Φ_K` commutes with the shifts (from
  `Lp^*`, `- ⊗^L K`, `Rq_*`).
* `spanTransformMap_commShift`, `transformOverMap_commShift`: `Φ_w` commutes with the shifts, i.e.
  is a 2-morphism of `Triang` (Definition B.6, `def:trinat_trans`; Mathlib's `NatTrans.CommShift`),
  from the two-variable shift structure `commShift₂` of AxiomMath's derived tensor product.

## Rendering

* `Φ_w` is defined on all of `D(𝒪_{Y₁})` and for any kernels (GL26: `A ∈ D_qc(Y₁)`, `M, N` in
  `D_qc`, `f_i` proper flat between Noetherian spaces); the hypotheses are not needed to define it.
* `Triang` is rendered as triangulated categories with functors and natural transformations that
  commute with the shifts (Mathlib's `Functor.CommShift`, `NatTrans.CommShift`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Kernels

open RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Span

variable {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)

/-- **`Φ_w`** for a span `Y₁ ←p− W −q→ Y₂` and a morphism `w : M ⟶ N` in `D(𝒪_W)`: the natural
transformation `Rq_*(Lp^*(-) ⊗^L M) ⟶ Rq_*(Lp^*(-) ⊗^L N)` with components `Rq_*(Lp^*A ⊗^L w)`. -/
def spanTransformMap {M N : D B S hS W} (w : M ⟶ N) : spanTransform p q M ⟶ spanTransform p q N :=
  Functor.whiskerLeft (pull p) (Functor.whiskerRight ((tensor W).flip.map w) (push q))

theorem spanTransformMap_app {M N : D B S hS W} (w : M ⟶ N) (A : D B S hS Y₁) :
    (spanTransformMap p q w).app A = (push q).map (((tensor W).obj ((pull p).obj A)).map w) :=
  rfl

@[simp]
theorem spanTransformMap_id (M : D B S hS W) : spanTransformMap p q (𝟙 M) = 𝟙 _ := by
  ext A
  simp [spanTransformMap_app]; rfl

@[simp]
theorem spanTransformMap_comp {M N P : D B S hS W} (w : M ⟶ N) (w' : N ⟶ P) :
    spanTransformMap p q (w ≫ w') = spanTransformMap p q w ≫ spanTransformMap p q w' := by
  ext A
  simp [spanTransformMap_app]; rfl

end Span

section Over

variable {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)

/-- **Definition C.3** (`cmp:def:induced`): the 2-morphism `Φ_w : Φ_M ⇒ Φ_N` induced by a
morphism of kernels `w : M ⟶ N` in `D(𝒪_{Y₁ ×_Z Y₂})`, with components
`(Φ_w)_A = R(f'₁)_*(L(f'₂)^*A ⊗^L w)` (`transformOverMap_app`; `f'₂ = pullback.fst g₁ g₂`,
`f'₁ = pullback.snd g₁ g₂`).  Defined for any morphisms `g_i` and on all of `D(𝒪)`. -/
@[paper GL26 "cmp:def:induced" "on D(𝒪), for any morphisms g_i"]
def transformOverMap {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) :
    transformOver g₁ g₂ M ⟶ transformOver g₁ g₂ N :=
  spanTransformMap (pullback.fst g₁ g₂) (pullback.snd g₁ g₂) w

theorem transformOverMap_app {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) (A : D B S hS Y₁) :
    (transformOverMap g₁ g₂ w).app A =
      (push (pullback.snd g₁ g₂)).map
        (((tensor _).obj ((pull (pullback.fst g₁ g₂)).obj A)).map w) :=
  rfl

@[simp]
theorem transformOverMap_id (M : D B S hS (pullback g₁ g₂)) :
    transformOverMap g₁ g₂ (𝟙 M) = 𝟙 _ :=
  spanTransformMap_id _ _ M

@[simp]
theorem transformOverMap_comp {M N P : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) (w' : N ⟶ P) :
    transformOverMap g₁ g₂ (w ≫ w') = transformOverMap g₁ g₂ w ≫ transformOverMap g₁ g₂ w' :=
  spanTransformMap_comp _ _ w w'

/-- **Definition C.3** (`cmp:def:induced`): a 2-morphism `Φ_M ⇒ Φ_N` is **induced by a morphism
of kernels** if it is `Φ_w` for some `w : M ⟶ N`. -/
def IsInducedByKernelMorphism {M N : D B S hS (pullback g₁ g₂)}
    (α : transformOver g₁ g₂ M ⟶ transformOver g₁ g₂ N) : Prop :=
  ∃ w : M ⟶ N, α = transformOverMap g₁ g₂ w

end Over

/-- `Φ_K = Rq_*(Lp^*(-) ⊗^L K)` commutes with the shifts: the composite of the shift structures of
`Lp^*` (`LP26.pull_commShift`), `- ⊗^L K` (`QuasiPerfectRest.tensorFlipObj_commShift`) and `Rq_*`
(`Mates.push_commShift`). -/
instance spanTransform_commShift {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) : (spanTransform p q K).CommShift ℤ :=
  inferInstanceAs ((pull p ⋙ (tensor W).flip.obj K ⋙ push q).CommShift ℤ)

/-- **Definition C.3** (`cmp:def:induced`), the clause "`Φ_w` is a 2-morphism in `Triang`": for a
span `Y₁ ←p− W −q→ Y₂` and `w : M ⟶ N` in `D(𝒪_W)`, `Φ_w` commutes with the shifts (Mathlib's
`NatTrans.CommShift`, GL26 Definition B.6), `Φ_M`, `Φ_N` carrying `spanTransform_commShift`.
`- ⊗^L w` commutes with the shifts by the two-variable shift structure `commShift₂` of AxiomMath's
derived tensor product (`Functor.CommShift₂.commShift_flip_map`); whiskering by `Lp^*` and `Rq_*`
preserves this. -/
instance spanTransformMap_commShift {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁)
    (q : W ⟶ Y₂) {M N : D B S hS W} (w : M ⟶ N) :
    NatTrans.CommShift (spanTransformMap p q w) ℤ := by
  have : NatTrans.CommShift ((tensor W).flip.map w) ℤ :=
    (smallEtaleDerivedTensorProduct B S hS W).commShift₂.commShift_flip_map w
  exact inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (pull p)
    (Functor.whiskerRight ((tensor W).flip.map w) (push q))) ℤ)

/-- `Φ_K` over `Z` commutes with the shifts (`spanTransform_commShift`). -/
instance transformOver_commShift {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)
    (K : D B S hS (pullback g₁ g₂)) : (transformOver g₁ g₂ K).CommShift ℤ :=
  spanTransform_commShift _ _ K

/-- **Definition C.3** (`cmp:def:induced`): `Φ_w : Φ_M ⇒ Φ_N` is a 2-morphism of `Triang`
(`spanTransformMap_commShift` for the span of `Y₁ ×_Z Y₂`). -/
instance transformOverMap_commShift {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z)
    (g₂ : Y₂ ⟶ Z) {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) :
    NatTrans.CommShift (transformOverMap g₁ g₂ w) ℤ :=
  spanTransformMap_commShift _ _ w

end RelativeFM.Spaces.Kernels
