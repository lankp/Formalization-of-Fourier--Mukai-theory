/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.IntegralTransform
import Spaces.BaseChange.PullPush
import Spaces.Mates.MonoidalPull
import Spaces.RelPerfect.Bounded
import Spaces.Supported.Detecting
import Spaces.PerfectLocality.Inputs
import Spaces.Openness.Restriction

/-!
# Derived pullback along an isomorphism; integral transforms of isomorphic spans

Used in GL26 §12 (`sec:loci`), over algebraic spaces ("pseudofunctoriality identifies the fibre
kernels").

* `pullEquivalence e`: for an isomorphism `e : X ≅ Y` of algebraic spaces, `Le^* : D(Y) ⥤ D(X)`
  is an equivalence with inverse `L(e⁻¹)^*` (Stacks 0D6D: the composition and unit isomorphisms
  of `L(-)^*`).  `pushIsoPull e : Re_* ≅ L(e⁻¹)^*` (uniqueness of right adjoints).
* `dqc_pull_iso_iff`, `dbCoh_pull_iso_iff`: `Le^*` preserves and reflects `D_qc` and `D^b_coh`.
* `fFOrEquivOn_spanTransform_iff`: consequently "fully faithful (an equivalence) on `D_qc`, on
  `D^b_coh`" is invariant under isomorphisms of spans.
* `spanTransformIso`: for spans `A₁ ⟵ W ⟶ A₂`, `A₁' ⟵ W' ⟶ A₂'`, isomorphisms `φ_i : A_i' ≅ A_i`,
  `ψ : W' ≅ W` commuting with the legs, and kernels `K' ≅ Lψ^*K`, the integral transforms satisfy
  `Φ'_{K'} ≅ L(φ₁⁻¹)^* ⋙ Φ_K ⋙ Lφ₂^*`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Pullback along an isomorphism -/

section Iso

variable {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y)

/-- **`Le^*` is an equivalence for an isomorphism `e`**, with inverse `L(e⁻¹)^*` (Stacks 0D6D). -/
def pullEquivalence : D B S hS Y ≌ D B S hS X :=
  CategoryTheory.Equivalence.mk (pull e.hom) (pull e.inv)
    (((BaseChange.pullPseudofunctor B S hS).pullId Y).symm ≪≫
      eqToIso (congrArg (fun f => pull f) e.inv_hom_id.symm) ≪≫
        BaseChange.pullComp B S hS e.inv e.hom)
    ((BaseChange.pullComp B S hS e.hom e.inv).symm ≪≫
      eqToIso (congrArg (fun f => pull f) e.hom_inv_id) ≪≫
        (BaseChange.pullPseudofunctor B S hS).pullId X)

instance : (pull e.hom).IsEquivalence := (pullEquivalence e).isEquivalence_functor

instance : (pull e.inv).IsEquivalence := (pullEquivalence e).isEquivalence_inverse

/-- `Re_* ≅ L(e⁻¹)^*` for an isomorphism `e` (both are right adjoint to `Le^*`). -/
def pushIsoPull : push e.hom ≅ pull e.inv :=
  (pullPushAdj e.hom).rightAdjointUniq (pullEquivalence e).toAdjunction

/-- `L(e⁻¹)^* Le^* E ≅ E`. -/
def pullInvPullIso (E : D B S hS Y) : (pull e.inv).obj ((pull e.hom).obj E) ≅ E :=
  ((pullEquivalence e).unitIso.app E).symm

/-- `Le^* L(e⁻¹)^* E ≅ E`. -/
def pullPullInvIso (E : D B S hS X) : (pull e.hom).obj ((pull e.inv).obj E) ≅ E :=
  (pullEquivalence e).counitIso.app E

/-- An isomorphism of algebraic spaces is flat. -/
theorem isFlatHom_of_iso : IsFlatHom e.hom :=
  have : IsIso e.hom.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map e.hom))
  isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS e.hom.hom)

/-- An isomorphism of algebraic spaces is surjective on points. -/
theorem isSurjective_of_iso : IsSurjective B S hS e.hom.hom := by
  change Function.Surjective (pointsMap B S hS X.1 e.hom.hom)
  intro a
  refine ⟨pointsMap B S hS Y.1 e.inv.hom a, ?_⟩
  have h := congrArg (fun m : Y.1 ⟶ Y.1 => pointsMap B S hS Y.1 m a)
    (congrArg (fun m : Y ⟶ Y => m.hom) e.inv_hom_id)
  simpa only [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp, Function.comp_apply,
    ObjectProperty.FullSubcategory.id_hom, pointsMap_id, id] using h

/-- `Le^*` preserves and reflects `D_qc` (Stacks 08F4). -/
theorem dqc_pull_iso_iff (h08F4 : Tag08F4Input B S hS) (E : D B S hS Y) :
    Dqc X ((pull e.hom).obj E) ↔ Dqc Y E :=
  have : (Dqc Y).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y
  ⟨fun h => (Dqc Y).prop_of_iso (pullInvPullIso e E) (h08F4 e.inv _ h), h08F4 e.hom E⟩

/-- `Le^*` preserves `D^b_coh` (it is flat; Stacks 08H4). -/
theorem dbCoh_pull_iso (h08F4 : Tag08F4Input B S hS)
    (hex : Conservative.FlatPullbackExactInput B S hS)
    (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS) {E : D B S hS Y}
    (h : DbCoh Y E) : DbCoh X ((pull e.hom).obj E) :=
  ⟨RelPerfect.dbqc_pull_of_isFlat h08F4 hex e.hom (isFlatHom_of_iso e) h.1, h08H4 e.hom E h.2⟩

end Iso

/-! ### Integral transforms of isomorphic spans -/

section Span

variable {A₁ A₂ W A₁' A₂' W' : AlgebraicSpaces B S hS}

/-- `Lψ^*(-) ⊗^L K' ≅ Lψ^*(- ⊗^L K)`, naturally, for `K' ≅ Lψ^*K` (Stacks 07A4). -/
def pullTensorFlipIso (ψ : W' ⟶ W) (K : D B S hS W) (K' : D B S hS W')
    (κ : K' ≅ (pull ψ).obj K) :
    pull ψ ⋙ (tensor W').flip.obj K' ≅ (tensor W).flip.obj K ⋙ pull ψ :=
  NatIso.ofComponents
    (fun M => ((tensor W').obj ((pull ψ).obj M)).mapIso κ ≪≫
      (RelPerfect.pullTensorIso ψ M K).symm)
    (fun {M M'} f => by
      simp only [Functor.comp_map, Functor.flip_obj_map, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, Category.assoc]
      rw [← Category.assoc, ← NatTrans.naturality, Category.assoc]
      congr 1
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact Mates.pullTensorIso_naturality_left ψ f K)

/-- **Integral transforms of isomorphic spans are conjugate**: for spans `p : W ⟶ A₁`,
`q : W ⟶ A₂` and `p' : W' ⟶ A₁'`, `q' : W' ⟶ A₂'`, isomorphisms `φ_i : A_i' ≅ A_i`, `ψ : W' ≅ W`
with `p' ≫ φ₁ = ψ ≫ p`, `q' ≫ φ₂ = ψ ≫ q`, and kernels `K' ≅ Lψ^*K`,
`Rq'_*(Lp'^*(-) ⊗^L K') ≅ Lφ₂^* Rq_*(Lp^* L(φ₁⁻¹)^*(-) ⊗^L K)`. -/
def spanTransformIso (p : W ⟶ A₁) (q : W ⟶ A₂) (K : D B S hS W) (p' : W' ⟶ A₁')
    (q' : W' ⟶ A₂') (K' : D B S hS W') (φ₁ : A₁' ≅ A₁) (φ₂ : A₂' ≅ A₂) (ψ : W' ≅ W)
    (hp : p' ≫ φ₁.hom = ψ.hom ≫ p) (hq : q' ≫ φ₂.hom = ψ.hom ≫ q)
    (κ : K' ≅ (pull ψ.hom).obj K) :
    spanTransform p' q' K' ≅ pull φ₁.inv ⋙ spanTransform p q K ⋙ pull φ₂.hom := by
  have hp' : p' = (ψ.hom ≫ p) ≫ φ₁.inv := by
    rw [← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hq' : q' = (ψ.hom ≫ q) ≫ φ₂.inv := by
    rw [← hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- `Lp'^* ≅ L(φ₁⁻¹)^* ⋙ Lp^* ⋙ Lψ^*`
  let s₁ : pull p' ≅ pull φ₁.inv ⋙ pull p ⋙ pull ψ.hom :=
    eqToIso (congrArg (fun f => pull f) hp') ≪≫
      BaseChange.pullComp B S hS (ψ.hom ≫ p) φ₁.inv ≪≫
        isoWhiskerLeft (pull φ₁.inv) (BaseChange.pullComp B S hS ψ.hom p)
  -- `Rq'_* ≅ Rψ_* ⋙ Rq_* ⋙ R(φ₂⁻¹)_*`
  let s₂ : push q' ≅ (push ψ.hom ⋙ push q) ⋙ push φ₂.inv :=
    eqToIso (congrArg (fun f => push f) hq') ≪≫
      (BaseChange.pullPushData B S hS).pushComp (ψ.hom ≫ q) φ₂.inv ≪≫
        isoWhiskerRight ((BaseChange.pullPushData B S hS).pushComp ψ.hom q) (push φ₂.inv)
  -- `Lψ^* ⋙ Rψ_* ≅ 𝟭`
  let u : pull ψ.hom ⋙ push ψ.hom ≅ 𝟭 (D B S hS W) :=
    isoWhiskerLeft (pull ψ.hom) (pushIsoPull ψ) ≪≫ (pullEquivalence ψ).unitIso.symm
  -- `Lψ^* ⋙ Rq'_* ≅ Rq_* ⋙ Lφ₂^*`
  let s₃ : pull ψ.hom ⋙ push q' ≅ push q ⋙ pull φ₂.hom :=
    isoWhiskerLeft (pull ψ.hom) s₂ ≪≫
      (Iso.refl _ : pull ψ.hom ⋙ (push ψ.hom ⋙ push q) ⋙ push φ₂.inv ≅
        (pull ψ.hom ⋙ push ψ.hom) ⋙ push q ⋙ push φ₂.inv) ≪≫
      isoWhiskerRight u (push q ⋙ push φ₂.inv) ≪≫ Functor.leftUnitor _ ≪≫
      isoWhiskerLeft (push q) (pushIsoPull φ₂.symm)
  exact
    (isoWhiskerRight s₁ ((tensor W').flip.obj K' ⋙ push q') :
      pull p' ⋙ (tensor W').flip.obj K' ⋙ push q' ≅
        (pull φ₁.inv ⋙ pull p ⋙ pull ψ.hom) ⋙ (tensor W').flip.obj K' ⋙ push q') ≪≫
    (isoWhiskerLeft (pull φ₁.inv ⋙ pull p)
        (isoWhiskerRight (pullTensorFlipIso ψ.hom K K' κ) (push q')) :
      (pull φ₁.inv ⋙ pull p) ⋙ (pull ψ.hom ⋙ (tensor W').flip.obj K') ⋙ push q' ≅
        (pull φ₁.inv ⋙ pull p) ⋙ ((tensor W).flip.obj K ⋙ pull ψ.hom) ⋙ push q') ≪≫
    (isoWhiskerLeft (pull φ₁.inv ⋙ pull p ⋙ (tensor W).flip.obj K) s₃ :
      (pull φ₁.inv ⋙ pull p ⋙ (tensor W).flip.obj K) ⋙ pull ψ.hom ⋙ push q' ≅
        (pull φ₁.inv ⋙ pull p ⋙ (tensor W).flip.obj K) ⋙ push q ⋙ pull φ₂.hom)

/-- **"Fully faithful (an equivalence) on a subcategory" is invariant under isomorphisms of
spans**: in the situation of `spanTransformIso`, for a family `P` of full subcategories of the
`D(𝒪_X)` stable under isomorphisms and under `Le^*` for isomorphisms `e` (e.g. `D_qc`, `D^b_coh`),
if `Φ_K` restricts to a fully faithful functor (resp. an equivalence) `P(A₁) → P(A₂)`, then
`Φ'_{K'}` restricts to one `P(A₁') → P(A₂')`. -/
theorem fFOrEquivOn_spanTransform_of_iso (equiv : Bool)
    (P : ∀ X : AlgebraicSpaces B S hS, ObjectProperty (D B S hS X))
    (hPiso : ∀ X, (P X).IsClosedUnderIsomorphisms)
    (hP : ∀ {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y) (E : D B S hS Y), P Y E →
      P X ((pull e.hom).obj E))
    (p : W ⟶ A₁) (q : W ⟶ A₂) (K : D B S hS W) (p' : W' ⟶ A₁') (q' : W' ⟶ A₂')
    (K' : D B S hS W') (φ₁ : A₁' ≅ A₁) (φ₂ : A₂' ≅ A₂) (ψ : W' ≅ W)
    (hp : p' ≫ φ₁.hom = ψ.hom ≫ p) (hq : q' ≫ φ₂.hom = ψ.hom ≫ q)
    (κ : K' ≅ (pull ψ.hom).obj K)
    (h : FFOrEquivOn equiv (P A₁) (P A₂) (spanTransform p q K)) :
    FFOrEquivOn equiv (P A₁') (P A₂') (spanTransform p' q' K') := by
  have := hPiso A₂'
  exact fFOrEquivOn_conj equiv (pull φ₁.inv) (pull φ₂.hom)
    (spanTransformIso p q K p' q' K' φ₁ φ₂ ψ hp hq κ) (fun X hX => hP φ₁.symm X hX)
    (fun X hX => ⟨_, hP φ₁ X hX, ⟨(pullInvPullIso φ₁ X).symm⟩⟩) (fun Y hY => hP φ₂ Y hY)
    (fun Y' hY' => ⟨_, hP φ₂.symm Y' hY', ⟨(pullPullInvIso φ₂ Y').symm⟩⟩) h

/-- **Invariance under isomorphisms of spans**, both directions
(`fFOrEquivOn_spanTransform_of_iso` for the span isomorphism and its inverse). -/
theorem fFOrEquivOn_spanTransform_iff (equiv : Bool)
    (P : ∀ X : AlgebraicSpaces B S hS, ObjectProperty (D B S hS X))
    (hPiso : ∀ X, (P X).IsClosedUnderIsomorphisms)
    (hP : ∀ {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y) (E : D B S hS Y), P Y E →
      P X ((pull e.hom).obj E))
    (p : W ⟶ A₁) (q : W ⟶ A₂) (K : D B S hS W) (p' : W' ⟶ A₁') (q' : W' ⟶ A₂')
    (K' : D B S hS W') (φ₁ : A₁' ≅ A₁) (φ₂ : A₂' ≅ A₂) (ψ : W' ≅ W)
    (hp : p' ≫ φ₁.hom = ψ.hom ≫ p) (hq : q' ≫ φ₂.hom = ψ.hom ≫ q)
    (κ : K' ≅ (pull ψ.hom).obj K) :
    FFOrEquivOn equiv (P A₁') (P A₂') (spanTransform p' q' K') ↔
      FFOrEquivOn equiv (P A₁) (P A₂) (spanTransform p q K) :=
  ⟨fFOrEquivOn_spanTransform_of_iso equiv P hPiso hP p' q' K' p q K φ₁.symm φ₂.symm ψ.symm
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hp,
        Iso.inv_hom_id_assoc])
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hq,
        Iso.inv_hom_id_assoc])
      ((pullInvPullIso ψ K).symm ≪≫ (pull ψ.inv).mapIso κ.symm),
    fFOrEquivOn_spanTransform_of_iso equiv P hPiso hP p q K p' q' K' φ₁ φ₂ ψ hp hq κ⟩

end Span

end RelativeFM.Spaces.Openness
