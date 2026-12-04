/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.BaseChangeMates
import FourierMukai.Prelim.Thickness

/-!
# Invertibility of the `^*`-`_*` base change map under horizontal pasting, objectwise

Guisado Villalgordo–Lank (GL26), §7.2, proof of **Lemma 7.20**
(`lem:characterize_tor-independence`), (1) ⟹ (3): the reduction to affine schemes uses
Lemma 7.17 (`lem:base_change_mates_pasting`, `PullPushData.theta_vert_comp`) to compare the
base change maps `θ` of the squares of a cube.
This file draws the objectwise consequences, for any `PullPushData`:

* `theta_vert_comp_app`: Lemma 7.17 (1) at an object,
  `θ_rect(E) = (pullComp) ∘ L(h')^*θ_r(E) ∘ θ_l(Lg^*E) ∘ (pullComp)`;
* `isIso_theta_vert_comp_app`: `θ_r(E)` and `θ_l(Lg^*E)` invertible ⟹ `θ_rect(E)` invertible;
* `isIso_theta_left_app_of_vert_comp`: `θ_rect(E)` and `θ_r(E)` invertible ⟹ `θ_l(Lg^*E)`
  invertible;
* `theta_horiz_comp`, `theta_horiz_comp_app`, `isIso_theta_horiz_comp`: pasting in the
  `p`-direction (GL26 Remark `rem:hor_pasting_bc2`), `θ_{s ⊞ t} = (Rp'₂_* θ_s) ∘ (θ_t Rp₁_*)`
  up to the composition isomorphisms of `push`;
* `isIso_theta_app_congr`: `θ` at an object only depends on the four morphisms of the square up to
  equality;
* `isIso_theta_left_app_of_two_decompositions`: the cube argument of GL26's proof (the diagram
  `diag:two_rect_factorizations`): a rectangle decomposed in two ways `sl₁ ∘ sr₁`, `sl₂ ∘ sr₂`; if
  `θ_{sr₁}(E)`, `θ_{sl₁}(Lg₁^*E)` and `θ_{sr₂}(E)` are invertible, so is `θ_{sl₂}(Lg₂^*E)`.

Conventions of `FourierMukai/Prelim/BaseChangeMates.lean` (Mathlib's `CommSq.vert_comp` is GL26's
horizontal pasting).  No inputs.
-/

@[expose] public section

namespace RelativeFM.BaseChangeMates.PullPushData

open CategoryTheory Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

section Pasting

variable {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
  {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.17 (1)** (`lem:base_change_mates_pasting`) at an object `E`. -/
theorem theta_vert_comp_app (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) (E : P.obj X) :
    (P.theta (sl.vert_comp sr)).app E =
      (P.pullComp h' h).hom.app ((P.push f).obj E) ≫ (P.pull h').map ((P.theta sr).app E) ≫
        (P.theta sl).app ((P.pull g).obj E) ≫ (P.push f'').map ((P.pullComp g' g).inv.app E) := by
  rw [P.theta_vert_comp sl sr]
  simp

/-- `θ_r(E)` and `θ_l(Lg^*E)` invertible ⟹ `θ_rect(E)` invertible. -/
theorem isIso_theta_vert_comp_app (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) (E : P.obj X)
    (hr : IsIso ((P.theta sr).app E)) (hl : IsIso ((P.theta sl).app ((P.pull g).obj E))) :
    IsIso ((P.theta (sl.vert_comp sr)).app E) := by
  rw [P.theta_vert_comp_app sl sr E]
  infer_instance

/-- `θ_rect(E)` and `θ_r(E)` invertible ⟹ `θ_l(Lg^*E)` invertible. -/
theorem isIso_theta_left_app_of_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    (E : P.obj X) (hrect : IsIso ((P.theta (sl.vert_comp sr)).app E))
    (hr : IsIso ((P.theta sr).app E)) : IsIso ((P.theta sl).app ((P.pull g).obj E)) := by
  rw [P.theta_vert_comp_app sl sr E] at hrect
  have h₁ : IsIso ((P.pull h').map ((P.theta sr).app E) ≫ (P.theta sl).app ((P.pull g).obj E) ≫
      (P.push f'').map ((P.pullComp g' g).inv.app E)) :=
    IsIso.of_isIso_comp_left ((P.pullComp h' h).hom.app ((P.push f).obj E)) _
  have h₂ : IsIso ((P.theta sl).app ((P.pull g).obj E) ≫
      (P.push f'').map ((P.pullComp g' g).inv.app E)) :=
    IsIso.of_isIso_comp_left ((P.pull h').map ((P.theta sr).app E)) _
  exact IsIso.of_isIso_comp_right _ ((P.push f'').map ((P.pullComp g' g).inv.app E))

end Pasting

/-- `θ` at an object depends on the four morphisms of the square only up to equality. -/
theorem isIso_theta_app_congr {X' X Z' Z : S} {p₁ p₂ : X ⟶ Z} {q₁ q₂ : Z' ⟶ Z}
    {p'₁ p'₂ : X' ⟶ Z'} {q'₁ q'₂ : X' ⟶ X} (hp : p₁ = p₂) (hq : q₁ = q₂) (hp' : p'₁ = p'₂)
    (hq' : q'₁ = q'₂) (sq₁ : CommSq p'₁ q'₁ q₁ p₁) (sq₂ : CommSq p'₂ q'₂ q₂ p₂) (E : P.obj X) :
    IsIso ((P.theta sq₁).app E) ↔ IsIso ((P.theta sq₂).app E) := by
  subst hp hq hp' hq'
  rfl

/-- **The cube argument** of GL26's proof of Lemma 7.20 (diagram `diag:two_rect_factorizations`):
a rectangle with outer edges `f'' : X'' ⟶ Y''`, `f : X ⟶ Y` decomposed in two ways,
`sl₁ ∘ sr₁` (through `X₁'`, `Y₁'`) and `sl₂ ∘ sr₂` (through `X₂'`, `Y₂'`), with the same composite
edges.  If `θ_{sr₁}(E)`, `θ_{sl₁}(Lg₁^*E)` and `θ_{sr₂}(E)` are invertible, so is
`θ_{sl₂}(Lg₂^*E)`.  (In GL26's proof `sr₁` is the given square, `sl₁` and `sr₂` are étale base
changes, Lemma 7.19, and `sl₂` is the base-changed square.) -/
theorem isIso_theta_left_app_of_two_decompositions {X'' X₁' X₂' X Y'' Y₁' Y₂' Y : S}
    {g₁' : X'' ⟶ X₁'} {g₁ : X₁' ⟶ X} {h₁' : Y'' ⟶ Y₁'} {h₁ : Y₁' ⟶ Y}
    {g₂' : X'' ⟶ X₂'} {g₂ : X₂' ⟶ X} {h₂' : Y'' ⟶ Y₂'} {h₂ : Y₂' ⟶ Y}
    {f'' : X'' ⟶ Y''} {f₁' : X₁' ⟶ Y₁'} {f₂' : X₂' ⟶ Y₂'} {f : X ⟶ Y}
    (sl₁ : CommSq f'' g₁' h₁' f₁') (sr₁ : CommSq f₁' g₁ h₁ f)
    (sl₂ : CommSq f'' g₂' h₂' f₂') (sr₂ : CommSq f₂' g₂ h₂ f)
    (hg : g₁' ≫ g₁ = g₂' ≫ g₂) (hh : h₁' ≫ h₁ = h₂' ≫ h₂) (E : P.obj X)
    (hr₁ : IsIso ((P.theta sr₁).app E)) (hl₁ : IsIso ((P.theta sl₁).app ((P.pull g₁).obj E)))
    (hr₂ : IsIso ((P.theta sr₂).app E)) :
    IsIso ((P.theta sl₂).app ((P.pull g₂).obj E)) := by
  have h₁ := P.isIso_theta_vert_comp_app sl₁ sr₁ E hr₁ hl₁
  have h₂ : IsIso ((P.theta (sl₂.vert_comp sr₂)).app E) :=
    (P.isIso_theta_app_congr rfl hh rfl hg (sl₁.vert_comp sr₁) (sl₂.vert_comp sr₂) E).1 h₁
  exact P.isIso_theta_left_app_of_vert_comp sl₂ sr₂ E h₂ hr₂

/-! ### Pasting in the `p`-direction (GL26 Remark `rem:hor_pasting_bc2`) -/

section PushPasting

-- `pushComp'`, `pushComp'_assoc_app` and `rho_hom_app` (the associativity of the
-- pseudofunctoriality isomorphisms of `R(-)_*` along chosen composites) are in
-- `FourierMukai/Prelim/BaseChangeMates.lean`.

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : S} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁} {q₁ : Z₁' ⟶ Z₁}
  {p₁ : X₁ ⟶ Z₁} {p'₂ : Z₁' ⟶ Z₂'} {q₂ : Z₂' ⟶ Z₂} {p₂ : Z₁ ⟶ Z₂}

/-- `ρ` of a composite in the `p`-direction is the pasting of the `ρ`s of the two squares. -/
lemma rho_horiz_comp_app (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂) (x : P.obj X₁') :
    (P.rho (s.horiz_comp t)).hom.app x =
      (P.pushComp p₁ p₂).hom.app ((P.push q'₁).obj x) ≫
        (P.push p₂).map ((P.rho s).hom.app x) ≫ (P.rho t).hom.app ((P.push p'₁).obj x) ≫
          (P.push q₂).map ((P.pushComp p'₁ p'₂).inv.app x) := by
  have hD₁ : (q'₁ ≫ p₁) ≫ p₂ = q'₁ ≫ p₁ ≫ p₂ := Category.assoc _ _ _
  have hD₂ : p'₁ ≫ q₁ ≫ p₂ = q'₁ ≫ p₁ ≫ p₂ := by
    rw [← Category.assoc, s.w, Category.assoc]
  have hD₃ : (p'₁ ≫ p'₂) ≫ q₂ = q'₁ ≫ p₁ ≫ p₂ := by
    rw [Category.assoc, t.w, hD₂]
  rw [P.rho_hom_app (s.horiz_comp t) (q'₁ ≫ p₁ ≫ p₂) rfl hD₃,
    P.rho_hom_app s (q'₁ ≫ p₁) rfl s.w, P.rho_hom_app t (q₁ ≫ p₂) rfl t.w]
  have A1 := P.pushComp'_assoc_app q'₁ p₁ p₂ (q'₁ ≫ p₁) (p₁ ≫ p₂) (q'₁ ≫ p₁ ≫ p₂) rfl rfl
    hD₁ rfl x
  have A2 := P.pushComp'_assoc_app p'₁ q₁ p₂ (q'₁ ≫ p₁) (q₁ ≫ p₂) (q'₁ ≫ p₁ ≫ p₂) s.w rfl
    hD₁ hD₂ x
  have A3 := P.pushComp'_assoc_app p'₁ p'₂ q₂ (p'₁ ≫ p'₂) (q₁ ≫ p₂) (q'₁ ≫ p₁ ≫ p₂) rfl t.w
    hD₃ hD₂ x
  simp only [pushComp'_rfl] at A1 A2 A3 ⊢
  have A1' : (P.pushComp p₁ p₂).hom.app ((P.push q'₁).obj x) =
      (P.pushComp q'₁ (p₁ ≫ p₂)).inv.app x ≫ (P.pushComp' (q'₁ ≫ p₁) p₂ _ hD₁).hom.app x ≫
        (P.push p₂).map ((P.pushComp q'₁ p₁).hom.app x) := by
    rw [A1, Iso.inv_hom_id_app_assoc]
  have A3' : (P.pushComp' p'₁ (q₁ ≫ p₂) _ hD₂).hom.app x ≫
      (P.pushComp' p'₂ q₂ (q₁ ≫ p₂) t.w).hom.app ((P.push p'₁).obj x) ≫
        (P.push q₂).map ((P.pushComp p'₁ p'₂).inv.app x) =
      (P.pushComp' (p'₁ ≫ p'₂) q₂ _ hD₃).hom.app x := by
    rw [← reassoc_of% A3, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [A1']
  simp only [Category.assoc, Functor.map_comp]
  rw [← Functor.map_comp_assoc (P.push p₂) ((P.pushComp q'₁ p₁).hom.app x),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% A2,
    Iso.hom_inv_id_app_assoc, A3']

/-- **Pasting of `θ` in the `p`-direction** (GL26 Remark `rem:hor_pasting_bc2`, the vertical
analogue of Lemma 7.17): for squares `s` (`X₁' ⟶ X₁` over `Z₁' ⟶ Z₁`) and `t` (`Z₁' ⟶ Z₁` over
`Z₂' ⟶ Z₂`) composed along `p₁ ≫ p₂` and `p'₁ ≫ p'₂`, under `R(p₁ ≫ p₂)_* ≅ Rp₂_* Rp₁_*` and
`R(p'₁ ≫ p'₂)_* ≅ Rp'₂_* Rp'₁_*` the base change map of the composite is
`(Rp'₂_* θ_s) ∘ (θ_t Rp₁_*)`.  Proof: description 7.13(1) (left mates of `ρ`), Mathlib's
`mateEquiv_vcomp`, naturality of mates (`mateEquiv_whisker`) and `rho_horiz_comp_app`. -/
theorem theta_horiz_comp (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂) :
    P.theta (s.horiz_comp t) =
      whiskerRight (P.pushComp p₁ p₂).hom (P.pull q₂) ≫ (TwoSquare.hComp (P.theta s) (P.theta t)) ≫
        whiskerLeft (P.pull q'₁) (P.pushComp p'₁ p'₂).inv := by
  rw [← P.thetaLeftMate_eq_theta (s.horiz_comp t)]
  unfold thetaLeftMate
  apply (mateEquiv (P.adj q'₁) (P.adj q₂)).injective
  rw [Equiv.apply_symm_apply, mateEquiv_whisker, mateEquiv_vcomp (adj₂ := P.adj q₁),
    ← P.thetaLeftMate_eq_theta s, ← P.thetaLeftMate_eq_theta t]
  unfold thetaLeftMate
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext x
  rw [P.rho_horiz_comp_app s t x]
  simp

/-- `θ` of a composite in the `p`-direction at an object. -/
theorem theta_horiz_comp_app (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    (E : P.obj X₁) :
    (P.theta (s.horiz_comp t)).app E =
      (P.pull q₂).map ((P.pushComp p₁ p₂).hom.app E) ≫ (P.theta t).app ((P.push p₁).obj E) ≫
        (P.push p'₂).map ((P.theta s).app E) ≫
          (P.pushComp p'₁ p'₂).inv.app ((P.pull q'₁).obj E) := by
  rw [P.theta_horiz_comp s t]
  simp

/-- `θ_s` and `θ_t` invertible ⟹ `θ` of the composite in the `p`-direction invertible. -/
theorem isIso_theta_horiz_comp (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    [IsIso (P.theta s)] [IsIso (P.theta t)] : IsIso (P.theta (s.horiz_comp t)) := by
  have : ∀ E, IsIso ((P.theta (s.horiz_comp t)).app E) := fun E => by
    rw [P.theta_horiz_comp_app s t E]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end PushPasting

/-! ### Detecting invertibility on retracts of a family of objects -/

/-- **GL26 Lemma 2.3 (3)**, in the form used in the proof of Lemma 7.20: a natural transformation
`η` between functors out of `P.obj X` is invertible if it is invertible at every `Lk^*E`, `E` in
`P.obj Y`, and every object is a retract of some `Lk^*E` (Lank 2026c, Prop 1.4, for `k` separated
étale). -/
theorem isIso_of_isIso_app_pull_of_retract {X Y : S} (k : X ⟶ Y) {D : Type*} [Category D]
    {F G : P.obj X ⥤ D} (η : F ⟶ G) (hη : ∀ E : P.obj Y, IsIso (η.app ((P.pull k).obj E)))
    (hr : ∀ F' : P.obj X, ∃ E : P.obj Y, Nonempty (Retract F' ((P.pull k).obj E))) :
    IsIso η := by
  have : ∀ F', IsIso (η.app F') := fun F' => by
    obtain ⟨E, ⟨r⟩⟩ := hr F'
    have := hη E
    exact RelativeFM.isIso_app_of_retract η r
  exact NatIso.isIso_of_isIso_app _

end RelativeFM.BaseChangeMates.PullPushData
