/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.MatesCalculus
import Mathlib.CategoryTheory.CommSq

/-!
# Base-change morphisms as mates (GL26 §7.2)

E. Guisado Villalgordo and P. Lank, *Relative Fourier--Mukai theory for algebraic spaces* (GL26),
§7.2, in abstract form.

## Main definitions
`PullPushData S`: a category of spaces `S`, a category `obj X` for every space, a contravariant
pseudofunctor `pull` (`L(-)^*`) and a covariant pseudofunctor `push` (`R(-)_*`) given by values,
composition and unit isomorphisms with the pseudofunctor axioms, adjunctions `Lf^* ⊣ Rf_*`, and
the conjugacy of the structure isomorphisms of `pull` and `push` (Lipman (3.6.2); in GL26 this is
Lemma 2.13, `lem:spacey_Lipman_Hashimoto`).  A commutative square of GL26 (diagram
`diag:abstract_base_change`: `p : X ⟶ Z`, `q : Z' ⟶ Z`, `p' : X' ⟶ Z'`, `q' : X' ⟶ X`,
`p ∘ q' = q ∘ p'`) is Mathlib's `CommSq p' q' q p`, i.e. `p' ≫ q = q' ≫ p`.

## Main results
* **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`): `conjugateEquiv_lam`, the
isomorphisms
  `λ_□` (`lam`) and `ρ_□` (`rho`) are conjugate.
* **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`): `theta` (right mate of `λ_□`),
  `thetaLeftMate` (left mate of `ρ_□`), and `thetaLeftMate_eq_theta`: they agree.
* **Definition 7.14** (`def:lower_star_upper_cross_bc`): `xi`, the right conjugate of `θ_□` for
  given right adjoints `Rp_* ⊣ p^×`, `Rp'_* ⊣ (p')^×`; `isIso_xi`, `isIso_theta_of_isIso_xi`.
* **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`): `beta` (right mate of `θ_□⁻¹`),
  `betaLeftMate` (left mate of `ξ_□⁻¹`), and `betaLeftMate_eq_beta`: they agree.
* **Lemma 7.17** (`lem:base_change_mates_pasting`): `theta_vert_comp` (item (1), the `^*`-`_*`
  maps, by description (1) of 7.13 and the associativity of `push`, as in the paper) and
  `xi_vert_comp` (item (2), the `_*`-`^×` maps): compatibility with horizontal pasting.
* Lemma 7.11(1), inverse formula: `RelativeFM.conjugateEquiv_inv_eq_inv`
  (`Prelim/MatesCalculus.lean`).

Non-vacuity: `constPullPushData S C` (every space ↦ a fixed category `C`, `pull = push = 𝟭`,
identity adjunctions) satisfies all axioms, for an arbitrary `S`, and has invertible `θ_□` for every
square (`constPullPushData_isIso_theta`); `Adjunction.id` supplies the right adjoints `f^×`.

Nothing is assumed: everything is proved from Mathlib and `Prelim/Mates.lean`,
`Prelim/MatesCalculus.lean`.

## Implementation notes
* Abstract setting: the derived categories, the functors and Lemma 2.13 are replaced by the data
  and the axiom `conj_comp` of `PullPushData`; the results are the categorical content of §7.2.
  Mathlib's `Pseudofunctor (LocallyDiscrete S) Cat` is not used (see `PullPushData`).
* The right adjoints `f^×` exist only for some `f` in the paper (proper ones); here they are
  arguments of `xi`, `beta` and `xi_vert_comp` rather than part of `PullPushData`.
* Mathlib composes functors diagrammatically and writes the associators of `Cat` explicitly: the
  paper's `L(p')^*Lq^*` is `pull q ⋙ pull p'`, etc.  "Under the canonical pseudofunctorial
  identifications" in 7.17 is made explicit by whiskering with `pullComp`/`pushComp`.
* Lemma 7.8 (`lem:mates_double_cat_iso`, `FourierMukai/Prelim/MatesDouble.lean`) is stated for a
  strict 2-category with objects in one universe; for the functors of a `PullPushData`, between
  categories in arbitrary universes, its content (the right mate of a pasting is the pasting of
  the right mates) is Mathlib's `mateEquiv_hcomp`, `mateEquiv_vcomp`,
  `conjugateEquiv_mateEquiv_vcomp` and `mateEquiv_conjugateEquiv_vcomp`, which the proofs of
  Lemma 7.17 use.
-/

@[expose] public section

namespace RelativeFM

namespace BaseChangeMates

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

/-- Naturality of the right mate in the two vertical functors: whiskering the left 2-cell by
`a : G' ⟶ G` on top and `b : H ⟶ H'` at the bottom whiskers its right mate by `a` and `b`.
(A special case of Mathlib's `mateEquiv_vcomp` with identity adjunctions; proved directly from the
componentwise formula `mate_app` of `Prelim/Mates.lean`.) -/
lemma mateEquiv_whisker {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
    {G G' : A ⥤ C} {H H' : B ⥤ D}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (a : G' ⟶ G) (α : G ⋙ L₂ ⟶ L₁ ⋙ H) (b : H ⟶ H') :
    (mateEquiv adj₁ adj₂ (whiskerRight a L₂ ≫ α ≫ whiskerLeft L₁ b) : R₁ ⋙ G' ⟶ H' ⋙ R₂) =
      whiskerLeft R₁ a ≫ (mateEquiv adj₁ adj₂ α : R₁ ⋙ G ⟶ H ⋙ R₂) ≫ whiskerRight b R₂ := by
  change mate adj₁ adj₂ _ = whiskerLeft R₁ a ≫ mate adj₁ adj₂ α ≫ whiskerRight b R₂
  ext d
  simp only [mate_app, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Functor.map_comp, Category.assoc, Functor.comp_obj]
  rw [← adj₂.unit_naturality_assoc]
  congr 3
  simp only [← Functor.map_comp]
  congr 1
  exact (b.naturality _).symm

/-- The conjugate of the inverse associator is the inverse associator; the companion of
Mathlib's `conjugateEquiv_associator_hom`, from which it is deduced. -/
lemma conjugateEquiv_associator_inv {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
    {L₀₁ : A ⥤ B} {R₁₀ : B ⥤ A} {L₁₂ : B ⥤ C} {R₂₁ : C ⥤ B}
    {L₂₃ : C ⥤ D} {R₃₂ : D ⥤ C} (adj₀₁ : L₀₁ ⊣ R₁₀) (adj₁₂ : L₁₂ ⊣ R₂₁)
    (adj₂₃ : L₂₃ ⊣ R₃₂) :
    conjugateEquiv ((adj₀₁.comp adj₁₂).comp adj₂₃) (adj₀₁.comp (adj₁₂.comp adj₂₃))
      (Functor.associator _ _ _).inv = (Functor.associator _ _ _).inv := by
  have h := conjugateEquiv_comm (adj₀₁.comp (adj₁₂.comp adj₂₃)) ((adj₀₁.comp adj₁₂).comp adj₂₃)
    (α := (Functor.associator L₀₁ L₁₂ L₂₃).hom) (β := (Functor.associator L₀₁ L₁₂ L₂₃).inv)
    (by simp)
  rw [conjugateEquiv_associator_hom] at h
  rw [← cancel_epi (Functor.associator _ _ _).hom, h]
  simp

set_option linter.checkUnivs false in
/-- **Abstract setting of GL26 §7.2.**  A category of spaces `S`; for each `X : S` a category
`obj X` (in the paper `D_qc(X)`); a contravariant pseudofunctor `pull` (`L(-)^*`) and a covariant
pseudofunctor `push` (`R(-)_*`), each given by its values, composition isomorphisms
`pullComp f g : L(f ≫ g)^* ≅ Lf^* ∘ Lg^*` (Mathlib: `pull g ⋙ pull f`), `pushComp f g :
R(f ≫ g)_* ≅ Rg_* ∘ Rf_*` (Mathlib: `push f ⋙ push g`) and unit isomorphisms, subject to the
associativity and unitality axioms of a pseudofunctor (with the associators and unitors of `Cat`
written out); adjunctions `adj f : Lf^* ⊣ Rf_*`; and the compatibility `conj_comp`, `conj_id`
that the structure isomorphisms of `pull` and `push` are conjugate (Lipman (3.6.2); in GL26 this is
supplied by Lemma 2.13, `lem:spacey_Lipman_Hashimoto`).

Mathlib's `Pseudofunctor (LocallyDiscrete S) Cat` is not used because the morphisms and
2-morphisms of Mathlib's `Cat` are wrapped in structures (`Cat.Hom`, `Cat.Hom₂`), which would
put a coercion between every statement here and the functors it is applied to. -/
structure PullPushData (S : Type u) [Category.{v} S] where
  /-- The category attached to a space (in GL26, `D_qc(X)`). -/
  obj : S → Type u₁
  /-- The categories `obj X`. -/
  [cat : ∀ X, Category.{v₁} (obj X)]
  /-- Derived pullback `Lf^*`. -/
  pull {X Y : S} (f : X ⟶ Y) : obj Y ⥤ obj X
  /-- Derived pushforward `Rf_*`. -/
  push {X Y : S} (f : X ⟶ Y) : obj X ⥤ obj Y
  /-- `Lf^* ⊣ Rf_*`. -/
  adj {X Y : S} (f : X ⟶ Y) : pull f ⊣ push f
  /-- Unit isomorphism `L(id)^* ≅ id`. -/
  pullId (X : S) : pull (𝟙 X) ≅ 𝟭 (obj X)
  /-- Composition isomorphism `L(f ≫ g)^* ≅ Lf^* Lg^*`. -/
  pullComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) ≅ pull g ⋙ pull f
  /-- Unit isomorphism `R(id)_* ≅ id`. -/
  pushId (X : S) : push (𝟙 X) ≅ 𝟭 (obj X)
  /-- Composition isomorphism `R(f ≫ g)_* ≅ Rg_* Rf_*`. -/
  pushComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) ≅ push f ⋙ push g
  /-- Associativity of the composition isomorphisms of `pull`. -/
  pull_assoc {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (pullComp (a ≫ b) c).hom ≫ whiskerLeft (pull c) (pullComp a b).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pullComp a (b ≫ c)).hom ≫
        whiskerRight (pullComp b c).hom (pull a) ≫
          (Functor.associator (pull c) (pull b) (pull a)).hom
  /-- Left unitality of `pull`. -/
  pull_id_comp {X Y : S} (f : X ⟶ Y) :
    (pullComp (𝟙 X) f).hom ≫ whiskerLeft (pull f) (pullId X).hom =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (pull f)).inv
  /-- Right unitality of `pull`. -/
  pull_comp_id {X Y : S} (f : X ⟶ Y) :
    (pullComp f (𝟙 Y)).hom ≫ whiskerRight (pullId Y).hom (pull f) =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (pull f)).inv
  /-- Associativity of the composition isomorphisms of `push` (Lipman (3.6.5.1)). -/
  push_assoc {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (pushComp (a ≫ b) c).hom ≫ whiskerRight (pushComp a b).hom (push c) ≫
        (Functor.associator (push a) (push b) (push c)).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pushComp a (b ≫ c)).hom ≫
        whiskerLeft (push a) (pushComp b c).hom
  /-- Left unitality of `push`. -/
  push_id_comp {X Y : S} (f : X ⟶ Y) :
    (pushComp (𝟙 X) f).hom ≫ whiskerRight (pushId X).hom (push f) =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (push f)).inv
  /-- Right unitality of `push`. -/
  push_comp_id {X Y : S} (f : X ⟶ Y) :
    (pushComp f (𝟙 Y)).hom ≫ whiskerLeft (push f) (pushId Y).hom =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (push f)).inv
  /-- The composition isomorphisms of `pull` and `push` are conjugate (Lipman (3.6.2), GL26
  Lemma 2.13 `lem:spacey_Lipman_Hashimoto`): `pullComp f g` is conjugate to `(pushComp f g)⁻¹`
  with respect to `L(f ≫ g)^* ⊣ R(f ≫ g)_*` and the composite adjunction. -/
  conj_comp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((adj g).comp (adj f)) (adj (f ≫ g)) (pullComp f g).hom = (pushComp f g).inv
  /-- The unit isomorphisms of `pull` and `push` are conjugate. -/
  conj_id (X : S) :
    conjugateEquiv Adjunction.id (adj (𝟙 X)) (pullId X).hom = (pushId X).inv

attribute [instance] PullPushData.cat

namespace PullPushData

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

/-- An `eqToHom` between pullbacks along equal morphisms is conjugate to the `eqToHom` between
the pushforwards. -/
lemma conj_eqToHom {X Y : S} {k₁ k₂ : X ⟶ Y} (e : k₁ = k₂) :
    conjugateEquiv (P.adj k₂) (P.adj k₁) (eqToHom (by rw [e])) = eqToHom (by rw [e]) := by
  subst e
  simp [conjugateEquiv_id]

/-- The conjugacy of the composition isomorphisms in inverse form (Lemma 7.11(1) applied to
`conj_comp`): `(pullComp f g)⁻¹` is conjugate to `pushComp f g`. -/
lemma conj_comp_inv {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (P.adj (f ≫ g)) ((P.adj g).comp (P.adj f)) (P.pullComp f g).inv =
      (P.pushComp f g).hom := by
  rw [← cancel_epi (P.pushComp f g).inv, Iso.inv_hom_id, ← P.conj_comp, conjugateEquiv_comp,
    Iso.inv_hom_id, conjugateEquiv_id]

section Square

variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- The pseudofunctoriality isomorphism `λ_□ : L(p')^* Lq^* ≅ L(q')^* Lp^*` of the commutative
square `p' ≫ q = q' ≫ p` (GL26 Lemma 7.12; Mathlib order `pull q ⋙ pull p' ≅ pull p ⋙ pull q'`). -/
def lam (sq : CommSq p' q' q p) : P.pull q ⋙ P.pull p' ≅ P.pull p ⋙ P.pull q' :=
  (P.pullComp p' q).symm ≪≫ eqToIso (by rw [sq.w]) ≪≫ P.pullComp q' p

/-- The pseudofunctoriality isomorphism `ρ_□ : Rp_* Rq'_* ≅ Rq_* Rp'_*` of the commutative square
(Mathlib order `push q' ⋙ push p ≅ push p' ⋙ push q`). -/
def rho (sq : CommSq p' q' q p) : P.push q' ⋙ P.push p ≅ P.push p' ⋙ P.push q :=
  (P.pushComp q' p).symm ≪≫ eqToIso (by rw [sq.w]) ≪≫ P.pushComp p' q

/-- **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`).  `λ_□` and `ρ_□` are conjugate
with respect to the composite adjunctions `L(q')^*Lp^* ⊣ Rp_*Rq'_*` and `L(p')^*Lq^* ⊣ Rq_*Rp'_*`.

Proof as in the paper: `λ_□` is the composite `L(p')^*Lq^* ≅ L(p' ≫ q)^* = L(q' ≫ p)^* ≅
L(q')^*Lp^*`; the outer factors are conjugate to the corresponding factors of `ρ_□` by `conj_comp`
(Lipman (3.6.2)) and its inverse form (Lemma 7.11(1)), the middle `eqToHom` is self-conjugate, and
conjugates of composites compose (Lemma 7.9, Mathlib `conjugateEquiv_comp`). -/
@[paper GL26 "lem:pseudofunctoriality_isos_are_conjugate" "abstract setting"]
theorem conjugateEquiv_lam (sq : CommSq p' q' q p) :
    conjugateEquiv ((P.adj p).comp (P.adj q')) ((P.adj q).comp (P.adj p')) (P.lam sq).hom =
      (P.rho sq).hom := by
  simp only [lam, rho, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  rw [← P.conj_comp q' p, ← P.conj_comp_inv p' q, ← P.conj_eqToHom sq.w]
  simp only [conjugateEquiv_comp, Category.assoc]

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`), description (2): the `^*`-`_*` base
change morphism `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` as the right mate of `λ_□` with respect to
`Lp^* ⊣ Rp_*` and `L(p')^* ⊣ Rp'_*`. -/
def theta (sq : CommSq p' q' q p) : P.push p ⋙ P.pull q ⟶ P.pull q' ⋙ P.push p' :=
  mateEquiv (P.adj p) (P.adj p') (P.lam sq).hom

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`), description (1): the left mate of
`ρ_□` with respect to `L(q')^* ⊣ Rq'_*` and `Lq^* ⊣ Rq_*`. -/
def thetaLeftMate (sq : CommSq p' q' q p) : P.push p ⋙ P.pull q ⟶ P.pull q' ⋙ P.push p' :=
  (mateEquiv (P.adj q') (P.adj q)).symm (P.rho sq).hom

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`): the two descriptions of `θ_□` agree.
Proof as in the paper: Lemma 7.12 and Lemma 7.6 (Mathlib `iterated_mateEquiv_conjugateEquiv`). -/
@[paper GL26 "def:upper_star_lower_star_bc" "abstract setting"]
theorem thetaLeftMate_eq_theta (sq : CommSq p' q' q p) : P.thetaLeftMate sq = P.theta sq := by
  have h := iterated_mateEquiv_conjugateEquiv (P.adj p) (P.adj p') (P.adj q) (P.adj q')
    (P.lam sq).hom
  rw [P.conjugateEquiv_lam sq] at h
  unfold thetaLeftMate theta
  rw [← h]
  exact (mateEquiv (P.adj q') (P.adj q)).symm_apply_apply _

end Square

section Cross

variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
  {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}

/-- **Definition 7.14** (`def:lower_star_upper_cross_bc`): given right adjoints `Rp_* ⊣ p^×` and
`Rp'_* ⊣ (p')^×`, the `_*`-`^×` base change morphism `ξ_□ : Rq'_*(p')^× ⟶ p^× Rq_*` is the right
conjugate of `θ_□`. -/
@[paper GL26 "def:lower_star_upper_cross_bc" "abstract setting"]
def xi (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp') :
    Cp' ⋙ P.push q' ⟶ P.push q ⋙ Cp :=
  conjugateEquiv ((P.adj q').comp cp') (cp.comp (P.adj q)) (P.theta sq)

/-- `ξ_□` is invertible when `θ_□` is (Lemma 7.11(1)). -/
instance isIso_xi (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp')
    [IsIso (P.theta sq)] : IsIso (P.xi sq cp cp') := by
  unfold xi; infer_instance

/-- `θ_□` is invertible when `ξ_□` is (Lemma 7.11(1)); with `isIso_xi`, the "equivalently" of
Lemma-Definition 7.15. -/
lemma isIso_theta_of_isIso_xi (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') [IsIso (P.xi sq cp cp')] : IsIso (P.theta sq) := by
  have : IsIso (conjugateEquiv ((P.adj q').comp cp') (cp.comp (P.adj q)) (P.theta sq)) :=
    inferInstanceAs (IsIso (P.xi sq cp cp'))
  exact conjugateEquiv_of_iso ((P.adj q').comp cp') (cp.comp (P.adj q)) _

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`), description (1): for invertible
`θ_□`, the `^*`-`^×` base change morphism `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` is the right mate of
`θ_□⁻¹` with respect to `Rp_* ⊣ p^×` and `Rp'_* ⊣ (p')^×`. -/
noncomputable def beta (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp')
    [IsIso (P.theta sq)] : Cp ⋙ P.pull q' ⟶ P.pull q ⋙ Cp' :=
  mateEquiv cp cp' (inv (P.theta sq))

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`), description (2): the left mate of
`ξ_□⁻¹` with respect to `Lq^* ⊣ Rq_*` and `L(q')^* ⊣ Rq'_*`. -/
noncomputable def betaLeftMate (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') [IsIso (P.theta sq)] : Cp ⋙ P.pull q' ⟶ P.pull q ⋙ Cp' :=
  (mateEquiv (P.adj q) (P.adj q')).symm (inv (P.xi sq cp cp'))

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`): the two descriptions of `β_□`
agree.
Proof as in the paper: Lemma 7.11(1) (`conjugateEquiv_inv_eq_inv`) and Lemma 7.6 (Mathlib
`iterated_mateEquiv_conjugateEquiv`) for the square with sides `Rq_*`, `(p')^×`, `p^×`, `Rq'_*`. -/
@[paper GL26 "def:upper_star_upper_cross_bc" "abstract setting"]
theorem betaLeftMate_eq_beta (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp')
    [IsIso (P.theta sq)] : P.betaLeftMate sq cp cp' = P.beta sq cp cp' := by
  have h := iterated_mateEquiv_conjugateEquiv cp cp' (P.adj q') (P.adj q) (inv (P.theta sq))
  rw [conjugateEquiv_inv_eq_inv] at h
  unfold betaLeftMate beta xi
  rw [← h]
  exact (mateEquiv (P.adj q) (P.adj q')).symm_apply_apply _

end Cross

section Pasting

/-- The composition isomorphism of `push` along a chosen composite `ab = a ≫ b` (an auxiliary
device to avoid transport along equalities of composites, as Mathlib's `Pseudofunctor.mapComp'`). -/
def pushComp' {X Y Z : S} (a : X ⟶ Y) (b : Y ⟶ Z) (ab : X ⟶ Z) (w : a ≫ b = ab) :
    P.push ab ≅ P.push a ⋙ P.push b :=
  eqToIso (by rw [w]) ≪≫ P.pushComp a b

@[simp]
lemma pushComp'_rfl {X Y Z : S} (a : X ⟶ Y) (b : Y ⟶ Z) :
    P.pushComp' a b (a ≫ b) rfl = P.pushComp a b := by
  ext; simp [pushComp']

/-- Associativity of `push` along chosen composites (componentwise; Lipman (3.6.5.1)). -/
lemma pushComp'_assoc_app {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (ab : W ⟶ Y)
    (bc : X ⟶ Z) (abc : W ⟶ Z) (hab : a ≫ b = ab) (hbc : b ≫ c = bc) (h₁ : ab ≫ c = abc)
    (h₂ : a ≫ bc = abc) (x : P.obj W) :
    (P.pushComp' ab c abc h₁).hom.app x ≫ (P.push c).map ((P.pushComp' a b ab hab).hom.app x) =
      (P.pushComp' a bc abc h₂).hom.app x ≫
        (P.pushComp' b c bc hbc).hom.app ((P.push a).obj x) := by
  subst hab hbc h₁
  have := congr_app (P.push_assoc a b c) x
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    eqToHom_app, Category.comp_id] at this
  simp only [this, pushComp', Iso.trans_hom, eqToIso.hom, NatTrans.comp_app,
    eqToHom_app, Category.assoc, eqToHom_refl, Category.id_comp]

variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- `ρ_□` through an arbitrary choice of diagonal `d`. -/
lemma rho_hom_app (sq : CommSq p' q' q p) (d : X' ⟶ Z) (h₁ : q' ≫ p = d) (h₂ : p' ≫ q = d)
    (x : P.obj X') :
    (P.rho sq).hom.app x =
      (P.pushComp' q' p d h₁).inv.app x ≫ (P.pushComp' p' q d h₂).hom.app x := by
  subst h₁
  simp [rho, pushComp']

variable {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
  {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- The pseudofunctoriality isomorphism `ρ` of the outer rectangle is the pasting of those of the
two squares, under the identifications `pushComp`: the associativity of the pseudofunctoriality
isomorphisms of `R(-)_*` (Lipman (3.6.5.1)), used three times. -/
lemma rho_vert_comp_app (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) (x : P.obj X'') :
    (P.rho (sl.vert_comp sr)).hom.app x =
      (P.push f).map ((P.pushComp g' g).hom.app x) ≫ (P.rho sr).hom.app ((P.push g').obj x) ≫
        (P.push h).map ((P.rho sl).hom.app x) ≫ (P.pushComp h' h).inv.app ((P.push f'').obj x) := by
  have wδ₁ : f'' ≫ h' ≫ h = (g' ≫ g) ≫ f := by
    rw [← Category.assoc, sl.w, Category.assoc, sr.w, Category.assoc]
  have wδ₂ : g' ≫ f' ≫ h = (g' ≫ g) ≫ f := by
    rw [Category.assoc, sr.w]
  have wδ₃ : (g' ≫ f') ≫ h = (g' ≫ g) ≫ f := by rw [Category.assoc, wδ₂]
  rw [P.rho_hom_app (sl.vert_comp sr) ((g' ≫ g) ≫ f) rfl wδ₁,
    P.rho_hom_app sr (g ≫ f) rfl sr.w, P.rho_hom_app sl (g' ≫ f') rfl sl.w]
  have F1 := P.pushComp'_assoc_app g' g f (g' ≫ g) (g ≫ f) ((g' ≫ g) ≫ f) rfl rfl rfl
    (Category.assoc _ _ _).symm x
  have F2 := P.pushComp'_assoc_app g' f' h (g' ≫ f') (g ≫ f) ((g' ≫ g) ≫ f) rfl sr.w wδ₃
    (Category.assoc _ _ _).symm x
  have F3 := P.pushComp'_assoc_app f'' h' h (g' ≫ f') (h' ≫ h) ((g' ≫ g) ≫ f) sl.w rfl wδ₃
    wδ₁ x
  simp only [pushComp'_rfl] at F1 F2 F3 ⊢
  have F1' : (P.push f).map ((P.pushComp g' g).hom.app x) ≫
      (P.pushComp g f).inv.app ((P.push g').obj x) =
      (P.pushComp (g' ≫ g) f).inv.app x ≫
        (P.pushComp' g' (g ≫ f) _ (Category.assoc _ _ _).symm).hom.app x := by
    rw [← cancel_epi ((P.pushComp (g' ≫ g) f).hom.app x), reassoc_of% F1, Iso.hom_inv_id_app,
      Category.comp_id, Iso.hom_inv_id_app_assoc]
  have F2' := F2.symm
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% F1', reassoc_of% F2', ← Functor.map_comp_assoc (P.push h),
    Iso.hom_inv_id_app, Functor.map_id, Category.id_comp, reassoc_of% F3, Iso.hom_inv_id_app,
    Category.comp_id]

/-- **Lemma 7.17(1)** (`lem:upper_star_lower_star_pastes_horizontally`), the `^*`-`_*` maps.  For
the diagram with top row `g' : X'' ⟶ X'`, `g : X' ⟶ X`, bottom row `h' : Y'' ⟶ Y'`, `h : Y' ⟶ Y`
and vertical maps `f'', f', f` (left square `sl : f'' ≫ h' = g' ≫ f'`, right square
`sr : f' ≫ h = g ≫ f`; the outer rectangle is Mathlib's `CommSq.vert_comp`, Mathlib's `CommSq`
being drawn transposed), the base change morphism of the rectangle is, under
`L(h' ≫ h)^* ≅ L(h')^*Lh^*` and `L(g' ≫ g)^* ≅ L(g')^*Lg^*`, the composite
`(θ_l Lg^*) ∘ (L(h')^* θ_r)`.

Proof, as in the paper: by description (1) of Lemma-Definition 7.13
(`def:left_upper_star_lower_star_bc`), `θ_r` and `θ_l` are the left mates of the
pseudofunctoriality isomorphisms `ρ` of `R(-)_*` of the two squares.  The right mate of the
pasting of the left mates is the pasting of the right mates (Lemma 7.8,
`lem:mates_double_cat_iso`; for functors, Mathlib's `mateEquiv_hcomp`, with
`conjugateEquiv_mateEquiv_vcomp` and `mateEquiv_conjugateEquiv_vcomp` for the identifications
`L(g' ≫ g)^* ≅ L(g')^*Lg^*`, conjugate to those of `R(-)_*` by `conj_comp`), and the pasting of
the `ρ`s is the `ρ` of the rectangle because the pseudofunctoriality isomorphisms of `R(-)_*`
are associative (`rho_vert_comp_app`). -/
@[paper GL26 "lem:upper_star_lower_star_pastes_horizontally" "abstract setting"]
theorem theta_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) :
    P.theta (sl.vert_comp sr) =
      whiskerLeft (P.push f) (P.pullComp h' h).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.theta sr) (P.pull h') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.pull g) (P.theta sl) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pullComp g' g).inv (P.push f'') := by
  -- description (1): `θ` is the left mate of `ρ`
  have hr : mateEquiv (P.adj g) (P.adj h) (P.theta sr) = (P.rho sr).hom := by
    rw [← P.thetaLeftMate_eq_theta sr]
    exact (mateEquiv (P.adj g) (P.adj h)).apply_symm_apply _
  have hl : mateEquiv (P.adj g') (P.adj h') (P.theta sl) = (P.rho sl).hom := by
    rw [← P.thetaLeftMate_eq_theta sl]
    exact (mateEquiv (P.adj g') (P.adj h')).apply_symm_apply _
  -- the pasted left mates, as a 2-square whiskered by the pseudofunctoriality isomorphisms
  have hΘ : whiskerLeft (P.push f) (P.pullComp h' h).hom ≫ (Functor.associator _ _ _).inv ≫
      whiskerRight (P.theta sr) (P.pull h') ≫ (Functor.associator _ _ _).hom ≫
        whiskerLeft (P.pull g) (P.theta sl) ≫ (Functor.associator _ _ _).inv ≫
          whiskerRight (P.pullComp g' g).inv (P.push f'') =
      ((TwoSquare.vComp (P.theta sr) (P.theta sl)).whiskerRight
        (P.pullComp h' h).hom).whiskerLeft (P.pullComp g' g).inv := by
    ext x
    simp [TwoSquare.whiskerRight, TwoSquare.whiskerLeft, TwoSquare.vComp]
  rw [hΘ, ← P.thetaLeftMate_eq_theta (sl.vert_comp sr), thetaLeftMate, Equiv.symm_apply_eq]
  -- Lemma 7.8: the right mate of the pasting is the pasting of the right mates
  rw [conjugateEquiv_mateEquiv_vcomp _ ((P.adj g).comp (P.adj g')) _,
    mateEquiv_conjugateEquiv_vcomp _ ((P.adj h).comp (P.adj h')) _,
    mateEquiv_hcomp, hr, hl, P.conj_comp, P.conj_comp_inv]
  -- associativity of the pseudofunctoriality isomorphisms of `R(-)_*`
  ext x
  rw [P.rho_vert_comp_app sl sr x]
  simp [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.hComp]

/-- **Lemma 7.17(2)** (`lem:lower_star_upper_cross_pastes_horizontally`), the `_*`-`^×` maps.
With right adjoints `Rf_* ⊣ f^×`, `Rf'_* ⊣ (f')^×`, `Rf''_* ⊣ (f'')^×`, the base change morphism
of the outer rectangle is, under `R(g' ≫ g)_* ≅ Rg_*Rg'_*` and `R(h' ≫ h)_* ≅ Rh_*Rh'_*`, the
composite `(ξ_r Rh'_*) ∘ (Rg_* ξ_l)`.

Proof: `ξ` is the conjugate of `θ` (Definition 7.14); conjugate the formula of 7.17(1) factor by
factor (Mathlib `conjugateEquiv_comp`, `conjugateEquiv_whiskerLeft`, `conjugateEquiv_whiskerRight`,
`conjugateEquiv_associator_hom`), using `conj_comp` for the two pseudofunctoriality factors.  The
triangle-identity computation of the paper's proof is contained in Mathlib's whiskering lemmas. -/
@[paper GL26 "lem:lower_star_upper_cross_pastes_horizontally" "abstract setting"]
theorem xi_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    {Cf : P.obj Y ⥤ P.obj X} {Cf' : P.obj Y' ⥤ P.obj X'} {Cf'' : P.obj Y'' ⥤ P.obj X''}
    (cf : P.push f ⊣ Cf) (cf' : P.push f' ⊣ Cf') (cf'' : P.push f'' ⊣ Cf'') :
    P.xi (sl.vert_comp sr) cf cf'' =
      whiskerLeft Cf'' (P.pushComp g' g).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.xi sl cf' cf'') (P.push g) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.push h') (P.xi sr cf cf') ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pushComp h' h).inv Cf := by
  unfold xi
  rw [P.theta_vert_comp sl sr,
    ← conjugateEquiv_comp _ (cf.comp ((P.adj h).comp (P.adj h'))) _,
    ← conjugateEquiv_comp _ ((cf.comp (P.adj h)).comp (P.adj h')) _,
    ← conjugateEquiv_comp _ (((P.adj g).comp cf').comp (P.adj h')) _,
    ← conjugateEquiv_comp _ ((P.adj g).comp (cf'.comp (P.adj h'))) _,
    ← conjugateEquiv_comp _ ((P.adj g).comp ((P.adj g').comp cf'')) _,
    ← conjugateEquiv_comp _ (((P.adj g).comp (P.adj g')).comp cf'') _]
  simp only [conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
    conjugateEquiv_associator_hom, conjugateEquiv_associator_inv, P.conj_comp, P.conj_comp_inv,
    Category.assoc]

end Pasting

end PullPushData

/-! ### Non-vacuity

The constant data on an arbitrary category of spaces `S`: every space is sent to a fixed category
`C`, `pull` and `push` are identities, all adjunctions are `Adjunction.id`, and all structure
isomorphisms are unitors.  All axioms of `PullPushData` hold, every commutative square has an
invertible `θ_□`, and `Rf_* = 𝟭 ⊣ 𝟭` supplies the right adjoints of 7.14/7.15, so every hypothesis
of Lemmas 7.12, 7.13, 7.15 and 7.17 is satisfiable. -/

section Example

variable (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C]

/-- The constant `PullPushData` with value `C`. -/
@[simps]
def constPullPushData : PullPushData.{v, u, v₁, u₁} S where
  obj _ := C
  cat _ := inferInstance
  pull _ := 𝟭 C
  push _ := 𝟭 C
  adj _ := Adjunction.id
  pullId _ := Iso.refl _
  pullComp _ _ := (Functor.leftUnitor (𝟭 C)).symm
  pushId _ := Iso.refl _
  pushComp _ _ := (Functor.leftUnitor (𝟭 C)).symm
  pull_assoc _ _ _ := by ext; simp
  pull_id_comp _ := by ext; simp
  pull_comp_id _ := by ext; simp
  push_assoc _ _ _ := by ext; simp
  push_id_comp _ := by ext; simp
  push_comp_id _ := by ext; simp
  conj_comp _ _ := by ext; simp
  conj_id _ := by ext; simp

/-- In the constant example, `θ_□` is invertible for every commutative square, so the
hypothesis of Lemma-Definition 7.15 is satisfiable. -/
instance constPullPushData_isIso_theta {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
    {q' : X' ⟶ X} (sq : CommSq p' q' q p) : IsIso ((constPullPushData S C).theta sq) := by
  have hu : IsIso (Adjunction.id (C := C)).unit := by
    rw [Adjunction.id_unit]; infer_instance
  have hc : IsIso (Adjunction.id (C := C)).counit := by
    rw [Adjunction.id_counit]; infer_instance
  have : IsIso ((constPullPushData S C).adj p').unit := hu
  have : IsIso ((constPullPushData S C).adj p).counit := hc
  exact isIso_mate ((constPullPushData S C).adj p) ((constPullPushData S C).adj p')
    ((constPullPushData S C).lam sq).hom

/-- A commutative square in the constant example whose `θ_□` is invertible: all hypotheses of
Lemma-Definition 7.15 (and, with `Adjunction.id` as `Rf_* ⊣ f^×`, of Definition 7.14 and
Lemma 7.17(2)) hold simultaneously. -/
example (X : S) :
    IsIso ((constPullPushData S C).theta (CommSq.mk rfl : CommSq (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X))) :=
  inferInstance

end Example

end BaseChangeMates

end RelativeFM
