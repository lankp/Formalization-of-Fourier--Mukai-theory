/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.BetaPasting

/-!
# The diagram chase of GL26 Lemma 9.1, for a pull–push formalism

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`), **Lemma 9.1** (`lem:base_change_relative_formula`): the formal
part of its proof, for the abstract data `PullPushData` of GL26 §7
(`FourierMukai/Prelim/BaseChangeMates.lean`: `Lf^* ⊣ Rf_*` with their pseudofunctoriality) and
right adjoints `f^×` of `Rf_*`.  Mathlib only; nothing is assumed.

`β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` is the `^*`-`^×` base change map of Lemma-Definition 7.15
(`PullPushData.beta`), defined for squares with invertible `^*`-`_*` base change map `θ_□`.

* `beta_vert_comp_app`: Lemma 7.21 (2) (`lem:upper_star_upper_cross_pastes_horizontally`,
  `beta_vert_comp`) on components: for a horizontal pasting,
  `β_rect(E) = (β_l(Lh^*E)) ∘ L(g')^*(β_r(E))` up to the pseudofunctoriality isomorphisms.
* `isIso_beta_vert_comp_app`: if `β_r(E)` and `β_l(Lh^*E)` are invertible, so is `β_rect(E)`.
* `isIso_map_beta_app_of_vert_comp`: if `β_rect(E)` and `β_l(Lh^*E)` are invertible, so is
  `L(g')^*(β_r(E))`.
* `isIso_beta_app_congr`: `β_□(E)` depends only on the morphisms of the square.
* `isIso_beta_app_of_vert_comp_of_reflects`: the step from `W` to `V` at the end of GL26's proof.
* **`isIso_beta_app_of_cube`**: the chase of GL26's cube `eq:base_change_relative_formula_cube`.
  Given the square `(f, g)`, the squares `(f, s)`, `(f', s₂)`, `(b, a)` of the cube over it with
  `g' ∘ s' = s₁ ∘ a'` and `g ∘ s₂ = s ∘ a`: if `β_{f,s}(E)`, `β_{f',s₂}(Lg^*E)` and
  `β_{b,a}(Ls^*E)` are invertible and `L(s')^*` reflects the invertibility of `β_{f,g}(E)`, then
  `β_{f,g}(E)` is invertible.  (GL26: the two decompositions `eq:first_decomposition_…` and
  `eq:second_decomposition_…` of the outer rectangle give the commutative diagram
  `diag:relative_dualizing_base_change`.)

## Non-vacuity

The hypotheses are instances and equations of the data; they are instantiated for `D_qc` of
quasi-compact quasi-separated algebraic spaces in `Spaces/BaseChangeAdjoints/UpperTimes.lean`.
-/

noncomputable section

namespace RelativeFM.BaseChangeMates.PullPushData

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

section Paste

variable {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
  {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}
  {Cf : P.obj Y ⥤ P.obj X} {Cf' : P.obj Y' ⥤ P.obj X'} {Cf'' : P.obj Y'' ⥤ P.obj X''}
  (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
  (cf : P.push f ⊣ Cf) (cf' : P.push f' ⊣ Cf') (cf'' : P.push f'' ⊣ Cf'')
  [IsIso (P.theta sl)] [IsIso (P.theta sr)] [IsIso (P.theta (sl.vert_comp sr))]

/-- **Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`) on components: the
`^*`-`^×` base change map of a horizontal pasting at `E` is `L(g')^*(β_r(E))` followed by
`β_l(Lh^*E)`, up to the pseudofunctoriality isomorphisms of `L(-)^*`. -/
theorem beta_vert_comp_app (E : P.obj Y) :
    (P.beta (sl.vert_comp sr) cf cf'').app E =
      (P.pullComp g' g).hom.app (Cf.obj E) ≫ (P.pull g').map ((P.beta sr cf cf').app E) ≫
        (P.beta sl cf' cf'').app ((P.pull h).obj E) ≫ Cf''.map ((P.pullComp h' h).inv.app E) := by
  rw [P.beta_vert_comp sl sr cf cf' cf'']
  simp

/-- If `β_r(E)` and `β_l(Lh^*E)` are invertible, so is `β_rect(E)`. -/
theorem isIso_beta_vert_comp_app (E : P.obj Y) (hr : IsIso ((P.beta sr cf cf').app E))
    (hl : IsIso ((P.beta sl cf' cf'').app ((P.pull h).obj E))) :
    IsIso ((P.beta (sl.vert_comp sr) cf cf'').app E) := by
  rw [P.beta_vert_comp_app sl sr cf cf' cf'' E]
  infer_instance

/-- If `β_rect(E)` and `β_l(Lh^*E)` are invertible, so is `L(g')^*(β_r(E))`. -/
theorem isIso_map_beta_app_of_vert_comp (E : P.obj Y)
    (hrect : IsIso ((P.beta (sl.vert_comp sr) cf cf'').app E))
    (hl : IsIso ((P.beta sl cf' cf'').app ((P.pull h).obj E))) :
    IsIso ((P.pull g').map ((P.beta sr cf cf').app E)) := by
  have e : (P.pull g').map ((P.beta sr cf cf').app E) =
      (P.pullComp g' g).inv.app (Cf.obj E) ≫ (P.beta (sl.vert_comp sr) cf cf'').app E ≫
        Cf''.map ((P.pullComp h' h).hom.app E) ≫
          inv ((P.beta sl cf' cf'').app ((P.pull h).obj E)) := by
    rw [P.beta_vert_comp_app sl sr cf cf' cf'' E]
    simp
  rw [e]
  infer_instance

end Paste

section Congr

variable {X' X Z' Z : S} {p : X ⟶ Z} {p' : X' ⟶ Z'} {q q₂ : Z' ⟶ Z} {q' q₂' : X' ⟶ X}
  {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}

/-- The invertibility of `β_□(E)` depends only on the morphisms of the square: for two
commutative squares with the same vertical morphisms and equal horizontal morphisms, `β(E)` is
invertible for one iff it is for the other. -/
theorem isIso_beta_app_congr (sq : CommSq p' q' q p) (sq₂ : CommSq p' q₂' q₂ p) (hq : q = q₂)
    (hq' : q' = q₂') (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp') [IsIso (P.theta sq)]
    [IsIso (P.theta sq₂)] (E : P.obj Z) (h : IsIso ((P.beta sq cp cp').app E)) :
    IsIso ((P.beta sq₂ cp cp').app E) := by
  subst hq hq'
  exact h

end Congr

section Cube

variable {Y₀ S₀ Y' S' U U' V V' : S} {f : Y₀ ⟶ S₀} {g : S' ⟶ S₀} {f' : Y' ⟶ S'} {g' : Y' ⟶ Y₀}
  {s : U ⟶ S₀} {s₁ : U' ⟶ Y₀} {b : U' ⟶ U} {s₂ : V ⟶ S'} {s' : V' ⟶ Y'} {b' : V' ⟶ V}
  {a : V ⟶ U} {a' : V' ⟶ U'}
  {Cf : P.obj S₀ ⥤ P.obj Y₀} {Cf' : P.obj S' ⥤ P.obj Y'} {Cb : P.obj U ⥤ P.obj U'}
  {Cb' : P.obj V ⥤ P.obj V'}

/-- **The diagram chase of Lemma 9.1** (`lem:base_change_relative_formula`,
`eq:base_change_relative_formula_cube`).  Let `sq` be the square `(f, g)` with base change
`f' : Y' ⟶ S'`, `g' : Y' ⟶ Y₀`, and let `s : U ⟶ S₀` be a morphism with base changes
`s₁ : U' ⟶ Y₀`, `s₂ : V ⟶ S'`, `s' : V' ⟶ Y'`, forming with `b : U' ⟶ U`, `b' : V' ⟶ V`,
`a : V ⟶ U`, `a' : V' ⟶ U'` a commutative cube.  Assume the `^*`-`_*` base change maps of the
four squares `(f, g)`, `(f', s₂)`, `(f, s)`, `(b, a)` and of the two decompositions of the outer
rectangle are invertible.  If, for `E` on `S₀`,

* `β_{f,s}(E)`, `β_{f',s₂}(Lg^*E)` and `β_{b,a}(Ls^*E)` are invertible, and
* `L(s')^*` reflects the invertibility of `β_{f,g}(E)`,

then `β_{f,g}(E) : L(g')^* f^× E ⟶ (f')^× Lg^* E` is invertible. -/
theorem isIso_beta_app_of_cube (sq : CommSq f' g' g f) (sq₁ : CommSq b' s' s₂ f')
    (sq₂ : CommSq b s₁ s f) (sq₃ : CommSq b' a' a b) (htop : s' ≫ g' = a' ≫ s₁)
    (hbot : s₂ ≫ g = a ≫ s) (cf : P.push f ⊣ Cf) (cf' : P.push f' ⊣ Cf') (cb : P.push b ⊣ Cb)
    (cb' : P.push b' ⊣ Cb') [IsIso (P.theta sq)] [IsIso (P.theta sq₁)] [IsIso (P.theta sq₂)]
    [IsIso (P.theta sq₃)] [IsIso (P.theta (sq₁.vert_comp sq))]
    [IsIso (P.theta (sq₃.vert_comp sq₂))] (E : P.obj S₀)
    (h₁ : IsIso ((P.beta sq₂ cf cb).app E))
    (h₂ : IsIso ((P.beta sq₁ cf' cb').app ((P.pull g).obj E)))
    (h₃ : IsIso ((P.beta sq₃ cb cb').app ((P.pull s).obj E)))
    (hcons : IsIso ((P.pull s').map ((P.beta sq cf cf').app E)) →
      IsIso ((P.beta sq cf cf').app E)) :
    IsIso ((P.beta sq cf cf').app E) := by
  -- the second decomposition: `(f, s)` and `(b, a)`
  have hrect₂ : IsIso ((P.beta (sq₃.vert_comp sq₂) cf cb').app E) :=
    P.isIso_beta_vert_comp_app sq₃ sq₂ cf cb cb' E h₁ h₃
  -- the same outer rectangle, decomposed as `(f, g)` and `(f', s₂)`
  have hrect₁ : IsIso ((P.beta (sq₁.vert_comp sq) cf cb').app E) :=
    P.isIso_beta_app_congr (sq₃.vert_comp sq₂) (sq₁.vert_comp sq) hbot.symm htop.symm cf cb' E
      hrect₂
  exact hcons (P.isIso_map_beta_app_of_vert_comp sq₁ sq cf cf' cb' E hrect₁ h₂)

/-- **The last step of the proof of Lemma 9.1**: for a horizontal pasting of the squares
`(b', r)` and `(b, a)`, if `β` of the rectangle `(b, a ∘ r)` is invertible at `F`, `β_{b',r}` is
invertible at `La^*F`, and `L(r')^*` reflects the invertibility of `β_{b,a}(F)`, then `β_{b,a}(F)`
is invertible. -/
theorem isIso_beta_app_of_vert_comp_of_reflects {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'}
    {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {Cf : P.obj Y ⥤ P.obj X} {Cf' : P.obj Y' ⥤ P.obj X'} {Cf'' : P.obj Y'' ⥤ P.obj X''}
    (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    (cf : P.push f ⊣ Cf) (cf' : P.push f' ⊣ Cf') (cf'' : P.push f'' ⊣ Cf'')
    [IsIso (P.theta sl)] [IsIso (P.theta sr)] [IsIso (P.theta (sl.vert_comp sr))] (F : P.obj Y)
    (hrect : IsIso ((P.beta (sl.vert_comp sr) cf cf'').app F))
    (hl : IsIso ((P.beta sl cf' cf'').app ((P.pull h).obj F)))
    (hcons : IsIso ((P.pull g').map ((P.beta sr cf cf').app F)) →
      IsIso ((P.beta sr cf cf').app F)) :
    IsIso ((P.beta sr cf cf').app F) :=
  hcons (P.isIso_map_beta_app_of_vert_comp sl sr cf cf' cf'' F hrect hl)

end Cube

end RelativeFM.BaseChangeMates.PullPushData
