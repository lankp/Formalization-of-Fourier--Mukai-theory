/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.BaseChangeMates

/-!
# GL26 Lemma 7.21 (2), abstractly: the `^*`-`^×` base change map of a horizontal pasting

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2,
**Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`, part of
`lem:tor-independence_and_beta_pasting`), in the abstract setting
`RelativeFM.BaseChangeMates.PullPushData` of `FourierMukai/Prelim/BaseChangeMates.lean`
(a category of spaces, pseudofunctors `L(-)^*`, `R(-)_*`, adjunctions `Lf^* ⊣ Rf_*`): for two
commutative squares pasted horizontally, with right adjoints `f^×`, `(f')^×`, `(f'')^×` of the three
`R(-)_*` and with invertible `^*`-`_*` base change maps `θ_l`, `θ_r`,

* `θ_rect` is invertible (`isIso_theta_vert_comp`, from Lemma 7.17 (1)), and
* `β_rect = (β_l Lh^*) ∘ (L(g')^* β_r)` under `L(g' ≫ g)^* ≅ L(g')^* Lg^*` and
  `L(h' ≫ h)^* ≅ L(h')^* Lh^*` (`beta_vert_comp`).

Proof: the paper's first proof.  By Lemma-Definition 7.15 (1), `β` is the right mate of `θ⁻¹` with
respect to `Rf_* ⊣ f^×`; by Lemma 7.17 (1), `θ_rect⁻¹` is the pasting of `θ_r⁻¹` and `θ_l⁻¹`; and
mates commute with pasting (the part of Lemma 7.8 used: Mathlib's `mateEquiv_vcomp`, together with
`mateEquiv_whisker`).

Nothing is assumed.  The geometric form, for `D_qc` of quasi-compact quasi-separated algebraic
spaces, is in `Spaces/Mates/BaseChange.lean`.

## Non-vacuity

The constant `PullPushData` (`constPullPushData`) has invertible `θ` for every square and right
adjoints `𝟭`; `beta_vert_comp_const` applies the lemma to it.
-/

noncomputable section

namespace RelativeFM.BaseChangeMates.PullPushData

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

variable {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
  {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- The `^*`-`_*` base change map of a horizontal pasting of two squares with invertible base
change maps is invertible (Lemma 7.17 (1), `lem:upper_star_lower_star_pastes_horizontally`). -/
lemma isIso_theta_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    [IsIso (P.theta sl)] [IsIso (P.theta sr)] : IsIso (P.theta (sl.vert_comp sr)) := by
  rw [P.theta_vert_comp sl sr]
  infer_instance

/-- The inverse of the base change map of a horizontal pasting is the pasting of the inverses
(Lemma 7.17 (1), inverted). -/
lemma inv_theta_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    [IsIso (P.theta sl)] [IsIso (P.theta sr)] [IsIso (P.theta (sl.vert_comp sr))] :
    inv (P.theta (sl.vert_comp sr)) =
      whiskerRight (P.pullComp g' g).hom (P.push f'') ≫
        (TwoSquare.hComp (inv (P.theta sr)) (inv (P.theta sl)) :
          (P.pull g ⋙ P.pull g') ⋙ P.push f'' ⟶ P.push f ⋙ (P.pull h ⋙ P.pull h')) ≫
          whiskerLeft (P.push f) (P.pullComp h' h).inv := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [P.theta_vert_comp sl sr]
  ext x
  simp [TwoSquare.hComp, ← Functor.map_comp_assoc]

variable {Cf : P.obj Y ⥤ P.obj X} {Cf' : P.obj Y' ⥤ P.obj X'} {Cf'' : P.obj Y'' ⥤ P.obj X''}

/-- **Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`), abstractly.  For the
diagram with top row `g' : X'' ⟶ X'`, `g : X' ⟶ X`, bottom row `h' : Y'' ⟶ Y'`, `h : Y' ⟶ Y` and
vertical maps `f''`, `f'`, `f` (two commutative squares `sl`, `sr`, outer rectangle
`sl.vert_comp sr`), right adjoints `Rf_* ⊣ f^×`, `Rf'_* ⊣ (f')^×`, `Rf''_* ⊣ (f'')^×`, and
invertible `θ_l`, `θ_r`: the `^*`-`^×` base change map of the rectangle is, under
`L(g' ≫ g)^* ≅ L(g')^* Lg^*` and `L(h' ≫ h)^* ≅ L(h')^* Lh^*`, the composite
`(β_l Lh^*) ∘ (L(g')^* β_r)` (GL26 (7.x), `eq:upper_star_upper_cross_hor_paste`).

Proof (the paper's first proof): `β` is the right mate of `θ⁻¹` (Lemma-Definition 7.15 (1)),
`θ_rect⁻¹` is the pasting of `θ_r⁻¹` and `θ_l⁻¹` (Lemma 7.17 (1)), and mates commute with
pasting (Mathlib's `mateEquiv_vcomp`, the part of Lemma 7.8 used). -/
theorem beta_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    (cf : P.push f ⊣ Cf) (cf' : P.push f' ⊣ Cf') (cf'' : P.push f'' ⊣ Cf'')
    [IsIso (P.theta sl)] [IsIso (P.theta sr)] [IsIso (P.theta (sl.vert_comp sr))] :
    P.beta (sl.vert_comp sr) cf cf'' =
      whiskerLeft Cf (P.pullComp g' g).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.beta sr cf cf') (P.pull g') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.pull h) (P.beta sl cf' cf'') ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pullComp h' h).inv Cf'' := by
  have hV := mateEquiv_vcomp cf cf' cf'' (inv (P.theta sr)) (inv (P.theta sl))
  unfold beta
  rw [P.inv_theta_vert_comp sl sr, mateEquiv_whisker]
  change _ ≫ ((mateEquiv cf cf'' (TwoSquare.hComp (inv (P.theta sr)) (inv (P.theta sl))) :
    TwoSquare _ _ _ _) : Cf ⋙ (P.pull g ⋙ P.pull g') ⟶ (P.pull h ⋙ P.pull h') ⋙ Cf'') ≫ _ = _
  rw [hV]
  ext x
  simp [TwoSquare.vComp]

end RelativeFM.BaseChangeMates.PullPushData

namespace RelativeFM.BaseChangeMates

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

/-- **Non-vacuity of Lemma 7.21 (2)**: in the constant `PullPushData` every `θ` is invertible and
`𝟭 ⊣ 𝟭` is a right adjoint of every `Rf_*`, so the lemma applies to every pair of composable
commutative squares. -/
theorem beta_vert_comp_const (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C]
    {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
    {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y} (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    (constPullPushData S C).beta (sl.vert_comp sr) (Adjunction.id (C := C))
        (Adjunction.id (C := C)) =
      whiskerLeft (𝟭 C) ((constPullPushData S C).pullComp g' g).hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight ((constPullPushData S C).beta (p := f) (q := h) (p' := f') (q' := g) sr
            (Adjunction.id (C := C)) (Adjunction.id (C := C)))
          ((constPullPushData S C).pull g') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft ((constPullPushData S C).pull h)
            ((constPullPushData S C).beta (p := f') (q := h') (p' := f'') (q' := g') sl
              (Adjunction.id (C := C)) (Adjunction.id (C := C))) ≫
            (Functor.associator _ _ _).inv ≫
            whiskerRight ((constPullPushData S C).pullComp h' h).inv (𝟭 C) :=
  (constPullPushData S C).beta_vert_comp sl sr Adjunction.id Adjunction.id Adjunction.id

end RelativeFM.BaseChangeMates
