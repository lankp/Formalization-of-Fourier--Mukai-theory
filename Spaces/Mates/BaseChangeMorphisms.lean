/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.Qcqs

/-!
# The three base change morphisms of a square of quasi-compact quasi-separated algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2
(`sec:base_change_morphisms`), for the commutative square (`diag:abstract_base_change`)

```
X' --q'--> X
|p'        |p
v          v
Z' --q---> Z
```

of quasi-compact quasi-separated algebraic spaces fixed throughout that section, on `D_qc`.

## Main definitions

* `upperTimesXi`: **Definition 7.14** (`def:lower_star_upper_cross_bc`), the `_*`-`^×` base
  change morphism `ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*`, the right conjugate of `θ_□`.

## Main results

* `conjugateEquiv_lam_qc`: **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`),
  `λ_□` and `ρ_□` are conjugate.
* `thetaLeftMate_eq_theta_qc`: **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`), the
  two descriptions of the `^*`-`_*` base change morphism `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` agree.
* `betaLeftMate_eq_beta_qc`: **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`), for
  invertible `θ_□` the two descriptions of the `^*`-`^×` base change morphism
  `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` agree.
* `theta_vert_comp_qc`, `upperTimesXi_vert_comp`: **Lemma 7.17** (`lem:base_change_mates_pasting`),
  items (1) (`lem:upper_star_lower_star_pastes_horizontally`) and (2)
  (`lem:lower_star_upper_cross_pastes_horizontally`): `θ` and `ξ` are compatible with horizontal
  pasting.

## Implementation notes

The square, the functors and the adjunctions are those of `Mates.dqcPullPushData` (GL26 Lemma 2.13,
`lem:spacey_Lipman_Hashimoto`): the category `Sp` of quasi-compact quasi-separated algebraic spaces,
`X ↦ D_qc(X)`, `Lf^* ⊣ Rf_*`, with the pseudofunctoriality isomorphisms of Stacks 0D6D and 0D6E.
The right adjoint `p^×` of `Rp_*` is `Mates.upperTimes` (Stacks 0E55).  Each result is the instance
at `Mates.dqcPullPushData` of the corresponding result of
`FourierMukai/Prelim/BaseChangeMates.lean`, which is proved there along the paper's route for any
adjoint pair of pseudofunctors (the abstract setting of §7.2); the proofs are recorded in the
docstrings of those results.  Mathlib's `CommSq.vert_comp` is GL26's horizontal pasting (Mathlib's
`CommSq` being drawn transposed).

## References

* GL26 §7.2; Lipman, *Notes on derived functors and Grothendieck duality*, (3.6.2), (3.7.2).

## Tags

base change morphism, mates, conjugate natural transformations, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.Mates

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h0E55 : Duality.Tag0E55Input B S hS)

section Square

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces, the pseudofunctoriality isomorphisms
`λ_□ : L(p')^* Lq^* ≅ L(q')^* Lp^*` and `ρ_□ : Rp_* Rq'_* ≅ Rq_* Rp'_*` on `D_qc` are conjugate
with respect to the composite adjunctions `L(q')^* Lp^* ⊣ Rp_* Rq'_*` and
`L(p')^* Lq^* ⊣ Rq_* Rp'_*`. -/
@[paper GL26 "lem:pseudofunctoriality_isos_are_conjugate"]
theorem conjugateEquiv_lam_qc (sq : CommSq p' q' q p) :
    conjugateEquiv
        (((dqcPullPushData hZ h08F4 h08FA).adj p).comp ((dqcPullPushData hZ h08F4 h08FA).adj q'))
        (((dqcPullPushData hZ h08F4 h08FA).adj q).comp ((dqcPullPushData hZ h08F4 h08FA).adj p'))
        ((dqcPullPushData hZ h08F4 h08FA).lam sq).hom =
      ((dqcPullPushData hZ h08F4 h08FA).rho sq).hom :=
  (dqcPullPushData hZ h08F4 h08FA).conjugateEquiv_lam sq

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces, the `^*`-`_*` base change morphism
`θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` on `D_qc` is given by either description, with the same result:
(1) the left mate of `ρ_□` with respect to `L(q')^* ⊣ Rq'_*` and `Lq^* ⊣ Rq_*`
(`PullPushData.thetaLeftMate`); (2) the right mate of `λ_□` with respect to `L(p')^* ⊣ Rp'_*` and
`Lp^* ⊣ Rp_*` (`PullPushData.theta`). -/
@[paper GL26 "def:upper_star_lower_star_bc"]
theorem thetaLeftMate_eq_theta_qc (sq : CommSq p' q' q p) :
    (dqcPullPushData hZ h08F4 h08FA).thetaLeftMate sq = (dqcPullPushData hZ h08F4 h08FA).theta sq :=
  (dqcPullPushData hZ h08F4 h08FA).thetaLeftMate_eq_theta sq

/-- **Definition 7.14** (`def:lower_star_upper_cross_bc`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces, the `_*`-`^×` base change morphism
`ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*` on `D_qc` is the right conjugate of `θ_□`, with respect to the
composite adjunctions `Lq^* Rp_* ⊣ p^× Rq_*` and `Rp'_* L(q')^* ⊣ Rq'_* (p')^×`. -/
@[paper GL26 "def:lower_star_upper_cross_bc"]
def upperTimesXi (sq : CommSq p' q' q p) :
    upperTimes h08FA h0E55 p' ⋙ (dqcPullPushData hZ h08F4 h08FA).push q' ⟶
      (dqcPullPushData hZ h08F4 h08FA).push q ⋙ upperTimes h08FA h0E55 p :=
  (dqcPullPushData hZ h08F4 h08FA).xi sq (upperTimesAdj h08F4 h08FA h0E55 p)
    (upperTimesAdj h08F4 h08FA h0E55 p')

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces with invertible `θ_□`, the `^*`-`^×` base change
morphism `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` on `D_qc` is given by either description, with the
same result: (1) the right mate of `θ_□⁻¹` with respect to `Rp_* ⊣ p^×` and `Rp'_* ⊣ (p')^×`
(`PullPushData.beta`); (2) the left mate of `ξ_□⁻¹` with respect to `Lq^* ⊣ Rq_*` and
`L(q')^* ⊣ Rq'_*` (`PullPushData.betaLeftMate`). -/
@[paper GL26 "def:upper_star_upper_cross_bc"]
theorem betaLeftMate_eq_beta_qc (sq : CommSq p' q' q p)
    [IsIso ((dqcPullPushData hZ h08F4 h08FA).theta sq)] :
    (dqcPullPushData hZ h08F4 h08FA).betaLeftMate sq (upperTimesAdj h08F4 h08FA h0E55 p)
        (upperTimesAdj h08F4 h08FA h0E55 p') =
      (dqcPullPushData hZ h08F4 h08FA).beta sq (upperTimesAdj h08F4 h08FA h0E55 p)
        (upperTimesAdj h08F4 h08FA h0E55 p') :=
  (dqcPullPushData hZ h08F4 h08FA).betaLeftMate_eq_beta sq _ _

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS hZ} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.17 (1)** (`lem:upper_star_lower_star_pastes_horizontally`).  For a horizontal
pasting of two commutative squares of quasi-compact quasi-separated algebraic spaces (top row
`g' : X'' ⟶ X'`, `g : X' ⟶ X`, bottom row `h' : Y'' ⟶ Y'`, `h : Y' ⟶ Y`, vertical maps `f''`,
`f'`, `f`), the `^*`-`_*` base change morphism of the outer rectangle is, under the
pseudofunctoriality isomorphisms `L(h' ≫ h)^* ≅ L(h')^* Lh^*` and `L(g' ≫ g)^* ≅ L(g')^* Lg^*`,
the composite `(θ_l Lg^*) ∘ (L(h')^* θ_r)`. -/
@[paper GL26 "lem:upper_star_lower_star_pastes_horizontally"]
theorem theta_vert_comp_qc (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) :
    (dqcPullPushData hZ h08F4 h08FA).theta (sl.vert_comp sr) =
      whiskerLeft ((dqcPullPushData hZ h08F4 h08FA).push f)
          ((dqcPullPushData hZ h08F4 h08FA).pullComp h' h).hom ≫
        (Functor.associator _ _ _).inv ≫
          whiskerRight ((dqcPullPushData hZ h08F4 h08FA).theta sr)
              ((dqcPullPushData hZ h08F4 h08FA).pull h') ≫
            (Functor.associator _ _ _).hom ≫
              whiskerLeft ((dqcPullPushData hZ h08F4 h08FA).pull g)
                  ((dqcPullPushData hZ h08F4 h08FA).theta sl) ≫
                (Functor.associator _ _ _).inv ≫
                  whiskerRight ((dqcPullPushData hZ h08F4 h08FA).pullComp g' g).inv
                    ((dqcPullPushData hZ h08F4 h08FA).push f'') :=
  (dqcPullPushData hZ h08F4 h08FA).theta_vert_comp sl sr

/-- **Lemma 7.17 (2)** (`lem:lower_star_upper_cross_pastes_horizontally`).  For a horizontal
pasting of two commutative squares of quasi-compact quasi-separated algebraic spaces, the
`_*`-`^×` base change morphism of the outer rectangle is, under the pseudofunctoriality
isomorphisms `R(g' ≫ g)_* ≅ Rg_* Rg'_*` and `R(h' ≫ h)_* ≅ Rh_* Rh'_*`, the composite
`(ξ_r Rh'_*) ∘ (Rg_* ξ_l) : Rg_* Rg'_* (f'')^× ⟶ f^× Rh_* Rh'_*`. -/
@[paper GL26 "lem:lower_star_upper_cross_pastes_horizontally"]
theorem upperTimesXi_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) :
    upperTimesXi h08F4 h08FA h0E55 (sl.vert_comp sr) =
      whiskerLeft (upperTimes h08FA h0E55 f'') ((dqcPullPushData hZ h08F4 h08FA).pushComp g' g).hom
          ≫
        (Functor.associator _ _ _).inv ≫
          whiskerRight (upperTimesXi h08F4 h08FA h0E55 sl) ((dqcPullPushData hZ h08F4 h08FA).push g)
              ≫
            (Functor.associator _ _ _).hom ≫
              whiskerLeft ((dqcPullPushData hZ h08F4 h08FA).push h')
                  (upperTimesXi h08F4 h08FA h0E55 sr) ≫
                (Functor.associator _ _ _).inv ≫
                  whiskerRight ((dqcPullPushData hZ h08F4 h08FA).pushComp h' h).inv
                    (upperTimes h08FA h0E55 f) :=
  (dqcPullPushData hZ h08F4 h08FA).xi_vert_comp sl sr _ _ _

end Pasting

end RelativeFM.Spaces.Mates
