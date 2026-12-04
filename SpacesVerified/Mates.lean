/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.Discharge
import SpacesVerified.Duality
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceComp

/-!
# GL26 Lemmas 7.19, 7.20, 7.21 over algebraic spaces, unconditional

Guisado Villalgordo–Lank (GL26), §7.2.  The three tagged inputs of
`Spaces/BaseChange/TorIndependence.lean` are discharged by the AxiomMath declarations they name.
With them and the discharges of 08F4, 08FA (`SpacesVerified/Discharge.lean`), 0D6D
(`compIsoAgree`, `SpacesVerified/BaseChange.lean`) and 0E55 (`SpacesVerified/Duality.lean`), the
results of `Spaces/Mates/BaseChange.lean` hold with no hypothesis beyond GL26's.

## Main results

* `tag08IR`, `torIndependentOfFlat`, `torIndependentSymm`: the inputs, discharged (list below).
* `torIndependent_of_isFlat_or_isFlat`: Lemma 6.10 (`lem:fm_cube_locally_finite_tor_dimension`),
  first claim: a fibered square with a flat morphism to its corner is Tor independent.
* **Lemma 7.19** (`lem:etale_presen_bc`): `isIso_theta_of_isEtale_unconditional`
  (and the flat case `isIso_theta_of_isFlat_unconditional`);
* **Lemma 7.20** (`lem:characterize_tor-independence`), (3) ⇒ (1), (1) ⇔ (2),
  (3) ⇒ (2): `isIso_theta_of_torIndep_unconditional`,
  `isIso_theta_iff_isIso_upperTimesXi_unconditional`,
  `isIso_upperTimesXi_of_torIndep_unconditional`;
* **Lemma 7.21** (`lem:tor-independence_and_beta_pasting`; parts `lem:tor-independence_pastes`,
  `lem:upper_star_upper_cross_pastes_horizontally`): `beta_vert_comp_qc_unconditional`.

## Implementation notes

The inputs, their discharges and the AxiomMath declarations used:

* `Tag08IRInput` (Stacks 08IR): `tag08IR`, by
  `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`;
* `TorIndependentOfFlatInput` (cf. Stacks 08IP): `torIndependentOfFlat`, by
  `torIndependent_of_isFlat_left`;
* `TorIndependentSymmInput` (08IP is symmetric): `torIndependentSymm`, by `TorIndependent.symm`.

The other parts of Lemma 7.21, `isPullback_and_torIndep_vert_comp_unconditional` and
`isPullback_and_torIndep_and_beta_vert_comp_unconditional`, are in
`SpacesVerified/Lemma720Charts.lean`.

The statements are those of `Spaces/Mates/BaseChange.lean` (the squares are fibered, as there);
Lemma 7.20, (1) ⇒ (3) is not covered.  Non-vacuity (CLAUDE.md step 5): the identity squares of
`Spaces/Mates/NonVacuity.lean` satisfy all hypotheses (`isIso_theta_of_isEtale_id_unconditional`,
`torIndep_and_isIso_theta_and_isIso_upperTimesXi_id_unconditional`,
`isPullback_and_torIndep_vert_comp_id_unconditional`), and `Sp` is not empty over an affine
locally Noetherian base (`nonempty_sp_unconditional`).

## References

* GL26 §7.2; Stacks Project, Tags 08IP, 08IR, 08F4, 08FA, 0D6D, 0E55.

## Tags

base change morphism, Tor independence, mates, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Inputs

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08IR**, proved: for a fibered Tor independent square of algebraic spaces with `f`
quasi-compact quasi-separated, the base change map is invertible on `D_qc`
(AxiomMath's `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`). -/
theorem tag08IR : Mates.Tag08IRInput B S hS := by
  intro X Y X' Y' f g f' g' sq hfqc hfqs hTor E hE
  exact isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS (sq := sq) (hfqc := hfqc)
    (hfqs := hfqs) (hTor := hTor) (E := E) (hE := hE)

/-- **A flat morphism is Tor independent of every morphism** (cf. Stacks 08IP), proved
(AxiomMath's `torIndependent_of_isFlat_left`). -/
theorem torIndependentOfFlat : Mates.TorIndependentOfFlatInput B S hS := by
  intro X Y' Y f g hf
  exact torIndependent_of_isFlat_left f g hf

/-- **Tor independence is symmetric** (Stacks 08IP), proved (AxiomMath's
`TorIndependent.symm`). -/
theorem torIndependentSymm : Mates.TorIndependentSymmInput B S hS := by
  intro F G H hF hG hH f g h
  exact TorIndependent.symm B S hS h

variable {B S hS} in
/-- **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`), first claim, unconditional: a
fibered square of algebraic spaces in which one of the two morphisms `f : X ⟶ Y`, `g : Y' ⟶ Y`
to its corner is flat is Tor independent (AxiomMath's `torIndependent_of_isFlat_left` and
`TorIndependent.symm`, Stacks 08IP). -/
@[paper GL26 "lem:fm_cube_locally_finite_tor_dimension" "(first claim)"]
theorem torIndependent_of_isFlat_or_isFlat {X Y' Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y' ⟶ Y) (h : IsFlat B S hS f.hom ∨ IsFlat B S hS g.hom) :
    TorIndependent X.2 Y'.2 Y.2 f.hom g.hom :=
  h.elim (torIndependent_of_isFlat_left f g) fun hg =>
    TorIndependent.symm B S hS (torIndependent_of_isFlat_left g f hg)

end Inputs

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {hZ : B.Contains (⊤_ Scheme.{u})}

section Square

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.20, (3) ⇒ (1)** (`lem:characterize_tor-independence`), unconditional: for a
fibered Tor independent square of quasi-compact quasi-separated algebraic spaces, the `^*`-`_*`
base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an
isomorphism (`Spaces.Mates.isIso_theta_of_torIndep` with its inputs proved). -/
@[paper GL26 "lem:characterize_tor-independence" "(3) ⇒ (1)"]
theorem isIso_theta_of_torIndep_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hTor : TorIndep p.hom q.hom) :
    IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (commSq_of_isPullback sq))
        :=
  isIso_theta_of_torIndep (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS)
    (compIsoAgree B S hS) sq hTor

/-- **Lemma 7.19** (`lem:etale_presen_bc`), unconditional: for a
fibered square of quasi-compact quasi-separated algebraic spaces with `q` étale, the `^*`-`_*`
base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an
isomorphism.  GL26's proof: `q` is étale, hence flat (AxiomMath's `isFlat_of_isEtale`), so the
fibered square is tor-independent by Lemma 6.10 (`lem:fm_cube_locally_finite_tor_dimension`,
first claim, `torIndependent_of_isFlat_or_isFlat`), and `θ_□` is an isomorphism by Stacks 08IR
(`isIso_theta_of_torIndep_unconditional`). -/
@[paper GL26 "lem:etale_presen_bc"]
theorem isIso_theta_of_isEtale_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hq : IsEtale B S hS q.hom.hom) :
    IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (commSq_of_isPullback sq))
        :=
  isIso_theta_of_torIndep_unconditional sq
    (torIndependent_of_isFlat_or_isFlat p.hom q.hom (Or.inr (isFlat_of_isEtale B S hS hq)))

/-- **Lemma 7.19, flat case**, unconditional: as `isIso_theta_of_isEtale_unconditional`, with `q`
flat (Lemma 6.10, first claim, and Stacks 08IR). -/
@[paper GL26 "lem:etale_presen_bc" "q flat"]
theorem isIso_theta_of_isFlat_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hq : IsFlat B S hS q.hom.hom) :
    IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (commSq_of_isPullback sq))
        :=
  isIso_theta_of_torIndep_unconditional sq
    (torIndependent_of_isFlat_or_isFlat p.hom q.hom (Or.inr hq))

/-- **Lemma 7.20, (1) ⇔ (2)** (`lem:characterize_tor-independence`), unconditional: for a
commutative square of quasi-compact quasi-separated algebraic spaces, `θ_□` is an isomorphism iff
the `_*`-`^×` base change map `ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*` is one
(`Spaces.Mates.isIso_theta_iff_isIso_upperTimesXi` with its inputs proved). -/
@[paper GL26 "lem:characterize_tor-independence" "(1) ⇔ (2) for any commutative square"]
theorem isIso_theta_iff_isIso_upperTimesXi_unconditional (sq : CommSq p' q' q p) :
    IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta sq) ↔
      IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).xi sq
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p)
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p')) :=
  isIso_theta_iff_isIso_upperTimesXi (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) sq

/-- **Lemma 7.20, (3) ⇒ (2)** (`lem:characterize_tor-independence`), unconditional: for a
fibered Tor independent square of quasi-compact quasi-separated algebraic spaces, `ξ_□` is an
isomorphism (`Spaces.Mates.isIso_upperTimesXi_of_torIndep` with its inputs proved). -/
@[paper GL26 "lem:characterize_tor-independence" "(3) ⇒ (2)"]
theorem isIso_upperTimesXi_of_torIndep_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hTor : TorIndep p.hom q.hom) :
    IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).xi (commSq_of_isPullback sq)
      (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p)
      (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p')) :=
  isIso_upperTimesXi_of_torIndep (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) (tag08IR B S hS)
    (compIsoAgree B S hS) sq hTor

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS hZ} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`), unconditional: for
commutative squares of quasi-compact quasi-separated algebraic spaces with invertible `^*`-`_*`
base change maps, `β_rect = (β_l Lh^*) ∘ (L(g')^* β_r)` under the pseudofunctorial
identifications (`Spaces.Mates.beta_vert_comp_qc` with its inputs proved). -/
@[paper GL26 "lem:upper_star_upper_cross_pastes_horizontally" "for squares with invertible θ"]
theorem beta_vert_comp_qc_unconditional (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    [IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta sl)]
    [IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta sr)]
    [IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (sl.vert_comp sr))] :
    (dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).beta (sl.vert_comp sr)
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f)
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'') =
      whiskerLeft (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f)
          ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pullComp g' g).hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).beta sr
          (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f)
          (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'))
          ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull g') ≫
        (Functor.associator _ _ _).hom ≫
        whiskerLeft ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull h)
          ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).beta sl
            (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f')
            (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'')) ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pullComp h' h).inv
          (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f'') :=
  beta_vert_comp_qc (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) sl sr

end Pasting

/-! ### Non-vacuity -/

/-- **`Sp` is not empty** over an affine, locally Noetherian base scheme (`Spaces.Mates.nonempty_sp`
with its input proved). -/
theorem nonempty_sp_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] : Nonempty (Sp B S hS hZ) :=
  nonempty_sp (affineQuasiSeparated B S hS) hZ

variable (X : Sp B S hS hZ)

/-- **Lemma 7.19 applies**, unconditional: the identity square on any object of `Sp`. -/
theorem isIso_theta_of_isEtale_id_unconditional :
    IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (commSq_of_isPullback (isPullback_id X))) :=
  isIso_theta_of_isEtale_id X (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS) (compIsoAgree B S
      hS)
    (torIndependentOfFlat B S hS) (torIndependentSymm B S hS)

/-- **Lemma 7.20 applies**, unconditional: for the identity square on any object of `Sp`, (3)
holds, hence (1) and (2). -/
theorem torIndep_and_isIso_theta_and_isIso_upperTimesXi_id_unconditional :
    TorIndep (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom ∧
      IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
        (commSq_of_isPullback (isPullback_id X))) ∧
      IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).xi
        (commSq_of_isPullback (isPullback_id X))
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X))
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X))) :=
  torIndep_and_isIso_theta_and_isIso_upperTimesXi_id X (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B
      S hS) (compIsoAgree B S hS)
    (torIndependentOfFlat B S hS) (tag0E55 B S hS)

end RelativeFM.SpacesVerified
