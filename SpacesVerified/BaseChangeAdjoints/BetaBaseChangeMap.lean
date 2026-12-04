/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.BaseChangeAdjoints.Lemma91
import SpacesVerified.Mates
import SpacesVerified.Conservative
import SpacesVerified.LP26Inputs
import SpacesVerified.Supported

/-!
# The `^*`-`^×` base change map is the base change map of Stacks 0E5D

Guisado Villalgordo–Lank (GL26), §7.2, **Lemma-Definition 7.15**
(`def:upper_star_upper_cross_bc`) and §9, **Lemma 9.1** (`lem:base_change_relative_formula`),
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`).

GL26 defines the base change morphism `β_{f,g} : L(g')^* f^× ⟶ (f')^× Lg^*` of a fibered square
as that of Stacks 0E5D.  `Spaces` renders it as the mate of `θ⁻¹` for the adjunctions
`Rf_* ⊣ f^×` (`Spaces.BaseChangeAdjoints.upperTimesBeta`, Lemma-Definition 7.15 (1)), with `θ`
the `^*`-`_*` base change map of `Mates.dqcPullPushData`; AxiomMath defines the map of 0E5D as
`quasicoherentDerivedRightAdjointBaseChangeMap`.  This file proves that they are equal and draws
the consequences.

## Main results

* `theta_eq_squareBaseChange`: `θ` of `dqcPullPushData` is AxiomMath's base change map on `D_qc`
  (Stacks 07A7);
* **`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`**: for a fibered square of
  quasi-compact quasi-separated algebraic spaces that is Tor independent, `β_{f,g}` is the base
  change map of Stacks 0E5D, as natural transformations; `isIso_upperTimesBeta_app_iff` is the
  componentwise consequence for invertibility;
* `etaleChartBaseChange_of_isProper`, `affineBaseChange_of_isProper`: for `f` proper, flat and
  of finite presentation, the two premises of the étale-chart criterion for `β_{f,g}` hold;
* **`isIso_upperTimesBeta_app_of_isProper_unconditional`**: GL26 Lemma 9.1 for `upperTimesBeta`,
  with all premises and inputs of the étale-chart criterion discharged;
* `betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap`: the morphism
  `β_{f,g}(𝒪_S)` inside `relativeDualBaseChange` (the map `θ_E` of Lemma 9.2) is the base change
  map of Stacks 0E5D at `𝒪_S`, followed by `(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`.

## Implementation notes

`theta_eq_squareBaseChange` (`θ` is AxiomMath's `squareBaseChange`) is proved from
`Mates.dqcPullPushData_theta_eq_dqcBaseChange_of_isPullback`.  The étale-chart criterion is
`Spaces.BaseChangeAdjoints.isIso_upperTimesBeta_app_of_etaleChartBaseChange`; its two premises
hold by `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper` (GL26 Lemma 9.1 for
the 0E5D map) and Stacks 0E5I (1) (`etaleChartBaseChange_of_isProper`,
`affineBaseChange_of_isProper`), and `isIso_upperTimesBeta_app_of_isProper_unconditional` is
`isIso_upperTimesBeta_app_of_etaleChartBaseChange` with
all its premises and inputs discharged.

### Proof

Both maps are mates of `θ⁻¹`: AxiomMath's `RightAdjointBaseChange.map` is
`mateEquiv adjF adjF' (inv θ)` (`rightAdjointBaseChange_map_eq_mateEquiv_inv`), the adjunctions
`Rf_* ⊣ f^×` of `Spaces` and AxiomMath are both `Adjunction.ofIsLeftAdjoint` of the same functor
(equal by definition), and the two `θ` agree by `theta_eq_squareBaseChange`.  The statements
are equalities of natural transformations whose two sides are compared by the kernel through
their definitions, and components are taken by `congrArg` (see
`Spaces/BaseChange/ThetaSquare.lean`, "Why the statements are spelled this way").

### Non-vacuity

`isIso_upperTimesBeta_app_of_isProper_unconditional_nonVacuity`: over an affine, locally
Noetherian base, the identity
square of the base space satisfies every hypothesis of
`isIso_upperTimesBeta_app_of_isProper_unconditional` and of
`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`.

## References

* GL26, §7.2, Lemma-Definition 7.15 (`def:upper_star_upper_cross_bc`); §9, Lemma 9.1
  (`lem:base_change_relative_formula`), Lemma 9.2 (`lem:base_change_relative_dualizing_complex`).
* Stacks Project, tags 07A7, 0E5D, 0E5I.

## Tags

base change, mate, right adjoint, upper cross functor, Tor independence, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChangeAdjoints
  RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements RelativeFM.Spaces.QuasiPerfectRest
  RelativeFM.SpacesVerified

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}
variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **`θ_□` of Lemma 2.13 is AxiomMath's base change map on `D_qc`** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`; Stacks 07A7): for a fibered square of quasi-compact
quasi-separated algebraic spaces, the `^*`-`_*` base change map of `dqcPullPushData` is AxiomMath's
`squareBaseChange` (`quasicoherentDerivedBaseChange`), with all inputs discharged. -/
theorem theta_eq_squareBaseChange (sq : IsPullback q'.hom p'.hom p.hom q.hom) :
    (dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (commSq_of_isPullback sq) =
      squareBaseChange hZ sq X.property.1 X.property.2 Z.property.2 Z'.property.1
        Z'.property.2 :=
  (dqcPullPushData_theta_eq_dqcBaseChange_of_isPullback (tag08F4 B S hS) (tag08FA B S hS)
    (compIsoAgree B S hS) sq).trans rfl

/-- **The `^*`-`^×` base change map is the base change map of Stacks 0E5D** (GL26
Lemma-Definition 7.15, `def:upper_star_upper_cross_bc`): for a fibered square
`q' ≫ p = p' ≫ q` of quasi-compact quasi-separated algebraic spaces with `X` and `Z'` Tor
independent over `Z`, `upperTimesBeta` (the mate of `θ⁻¹` for `Rp_* ⊣ p^×`, `Rp'_* ⊣ (p')^×`) is
AxiomMath's `quasicoherentDerivedRightAdjointBaseChangeMap`, as natural transformations
`p^× ⋙ L(q')^* ⟶ Lq^* ⋙ (p')^×` of functors `D_qc(Z) ⥤ D_qc(X')`. -/
theorem upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap
    (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hθ : IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (commSq_of_isPullback sq)))
    (hTor : TorIndependent X.obj.2 Z'.obj.2 Z.obj.2 p.hom.hom q.hom.hom) :
    upperTimesBeta (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) sq hθ =
      quasicoherentDerivedRightAdjointBaseChangeMap hZ sq X.property.1 X.property.2
        Z.property.2 Z'.property.1 Z'.property.2 hTor := by
  have := isIso_squareBaseChange hZ sq X.property.1 X.property.2 Z.property.2 Z'.property.1
    Z'.property.2 hTor
  have hinv : inv ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (commSq_of_isPullback sq)) =
      inv (squareBaseChange hZ sq X.property.1 X.property.2 Z.property.2 Z'.property.1
        Z'.property.2) :=
    IsIso.inv_eq_of_hom_inv_id (by
      rw [theta_eq_squareBaseChange sq]; exact @IsIso.hom_inv_id _ _ _ _ _ this)
  exact (congrArg (mateEquiv (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p)
    (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p')) hinv).trans
      (rightAdjointBaseChange_map_eq_mateEquiv_inv
        (squareAdjF hZ X.property.1 X.property.2 Z.property.2)
        (squareAdjF' hZ sq X.property.1 X.property.2 Z.property.2 Z'.property.1 Z'.property.2)
        (squareAdjG hZ Z.property.2 Z'.property.1 Z'.property.2)
        (squareAdjG' hZ sq X.property.1 X.property.2 Z.property.2 Z'.property.1 Z'.property.2)
        (squareBaseChange hZ sq X.property.1 X.property.2 Z.property.2 Z'.property.1
          Z'.property.2)).symm

/-- Componentwise form of `upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`:
`β_□(E)` is invertible if and only if the base change map of Stacks 0E5D is invertible at `E`. -/
theorem isIso_upperTimesBeta_app_iff (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hθ : IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (commSq_of_isPullback sq)))
    (hTor : TorIndependent X.obj.2 Z'.obj.2 Z.obj.2 p.hom.hom q.hom.hom)
    (E : (Spaces.Dqc Z.obj).FullSubcategory) :
    IsIso ((upperTimesBeta (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) sq hθ).app E) ↔
      IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sq X.property.1 X.property.2
        Z.property.2 Z'.property.1 Z'.property.2 hTor).app E) :=
  iff_of_eq (congrArg
    (fun t : upperTimes (tag08FA B S hS) (tag0E55 B S hS) p ⋙
        (dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull q' ⟶
      (dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull q ⋙
        upperTimes (tag08FA B S hS) (tag0E55 B S hS) p' => IsIso (NatTrans.app t E))
    (upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap sq hθ hTor))

/-- **The premise `EtaleChartBaseChange` of `isIso_upperTimesBeta_app_of_etaleChartBaseChange` holds
for `f` proper, flat and of finite
presentation** (GL26 Lemma 2.23, `lem:neeman188`, second part, case (1), in the form used by
Lemma 9.1): the base change `f_T` of `f` to a Noetherian `T` is proper, flat and of finite
presentation, an affine `U` étale over `T` is Noetherian, and
`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper` applies to the square
over `v : U ⟶ T`. -/
theorem etaleChartBaseChange_of_isProper {Y X : Sp B S hS hZ} (f : Y ⟶ X)
    (hf : IsProper B S hS f.hom.hom) (hfl : IsFlat B S hS f.hom.hom)
    (hfp : IsFinitePresentation B S hS f.hom.hom) :
    EtaleChartBaseChange (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f := by
  intro T YT U YU t t' fT v v' fU sqT hTN hU hv sq hθ E
  have hfT : IsProper B S hS fT.hom.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqT hf
  have hfTfl : IsFlat B S hS fT.hom.hom := isFlat_of_isPullback' sqT hfl
  have hfTfp : IsFinitePresentation B S hS fT.hom.hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sqT hfp
  have hUN : IsNoetherian B S hS hZ U.obj.1 :=
    ⟨U.property.1, U.property.2, isLocallyNoetherian_of_isLocallyOfFiniteType B S hS U.obj.2
      T.obj.2 v.hom.hom (isLocallyOfFiniteType_of_isEtale' B S hS _ hv) hTN.2.2⟩
  exact (isIso_upperTimesBeta_app_iff sq hθ (torIndependent_of_isFlat_left fT.hom v.hom hfTfl)
    E).mpr (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper hZ sq hTN hUN hfT
        hfTfl hfTfp E)

/-- **The premise `AffineBaseChange` of `isIso_upperTimesBeta_app_of_etaleChartBaseChange` holds for
`f` proper, flat and of finite
presentation** (Stacks 0E5I (1), AxiomMath's
`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat`, applied to the base change
of `f` to the affine `U`). -/
theorem affineBaseChange_of_isProper {Y X : Sp B S hS hZ} (f : Y ⟶ X)
    (hf : IsProper B S hS f.hom.hom) (hfl : IsFlat B S hS f.hom.hom)
    (hfp : IsFinitePresentation B S hS f.hom.hom) :
    AffineBaseChange (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f := by
  intro U YU W YW s s' fU c c' fW sqU hU hW sq hθ E
  have hfU : IsProper B S hS fU.hom.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqU hf
  have hfUfl : IsFlat B S hS fU.hom.hom := isFlat_of_isPullback' sqU hfl
  have hfUfp : IsFinitePresentation B S hS fU.hom.hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sqU hfp
  exact (isIso_upperTimesBeta_app_iff sq hθ (torIndependent_of_isFlat_left fU.hom c.hom hfUfl)
    E).mpr (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat hZ sq hfU hfUfl
      hfUfp hU hW E)

/-- **Lemma 9.1** (`lem:base_change_relative_formula`), for `upperTimesBeta`, unconditionally: in a
fibered square of quasi-compact quasi-separated algebraic spaces `g' : Y' ⟶ Y`, `f' : Y' ⟶ X'`,
`f : Y ⟶ X`, `g : X' ⟶ X` with `X`, `X'` Noetherian and `f` proper, flat and of finite
presentation, the base change morphism `β_{f,g}(E) : L(g')^* f^× E ⟶ (f')^× Lg^* E` is an
isomorphism for every `E ∈ D_qc(X)`
(`Spaces.BaseChangeAdjoints.isIso_upperTimesBeta_app_of_etaleChartBaseChange` with its premises,
`etaleChartBaseChange_of_isProper` and `affineBaseChange_of_isProper`, and its inputs
discharged).  The hypothesis `hθ` holds for every such square (Stacks 08IR,
`isIso_theta_of_torIndep_unconditional`); it is the instance under which `upperTimesBeta` is
defined.  (`f^× ≅ f^!` for proper `f`, Lemma 2.22.) -/
@[paper GL26 "lem:base_change_relative_formula" "for β of Lemma-Definition 7.15"]
theorem isIso_upperTimesBeta_app_of_isProper_unconditional {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶ X} {g
    : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g'.hom f'.hom f.hom g.hom)
    (hXN : IsNoetherian B S hS hZ X.obj.1) (hX'N : IsNoetherian B S hS hZ X'.obj.1)
    (hf : IsProper B S hS f.hom.hom) (hfl : IsFlat B S hS f.hom.hom)
    (hfp : IsFinitePresentation B S hS f.hom.hom)
    (hθ : IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (commSq_of_isPullback sq)))
    (E : (Spaces.Dqc X.obj).FullSubcategory) :
    IsIso ((upperTimesBeta (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) sq hθ).app E) :=
  isIso_upperTimesBeta_app_of_etaleChartBaseChange (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S
      hS) (tag08IR B S hS)
    (compIsoAgree B S hS) (torIndependentOfFlat B S hS) (quasiCompactSource B S hS)
    (affineQuasiSeparatedYoneda B S hS) (flatPullbackExact B S hS) (flatPullbackSupport B S hS)
    (supportEmpty B S hS) (tag06UQ B S hS) sq hXN hX'N hfl
    (etaleChartBaseChange_of_isProper f hf hfl hfp) (affineBaseChange_of_isProper f hf hfl hfp)
    hθ E

/-- **The base change morphism inside Lemma 9.2 is that of Stacks 0E5D** (GL26 Lemma 9.2,
`lem:base_change_relative_dualizing_complex`, `eq:base_change_relative_dual`): `betaStructure`,
the morphism `L(g')^* f^×𝒪_S ⟶ (f')^×𝒪_{S'}` from which `relativeDualBaseChange` (the morphism
`θ_E` of Lemma 9.2) is built, is the base change map of Stacks 0E5D at `𝒪_S` followed by
`(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`, for every Tor independent fibered square of quasi-compact
quasi-separated algebraic spaces. -/
theorem betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap
    {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (sq : IsPullback g'.hom f'.hom f.hom g.hom)
    (hθ : IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (commSq_of_isPullback sq)))
    (hTor : TorIndependent Y.obj.2 X'.obj.2 X.obj.2 f.hom.hom g.hom.hom) :
    betaStructure (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) sq hθ =
      (quasicoherentDerivedRightAdjointBaseChangeMap hZ sq Y.property.1 Y.property.2
        X.property.2 X'.property.1 X'.property.2 hTor).app (structureQcObj X.obj) ≫
      (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f').map
        (pullStructureQcIso (tag08F4 B S hS) g.hom).hom :=
  congrArg
    (fun t : upperTimes (tag08FA B S hS) (tag0E55 B S hS) f ⋙
        (dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull g' ⟶
      (dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull g ⋙
        upperTimes (tag08FA B S hS) (tag0E55 B S hS) f' =>
      NatTrans.app t (structureQcObj X.obj) ≫
        (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f').map
          (pullStructureQcIso (tag08F4 B S hS) g.hom).hom)
    (upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap sq hθ hTor)

variable (B S hS) in
/-- **Non-vacuity** of `isIso_upperTimesBeta_app_of_isProper_unconditional` and of
`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`: over an affine, locally
Noetherian base scheme `S`, the base space is a Noetherian object `X` of `Sp`, `𝟙 X` is proper,
flat and of finite presentation, the identity square is fibered and Tor independent with
invertible `θ`, and the conclusion of `isIso_upperTimesBeta_app_of_isProper_unconditional` holds at
every `E`. -/
theorem isIso_upperTimesBeta_app_of_isProper_unconditional_nonVacuity (hZ : B.Contains (⊤_
    Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (X : Sp B S hS hZ) (sq : IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
        (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom)
      (hθ : IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
        (commSq_of_isPullback sq))),
      IsNoetherian B S hS hZ X.obj.1 ∧ IsProper B S hS (𝟙 X : X ⟶ X).hom.hom ∧
      IsFlat B S hS (𝟙 X : X ⟶ X).hom.hom ∧ IsFinitePresentation B S hS (𝟙 X : X ⟶ X).hom.hom ∧
      TorIndependent X.obj.2 X.obj.2 X.obj.2 (𝟙 X : X ⟶ X).hom.hom (𝟙 X : X ⟶ X).hom.hom ∧
      ∀ E : (Spaces.Dqc X.obj).FullSubcategory,
        IsIso ((upperTimesBeta (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) sq hθ).app
          E) := by
  obtain ⟨-, hN, hp, hfl, hfp, -⟩ :=
      isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity B S hS hZ
  let X : Sp B S hS hZ := ⟨baseSpace B S hS, hN.1, hN.2.1⟩
  have sq : IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
      (𝟙 X : X ⟶ X).hom := IsPullback.of_id_fst
  have hTor : TorIndependent X.obj.2 X.obj.2 X.obj.2 (𝟙 X : X ⟶ X).hom.hom
      (𝟙 X : X ⟶ X).hom.hom := torIndependent_of_isFlat_left (𝟙 X : X ⟶ X).hom _ hfl
  have hθ := isIso_theta_of_torIndep_unconditional sq hTor
  exact ⟨X, sq, hθ, hN, hp, hfl, hfp, hTor, fun E =>
    isIso_upperTimesBeta_app_of_isProper_unconditional sq hN hN hp hfl hfp hθ E⟩

end RelativeFM.SpacesVerified.BaseChangeAdjoints

#print axioms RelativeFM.SpacesVerified.BaseChangeAdjoints.theta_eq_squareBaseChange
open RelativeFM.SpacesVerified.BaseChangeAdjoints in
#print axioms upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap
#print axioms RelativeFM.SpacesVerified.BaseChangeAdjoints.isIso_upperTimesBeta_app_iff
#print axioms RelativeFM.SpacesVerified.BaseChangeAdjoints.etaleChartBaseChange_of_isProper
#print axioms RelativeFM.SpacesVerified.BaseChangeAdjoints.affineBaseChange_of_isProper
open RelativeFM.SpacesVerified.BaseChangeAdjoints in
#print axioms isIso_upperTimesBeta_app_of_isProper_unconditional
open RelativeFM.SpacesVerified.BaseChangeAdjoints in
#print axioms betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap
open RelativeFM.SpacesVerified.BaseChangeAdjoints in
#print axioms isIso_upperTimesBeta_app_of_isProper_unconditional_nonVacuity
