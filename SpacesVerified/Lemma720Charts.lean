/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BoxGeneration.Lemma54
import Spaces.Mates.TorConverse
import Spaces.RelPerfect.Locality
import SpacesVerified.Conservative
import SpacesVerified.LP26Inputs
import SpacesVerified.Lemma720Affine
import SpacesVerified.Mates
import SpacesVerified.Supported
import StacksFrontier.AlgebraicGeometry.Spaces.FibreDegreeStratification
import StacksFrontier.AlgebraicGeometry.Spaces.SeparationMorphismProperties

/-!
# GL26 Lemma 7.20, (1) ⟹ (3), unconditional

Guisado Villalgordo–Lank (GL26), **Lemma 7.20** (`lem:characterize_tor-independence`),
(1) ⟹ (3): for a fibered square `X' = X ×_Z Z'` of quasi-compact quasi-separated algebraic spaces,
if the `^*`-`_*` base change map `θ_□` is invertible, then `X` and `Z'` are Tor independent over `Z`
(`torIndep_of_isIso_theta_unconditional`; it applies, `torIndep_of_isIso_theta_nonVacuity`).

It is `Spaces.Mates.torIndep_of_isIso_theta_of_chartData` with its three open steps proved:

* the charts of GL26's proof (diagram `eq:cube_affine_reduction` and the two reductions after it),
  `charts_unconditional : Spaces.Mates.ChartsStatement B S hS hZ`, constructed below;
* Lank 2026c, Proposition 1.4 (`essentialDensity_unconditional`, from `Mates.essentialDensity`
  with its inputs discharged);
* the affine case, Lipman's Lemma 3.10.3.1 (`Lemma720Affine.affineLipman_unconditional`).

## Main results

* `spMk`: An object of `Sp` built from an algebraic space and its quasi-compactness and
  quasi-separatedness.
* `isQcqs_pullback`: The fibre product in `AlgebraicSpaces` of two morphisms of `Sp` is
  quasi-compact and quasi-separated (Stacks …
* `spPullback`: The fibre product of two morphisms of `Sp`, as an object of `Sp`.
* `isQcqs_representedSpace`: An affine object of the site represents an object of `Sp`.
* `isSeparated_of_isPullback`: A base change of a separated morphism of algebraic spaces is
  separated (Stacks 03KL (1)): for …
* `exists_chart`: An affine étale surjective chart of an object of `Sp` (Stacks 03H0), as a morphism
  of `Sp`.
* `exists_yoneda_map`: A morphism of `Sp` between represented spaces comes from a morphism of the
  site (Yoneda).
* `charts_unconditional`: The charts of GL26's proof of Lemma 7.20, (1) ⟹ (3)
  (`lem:characterize_tor-independence`).
* `essentialDensity_unconditional`: Lank 2026c, Proposition 1.4 (as used in GL26's proof of Lemma
  7.20, (1) ⟹ (3)).
* `torIndep_of_isIso_theta_unconditional`: Lemma 7.20, (1) ⟹ (3)
  (`lem:characterize_tor-independence`).
* `tfae_isIso_theta_isIso_upperTimesXi_torIndep_unconditional`: Lemma 7.20
  (`lem:characterize_tor-independence`).
* `torIndep_of_isIso_theta_nonVacuity`: Non-vacuity of Lemma 7.20, (1) ⟹ (3).
* `torIndepOfIsIsoThetaStatement_holds`: Lemma 7.20, (1) ⟹ (3)
  (`lem:characterize_tor-independence`).
* `isPullback_and_torIndep_vert_comp_unconditional`: Lemma 7.21 (1) (`lem:tor-independence_pastes`).
* `isPullback_and_torIndep_and_beta_vert_comp_unconditional`: Lemma 7.21
  (`lem:tor-independence_and_beta_pasting`).
* `isPullback_and_torIndep_vert_comp_id_unconditional`: Lemma 7.21 applies.

## Construction

1. An affine étale surjective chart `c : W = h_{W₀} ⟶ Z` (Stacks 03H0, `Z` quasi-compact;
   `RelPerfect.exists_affine_etale_chart`).
2. `PX = X ×_Z W`, `PY = Z' ×_Z W`, `XW = X' ×_{Z'} PY`, with `XW = PX ×_W PY` by pasting
   (Mathlib's `IsPullback.paste_horiz`, `IsPullback.of_right`).  Fibre products of quasi-compact
   quasi-separated spaces over a quasi-separated one are quasi-compact quasi-separated
   (`BoxGeneration.pullback_isQcqs`: Stacks 073B, discharged).
3. Étale and surjective are stable under base change (AxiomMath's `isEtale_of_isPullback`,
   `isSurjective_of_isPullback`); `c` is separated because `W` is an affine scheme (AxiomMath's
   `isSeparated_of_scheme_isSeparated`), hence so is its base change `s : PX ⟶ X` (Stacks 03KL,
   AxiomMath's `isSeparated_pullback`).
4. Affine étale surjective charts `u : U ⟶ PX`, `v : V ⟶ PY`; `uw`, `vw` are the morphisms of the
   site with `yoneda.map uw = u ≫ pW` (Yoneda).
5. `XV = XW ×_{PY} V`, `U' = U ×_{PX} XV`, and `U' = U ×_W V` by pasting.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Lemma720Charts

open RelativeFM.Spaces RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- An object of `Sp` built from an algebraic space and its quasi-compactness and
quasi-separatedness. -/
abbrev spMk (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) : Sp B S hS hZ :=
  ⟨X, hqc, hqs⟩

/-- The fibre product in `AlgebraicSpaces` of two morphisms of `Sp` is quasi-compact and
quasi-separated (Stacks 073B, `BoxGeneration.pullback_isQcqs` with its inputs discharged). -/
theorem isQcqs_pullback {Y₁ Y₂ T : Sp B S hS hZ} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T) :
    IsQcqs hZ (pullback f₁.hom f₂.hom) :=
  BoxGeneration.pullback_isQcqs f₁.hom f₂.hom hZ (tag073B B S hS) (tag073BTwo B S hS)
    (quasiCompactSource B S hS) T.property.2 Y₁.property.1 Y₁.property.2 Y₂.property.1
    Y₂.property.2

/-- The fibre product of two morphisms of `Sp`, as an object of `Sp`. -/
abbrev spPullback {Y₁ Y₂ T : Sp B S hS hZ} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T) : Sp B S hS hZ :=
  ⟨pullback f₁.hom f₂.hom, isQcqs_pullback hZ f₁ f₂⟩

/-- An affine object of the site represents an object of `Sp`. -/
theorem isQcqs_representedSpace (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQcqs hZ (Supported.representedSpace T₀) :=
  have h := Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS) hZ T₀ hT₀
  ⟨h.1, h.2.1⟩

/-- A base change of a separated morphism of algebraic spaces is separated (Stacks 03KL (1)):
for `sq : P = X ×_Z Y` with `f : X ⟶ Z` separated, the projection `b : P ⟶ Y` is separated
(AxiomMath's `isSeparated_pullback`). -/
theorem isSeparated_of_isPullback {P X Y Z : AlgebraicSpaces B S hS}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) (hf : IsSeparated B S hS f.hom) :
    IsSeparated B S hS b.hom := by
  have sq' : IsPullback a.hom b.hom f.hom g.hom := AlgebraicSpaces.isPullback_hom _ _ _ sq
  have hsnd := sq'.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback f.hom g.hom)
  rw [← hsnd]
  exact isSeparated_comp B S hS _ _
    (isSeparated_of_isIso B S hS
      (sq'.isoIsPullback _ _ (IsPullback.of_hasPullback f.hom g.hom)).hom)
    (isSeparated_pullback B S hS f.hom g.hom hf)

/-- An affine étale surjective chart of an object of `Sp` (Stacks 03H0), as a morphism of `Sp`. -/
theorem exists_chart (X : Sp B S hS hZ) :
    ∃ (U₀ : BigFppfOver B S hS) (hU₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀))
      (u : (⟨Supported.representedSpace U₀, isQcqs_representedSpace hZ U₀ hU₀⟩ :
        Sp B S hS hZ) ⟶ X),
      IsEtale B S hS u.hom.hom ∧ IsSurjective B S hS u.hom.hom := by
  obtain ⟨U₀, u, hU₀, het, hsurj⟩ := RelPerfect.exists_affine_etale_chart X.obj X.property.1
  exact ⟨U₀, hU₀, ObjectProperty.homMk u, het, hsurj⟩

/-- A morphism of `Sp` between represented spaces comes from a morphism of the site (Yoneda). -/
theorem exists_yoneda_map {U₀ W₀ : BigFppfOver B S hS} {hU : IsQcqs hZ (Supported.representedSpace
  U₀)}
    {hW : IsQcqs hZ (Supported.representedSpace W₀)}
    (f : (⟨Supported.representedSpace U₀, hU⟩ : Sp B S hS hZ) ⟶
      ⟨Supported.representedSpace W₀, hW⟩) :
    ∃ uw : U₀ ⟶ W₀, f.hom.hom = yoneda.map uw :=
  ⟨Yoneda.fullyFaithful.preimage f.hom.hom, (Yoneda.fullyFaithful.map_preimage _).symm⟩

/-- **The charts of GL26's proof of Lemma 7.20, (1) ⟹ (3)** (`lem:characterize_tor-independence`),
unconditional: every fibered square of quasi-compact quasi-separated algebraic spaces carries
`ChartData` (module docstring). -/
theorem charts_unconditional : ChartsStatement B S hS hZ := by
  intro X' X Z' Z p q p' q' sq
  -- 1. the chart `c : W ⟶ Z`
  obtain ⟨W₀, affW, c, c_etale, c_surj⟩ := exists_chart hZ Z
  have hW := isQcqs_representedSpace hZ W₀ affW
  have c_sep : IsSeparated B S hS c.hom.hom :=
    isSeparated_of_scheme_isSeparated B S hS (inferInstance) c.hom.hom
  -- 2. `PX = X ×_Z W`, `PY = Z' ×_Z W`
  let PX := spPullback hZ p c
  let s : PX ⟶ X := ObjectProperty.homMk (pullback.fst p.hom c.hom)
  let pW : PX ⟶ ⟨Supported.representedSpace W₀, hW⟩ :=
    ObjectProperty.homMk (pullback.snd p.hom c.hom)
  have sqX : IsPullback s.hom pW.hom p.hom c.hom := IsPullback.of_hasPullback p.hom c.hom
  let PY := spPullback hZ q c
  let t : PY ⟶ Z' := ObjectProperty.homMk (pullback.fst q.hom c.hom)
  let qW : PY ⟶ ⟨Supported.representedSpace W₀, hW⟩ :=
    ObjectProperty.homMk (pullback.snd q.hom c.hom)
  have sqY : IsPullback t.hom qW.hom q.hom c.hom := IsPullback.of_hasPullback q.hom c.hom
  -- `XW = X' ×_{Z'} PY`
  let XW := spPullback hZ p' t
  let g₁ : XW ⟶ X' := ObjectProperty.homMk (pullback.fst p'.hom t.hom)
  let f₀ : XW ⟶ PY := ObjectProperty.homMk (pullback.snd p'.hom t.hom)
  have sq₁ : IsPullback g₁.hom f₀.hom p'.hom t.hom := IsPullback.of_hasPullback p'.hom t.hom
  have hcond : (g₁.hom ≫ q'.hom) ≫ p.hom = (f₀.hom ≫ qW.hom) ≫ c.hom := by
    rw [Category.assoc, sq.w, ← Category.assoc, sq₁.w, Category.assoc, sqY.w, Category.assoc]
  let g₂ : XW ⟶ PX := ObjectProperty.homMk (pullback.lift _ _ hcond)
  have hg₂s : g₂.hom ≫ s.hom = g₁.hom ≫ q'.hom := pullback.lift_fst _ _ _
  have hg₂pW : g₂.hom ≫ pW.hom = f₀.hom ≫ qW.hom := pullback.lift_snd _ _ _
  have cube : g₁ ≫ q' = g₂ ≫ s := ObjectProperty.hom_ext _ hg₂s.symm
  have sqW : IsPullback g₂.hom f₀.hom pW.hom qW.hom := by
    have outer : IsPullback (g₂.hom ≫ s.hom) f₀.hom p.hom (qW.hom ≫ c.hom) := by
      rw [hg₂s, ← sqY.w]
      exact sq₁.paste_horiz sq
    exact IsPullback.of_right outer hg₂pW sqX
  -- 3. étale, surjective, separated
  have s_etale : IsEtale B S hS s.hom.hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sqX.flip c_etale
  have s_sep : IsSeparated B S hS s.hom.hom := isSeparated_of_isPullback sqX.flip c_sep
  have t_etale : IsEtale B S hS t.hom.hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sqY.flip c_etale
  -- 4. the charts `u : U ⟶ PX`, `v : V ⟶ PY`
  obtain ⟨U₀, affU, u, u_etale, u_surj⟩ := exists_chart hZ PX
  obtain ⟨V₀, affV, v, v_etale, v_surj⟩ := exists_chart hZ PY
  obtain ⟨uw, hu⟩ := exists_yoneda_map hZ (u ≫ pW)
  obtain ⟨vw, hv⟩ := exists_yoneda_map hZ (v ≫ qW)
  -- 5. `XV = XW ×_{PY} V`, `U' = U ×_{PX} XV`
  let XV := spPullback hZ f₀ v
  let gV : XV ⟶ XW := ObjectProperty.homMk (pullback.fst f₀.hom v.hom)
  let pV : XV ⟶ _ := ObjectProperty.homMk (pullback.snd f₀.hom v.hom)
  have sqV : IsPullback gV.hom pV.hom f₀.hom v.hom := IsPullback.of_hasPullback f₀.hom v.hom
  let U' := spPullback hZ u (gV ≫ g₂)
  let q₀ : U' ⟶ _ := ObjectProperty.homMk (pullback.fst u.hom (gV ≫ g₂).hom)
  let pU : U' ⟶ XV := ObjectProperty.homMk (pullback.snd u.hom (gV ≫ g₂).hom)
  have sqT : IsPullback q₀.hom pU.hom u.hom (gV ≫ g₂).hom :=
    IsPullback.of_hasPullback u.hom (gV ≫ g₂).hom
  have sqD : IsPullback q₀.hom (pU ≫ pV).hom (u ≫ pW).hom (v ≫ qW).hom :=
    (sqT.flip.paste_horiz (sqV.paste_horiz sqW).flip).flip
  exact ⟨
    { W₀ := W₀, affW := affW, hW := hW, c := c, c_etale := c_etale, c_surj := c_surj,
      PX := PX, s := s, pW := pW, sqX := sqX, s_etale := s_etale, s_sep := s_sep,
      PY := PY, t := t, qW := qW, sqY := sqY, t_etale := t_etale,
      XW := XW, g₁ := g₁, g₂ := g₂, f₀ := f₀, sq₁ := sq₁, sqW := sqW, cube := cube,
      U₀ := U₀, affU := affU, hU := _, uw := uw, u := u, u_etale := u_etale, u_surj := u_surj,
      us_etale := isEtale_comp B S hS u_etale s_etale, hu := hu,
      V₀ := V₀, affV := affV, hV := _, vw := vw, v := v, v_etale := v_etale, v_surj := v_surj,
      vt_etale := isEtale_comp B S hS v_etale t_etale, hv := hv,
      XV := XV, gV := gV, pV := pV, sqV := sqV,
      U' := U', q₀ := q₀, pU := pU, sqT := sqT, sqD := sqD }⟩

/-- **Lank 2026c, Proposition 1.4** (as used in GL26's proof of Lemma 7.20, (1) ⟹ (3)),
unconditional: `Spaces.Mates.essentialDensity` with its inputs proved. -/
theorem essentialDensity_unconditional :
    EssentialDensityStatement hZ (tag08F4 B S hS) (tag08FA B S hS) :=
  essentialDensity hZ (tag08IR B S hS) (compIsoAgree B S hS) (torIndependentOfFlat B S hS)
    (torIndependentSymm B S hS) (supportEmpty B S hS) (tag08F4 B S hS) (tag08FA B S hS)
    (tag06UQ B S hS) (flatPullbackExact B S hS) (flatPullbackSupport B S hS)

section Square

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.20, (1) ⟹ (3)** (`lem:characterize_tor-independence`), unconditional: for a
fibered square `X' = X ×_Z Z'` of quasi-compact quasi-separated algebraic spaces, if the `^*`-`_*`
base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an
isomorphism, then `X` and `Z'` are Tor independent over `Z`
(`Spaces.Mates.torIndep_of_isIso_theta_of_chartData` with charts, Lank 2026c Prop 1.4, the affine
case and
its inputs proved). -/
@[paper GL26 "lem:characterize_tor-independence" "(1) ⇒ (3)"]
theorem torIndep_of_isIso_theta_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hθ : IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (commSq_of_isPullback sq))) :
    TorIndep p.hom q.hom :=
  torIndep_of_isIso_theta_of_chartData hZ (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS)
    (compIsoAgree B S hS) (torIndependentOfFlat B S hS) (torIndependentSymm B S hS)
    (essentialDensity_unconditional hZ) (Lemma720Affine.affineLipman_unconditional hZ) sq
    (charts_unconditional hZ sq).some hθ

/-- **Lemma 7.20** (`lem:characterize_tor-independence`), unconditional.  For a fibered square of
quasi-compact quasi-separated algebraic spaces, the following are equivalent: (1) the `^*`-`_*`
base change morphism `θ_□` is an isomorphism; (2) the `_*`-`^×` base change morphism `ξ_□`
(`Mates.upperTimesXi`, Definition 7.14) is an isomorphism; (3) the square is Tor independent.
(1) ⇔ (2): `isIso_theta_iff_isIso_upperTimesXi_unconditional`; (1) ⇒ (3):
`torIndep_of_isIso_theta_unconditional`; (3) ⇒ (1): `isIso_theta_of_torIndep_unconditional`. -/
@[paper GL26 "lem:characterize_tor-independence"]
theorem tfae_isIso_theta_isIso_upperTimesXi_torIndep_unconditional
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) :
    List.TFAE
      [IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (commSq_of_isPullback
          sq)),
        IsIso (upperTimesXi (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS)
          (commSq_of_isPullback sq)),
        TorIndep p.hom q.hom] := by
  tfae_have 1 ↔ 2 := isIso_theta_iff_isIso_upperTimesXi_unconditional (commSq_of_isPullback sq)
  tfae_have 1 → 3 := torIndep_of_isIso_theta_unconditional hZ sq
  tfae_have 3 → 1 := isIso_theta_of_torIndep_unconditional sq
  tfae_finish

end Square

/-- **Non-vacuity of Lemma 7.20, (1) ⟹ (3)**: its hypotheses hold for the identity square on
any object of `Sp` (`θ` is invertible there by Lemma 7.19,
`isIso_theta_of_isEtale_id_unconditional`). -/
theorem torIndep_of_isIso_theta_nonVacuity (X : Sp B S hS hZ) :
    TorIndep (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom :=
  torIndep_of_isIso_theta_unconditional hZ (isPullback_id X)
      (isIso_theta_of_isEtale_id_unconditional X)

end RelativeFM.SpacesVerified.Lemma720Charts

/-! ### Lemma 7.21, unconditional -/

namespace RelativeFM.SpacesVerified

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates RelativeFM.Spaces RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {hZ : B.Contains (⊤_ Scheme.{u})}

variable (hZ) in
/-- **Lemma 7.20, (1) ⟹ (3)** (`lem:characterize_tor-independence`) as the premise
`Mates.TorIndepOfIsIsoThetaStatement` of Lemma 7.21 (1): for a fibered square of quasi-compact
quasi-separated algebraic spaces whose `^*`-`_*` base change map `θ_□` is invertible, the square
is Tor independent (`Lemma720Charts.torIndep_of_isIso_theta_unconditional`). -/
theorem torIndepOfIsIsoThetaStatement_holds :
    TorIndepOfIsIsoThetaStatement hZ (tag08F4 B S hS) (tag08FA B S hS) :=
  fun sq hθ => Lemma720Charts.torIndep_of_isIso_theta_unconditional hZ sq hθ

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS hZ} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.21 (1)** (`lem:tor-independence_pastes`), unconditional: if the two
squares of a horizontal pasting of algebraic spaces are fibered and Tor independent, so is the
outer rectangle (`Spaces.Mates.isPullback_and_torIndep_vert_comp` with Lemma 7.20, (1) ⟹ (3) and
its inputs proved). -/
@[paper GL26 "lem:tor-independence_pastes"]
theorem isPullback_and_torIndep_vert_comp_unconditional
    (sl : IsPullback g'.hom f''.hom f'.hom h'.hom) (sr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : TorIndep f'.hom h'.hom) (hr : TorIndep f.hom h.hom) :
    IsPullback (g' ≫ g).hom f''.hom f.hom (h' ≫ h).hom ∧ TorIndep f.hom (h' ≫ h).hom :=
  Mates.isPullback_and_torIndep_vert_comp (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS)
      (compIsoAgree B S hS)
    (torIndepOfIsIsoThetaStatement_holds hZ) sl sr hl hr

/-- **Lemma 7.21** (`lem:tor-independence_and_beta_pasting`), unconditional: for a horizontal
pasting of two fibered Tor independent squares of quasi-compact quasi-separated algebraic spaces,
(1) the outer rectangle is fibered and Tor independent; (2) `θ_l`, `θ_r`, `θ_rect` are invertible
and `β_rect = (β_l Lh^*) ∘ (L(g')^* β_r)` (`Spaces.Mates.isPullback_and_torIndep_and_beta_vert_comp`
with its inputs proved). -/
@[paper GL26 "lem:tor-independence_and_beta_pasting"]
theorem isPullback_and_torIndep_and_beta_vert_comp_unconditional
    (sl : IsPullback g'.hom f''.hom f'.hom h'.hom) (sr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : TorIndep f'.hom h'.hom) (hr : TorIndep f.hom h.hom) :
    (IsPullback (g' ≫ g).hom f''.hom f.hom (h' ≫ h).hom ∧ TorIndep f.hom (h' ≫ h).hom) ∧
      ∃ (_ : IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
          (commSq_of_isPullback sl)))
        (_ : IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
          (commSq_of_isPullback sr)))
        (_ : IsIso ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
          ((commSq_of_isPullback sl).vert_comp (commSq_of_isPullback sr)))),
        (dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).beta
            ((commSq_of_isPullback sl).vert_comp (commSq_of_isPullback sr))
            (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f)
            (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'') =
          whiskerLeft (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f)
              ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pullComp g' g).hom ≫
            (Functor.associator _ _ _).inv ≫
            whiskerRight ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).beta
              (commSq_of_isPullback sr)
              (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f)
              (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'))
              ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull g') ≫
            (Functor.associator _ _ _).hom ≫
            whiskerLeft ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull h)
              ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).beta (commSq_of_isPullback sl)
                (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f')
                (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'')) ≫
            (Functor.associator _ _ _).inv ≫
            whiskerRight ((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pullComp h' h).inv
              (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f'') :=
  Mates.isPullback_and_torIndep_and_beta_vert_comp (tag08F4 B S hS) (tag08FA B S hS)
    (tag0E55 B S hS) (tag08IR B S hS) (compIsoAgree B S hS)
    (torIndepOfIsIsoThetaStatement_holds hZ) sl sr hl hr

end Pasting

variable (X : Sp B S hS hZ)

/-- **Lemma 7.21 applies**, unconditional: the pasting of two identity squares on any object of
`Sp`. -/
theorem isPullback_and_torIndep_vert_comp_id_unconditional :
    IsPullback ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
        ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom ∧
      TorIndep (𝟙 X : X ⟶ X).hom ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom :=
  Mates.isPullback_and_torIndep_vert_comp_id X (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS)
      (compIsoAgree B S hS)
    (torIndependentOfFlat B S hS) (tag0E55 B S hS)
    (torIndepOfIsIsoThetaStatement_holds hZ)

end RelativeFM.SpacesVerified
