/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.TorCharts
import Spaces.Mates.ThetaPasting
import Spaces.Kernels.Basic
import Spaces.Supported.CompactGeneration

/-!
# GL26 Lemma 7.20, (1) ⟹ (3): the assembly from the chart data

Guisado Villalgordo–Lank (GL26), **Lemma 7.20** (`lem:characterize_tor-independence`), (1) ⟹ (3): if
the `^*`-`_*` base change map `θ_□` of a fibered square of quasi-compact quasi-separated algebraic
spaces is invertible, the square is Tor independent. The statement as printed is
`SpacesVerified.torIndep_of_isIso_theta_unconditional`. GL26's proof reduces to a fibered square of
affine schemes by étale charts and concludes with Lipman's Lemma 3.10.3.1. In the tree:

* the reduction steps through pasting: `PullPushData.isIso_theta_left_app_of_two_decompositions`
  (the cube with two decompositions, base change on the side of `Z`),
  `PullPushData.isIso_theta_vert_comp_app` (on the side of `Z'`) and
  `PullPushData.theta_horiz_comp` (on the side of `X`, GL26 Remark `rem:hor_pasting_bc2`), in
  `Spaces/Mates/ThetaPasting.lean`; Lemma 7.19 and Stacks 08IR for the étale and flat faces
  (`Spaces/Mates/BaseChange.lean`);
* the passage from rings back to spaces: `torIndep_of_affine_chart_diagram`
  (`Spaces/Mates/TorCharts.lean`, Stacks 0FXV and 08IQ (4) ⟹ (1)).

The steps whose AxiomMath modules are outside the `Spaces` closure are stated here as
`def …Statement : Prop`, proved in `SpacesVerified`, and `torIndep_of_isIso_theta_of_chartData`
proves (1) ⟹ (3) from them:

* `EssentialDensityStatement`: **Lank 2026c, Proposition 1.4**, as used in GL26's proof (the
  footnote on Stacks 03KR and Lemma 2.3 (3)): for `s : Y ⟶ X` separated and étale, every
  `F ∈ D_qc(Y)` is a retract of `Ls^*E` for some `E ∈ D_qc(X)` (namely `E = Rs_*F`: the diagonal
  of `s` is open and closed, AxiomMath's `exists_diagonalComplement_decomposition`, and
  `Ls^*Rs_*F ≅ Rpr₁_* Lpr₂^*F` by flat base change).  Proved:
  `Mates.essentialDensity` (`Spaces/Mates/EssentiallyDense.lean`).
* `AffineLipmanStatement`: **the affine case** (Lipman, Lemma 3.10.3.1): for affine `U₀ → W₀ ← V₀`
  in the site and the fibered square of the represented spaces, `θ` invertible at `𝒪_{U₀}`
  implies `Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for `i > 0`.  Its proof needs AxiomMath's affine
  dictionary (`AffineQuasicoherentDerivedBaseChange`, `AffineQuasicoherentDerivedEquivalence`),
  whose import closure contains `MilnorPatching.Relative`.  Proved in `SpacesVerified`
  (`affineLipman_unconditional`).
* `ChartsStatement`: every fibered square of quasi-compact quasi-separated spaces carries the
  charts of GL26's proof (`ChartData`: Stacks 03H0, fibre products, base change of étale,
  surjective and separated morphisms, Stacks 03KR).  Proved in `SpacesVerified`
  (`charts_unconditional`).
  Non-vacuity: `chartData_id_affine` (the identity square on an affine represented space).

Both statements are about the data of Lemma 2.13 (`Mates.dqcPullPushData`, inputs 08F4, 08FA (1)).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hZ : B.Contains (⊤_ Scheme.{u})) (h08F4 : Tag08F4Input B S hS)
  (h08FA : Tag08FAInput B S hS)

/-- **Lank 2026c, Proposition 1.4** (the statement, proved in `Mates.essentialDensity`; module
docstring): for a separated étale morphism `s : Y ⟶ X` of quasi-compact quasi-separated algebraic
spaces, every object `F` of
`D_qc(Y)` is a retract of `Ls^*E` for some `E ∈ D_qc(X)`; in particular `Ls^*` is essentially
dense in the sense of GL26 Lemma 2.3 (3) (`RelativeFM.EssentiallyDense₀`). -/
def EssentialDensityStatement : Prop :=
  ∀ {Y X : Sp B S hS hZ} (s : Y ⟶ X), IsEtale B S hS s.hom.hom → IsSeparated B S hS s.hom.hom →
    ∀ F : (dqcPullPushData hZ h08F4 h08FA).obj Y, ∃ E : (dqcPullPushData hZ h08F4 h08FA).obj X,
      Nonempty (Retract F (((dqcPullPushData hZ h08F4 h08FA).pull s).obj E))

/-- `𝒪_X` as an object of `D_qc(X)` (the value of Lemma 2.13 at `X`). -/
abbrev structureQc (X : Sp B S hS hZ) : (dqcPullPushData hZ h08F4 h08FA).obj X :=
  ⟨Kernels.structureObj X.obj, Kernels.Dqc_structureObj X.obj⟩

/-- The base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* Lq'^*` of Lemma 2.13 for a fibered square `sq` is
invertible at `𝒪_X` (`X` the source of `p`).  A named predicate, so that the hypothesis of
`AffineLipmanStatement` and its proof in `torIndep_of_isIso_theta_of_chartData` (by
`thetaIsoAtStructure_of_isIso`) are compared by the kernel without unfolding `dqcPullPushData`. -/
def ThetaIsoAtStructure {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
    {q' : X' ⟶ X} (sq : IsPullback q'.hom p'.hom p.hom q.hom) : Prop :=
  IsIso (((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq)).app
    (structureQc hZ h08F4 h08FA X))

/-- If `θ_□` is invertible, it is invertible at `𝒪_X`. -/
theorem thetaIsoAtStructure_of_isIso {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z}
    {p' : X' ⟶ Z'} {q' : X' ⟶ X} (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (h : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq))) :
    ThetaIsoAtStructure hZ h08F4 h08FA sq :=
  NatIso.isIso_app_of_isIso _ _

/-- **The affine case of Lemma 7.20, (1) ⟹ (3)** (Lipman, Lemma 3.10.3.1; the statement, proved in
`SpacesVerified`, `affineLipman_unconditional`; module docstring): let `uw : U₀ ⟶ W₀`,
`vw : V₀ ⟶ W₀` be morphisms of affine objects of the site, `U, V, W` the represented spaces
(quasi-compact and quasi-separated), `pu : U ⟶ W`, `qv : V ⟶ W` the morphisms they represent, and
```
X' --q'--> U
 |p'        | pu
 v          v
 V  --qv--> W
```
a fibered square of quasi-compact quasi-separated algebraic spaces.  If the base change map
`θ : L(qv)^* R(pu)_* ⟶ Rp'_* L(q')^*` is invertible at `𝒪_U`, then
`Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for `i > 0`. -/
def AffineLipmanStatement : Prop :=
  ∀ {U₀ V₀ W₀ : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)]
    (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    (hU : IsQcqs hZ (Supported.representedSpace U₀))
    (hV : IsQcqs hZ (Supported.representedSpace V₀))
    (hW : IsQcqs hZ (Supported.representedSpace W₀))
    (pu : (⟨Supported.representedSpace U₀, hU⟩ : Sp B S hS hZ) ⟶
      ⟨Supported.representedSpace W₀, hW⟩)
    (qv : (⟨Supported.representedSpace V₀, hV⟩ : Sp B S hS hZ) ⟶
      ⟨Supported.representedSpace W₀, hW⟩)
    (_hpu : pu.hom.hom = yoneda.map uw) (_hqv : qv.hom.hom = yoneda.map vw) {X' : Sp B S hS hZ}
    (p' : X' ⟶ ⟨Supported.representedSpace V₀, hV⟩)
    (q' : X' ⟶ ⟨Supported.representedSpace U₀, hU⟩)
    (sq : IsPullback q'.hom p'.hom pu.hom qv.hom),
    ThetaIsoAtStructure hZ h08F4 h08FA sq →
    letI : Algebra Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) :=
      (((BigFppfOver.toScheme B S hS).map uw).appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Algebra Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤) :=
      (((BigFppfOver.toScheme B S hS).map vw).appLE ⊤ ⊤ le_top).hom.toAlgebra
    Algebra.TorIndependent Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤)

/-! ### The chart data and the assembly -/

section Assembly

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **The charts of GL26's proof of Lemma 7.20, (1) ⟹ (3)** over a fibered square
`sq : X' = X ×_Z Z'` of quasi-compact quasi-separated algebraic spaces: an affine étale surjective
chart `c : W ⟶ Z` (`W = h_{W₀}`); the base changes `PX = X ×_Z W`, `PY = Z' ×_Z W` and
`XW = X' ×_Z W` with the cube relating them to `sq`; affine étale surjective charts
`u : U ⟶ PX`, `v : V ⟶ PY` over morphisms `uw : U₀ ⟶ W₀`, `vw : V₀ ⟶ W₀` of affine schemes;
and the fibered squares `XV = XW ×_{PY} V`, `U' = U ×_{PX} XV`, `U' = U ×_W V` (the last over
`u ≫ pW` and `v ≫ qW`, which represent `uw` and `vw`).  All objects are
quasi-compact quasi-separated.  Existence: `ChartsStatement` (charts of Stacks 03H0 and the
quasi-compactness of fibre products; for `SpacesVerified`). -/
structure ChartData (sq : IsPullback q'.hom p'.hom p.hom q.hom) where
  W₀ : BigFppfOver B S hS
  affW : IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)
  hW : IsQcqs hZ (Supported.representedSpace W₀)
  c : (⟨Supported.representedSpace W₀, hW⟩ : Sp B S hS hZ) ⟶ Z
  c_etale : IsEtale B S hS c.hom.hom
  c_surj : IsSurjective B S hS c.hom.hom
  PX : Sp B S hS hZ
  s : PX ⟶ X
  pW : PX ⟶ ⟨Supported.representedSpace W₀, hW⟩
  sqX : IsPullback s.hom pW.hom p.hom c.hom
  s_etale : IsEtale B S hS s.hom.hom
  s_sep : IsSeparated B S hS s.hom.hom
  PY : Sp B S hS hZ
  t : PY ⟶ Z'
  qW : PY ⟶ ⟨Supported.representedSpace W₀, hW⟩
  sqY : IsPullback t.hom qW.hom q.hom c.hom
  t_etale : IsEtale B S hS t.hom.hom
  XW : Sp B S hS hZ
  g₁ : XW ⟶ X'
  g₂ : XW ⟶ PX
  f₀ : XW ⟶ PY
  sq₁ : IsPullback g₁.hom f₀.hom p'.hom t.hom
  sqW : IsPullback g₂.hom f₀.hom pW.hom qW.hom
  cube : g₁ ≫ q' = g₂ ≫ s
  U₀ : BigFppfOver B S hS
  affU : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀)
  hU : IsQcqs hZ (Supported.representedSpace U₀)
  uw : U₀ ⟶ W₀
  u : (⟨Supported.representedSpace U₀, hU⟩ : Sp B S hS hZ) ⟶ PX
  u_etale : IsEtale B S hS u.hom.hom
  u_surj : IsSurjective B S hS u.hom.hom
  us_etale : IsEtale B S hS (u ≫ s).hom.hom
  hu : (u ≫ pW).hom.hom = yoneda.map uw
  V₀ : BigFppfOver B S hS
  affV : IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)
  hV : IsQcqs hZ (Supported.representedSpace V₀)
  vw : V₀ ⟶ W₀
  v : (⟨Supported.representedSpace V₀, hV⟩ : Sp B S hS hZ) ⟶ PY
  v_etale : IsEtale B S hS v.hom.hom
  v_surj : IsSurjective B S hS v.hom.hom
  vt_etale : IsEtale B S hS (v ≫ t).hom.hom
  hv : (v ≫ qW).hom.hom = yoneda.map vw
  XV : Sp B S hS hZ
  gV : XV ⟶ XW
  pV : XV ⟶ ⟨Supported.representedSpace V₀, hV⟩
  sqV : IsPullback gV.hom pV.hom f₀.hom v.hom
  U' : Sp B S hS hZ
  q₀ : U' ⟶ ⟨Supported.representedSpace U₀, hU⟩
  pU : U' ⟶ XV
  sqT : IsPullback q₀.hom pU.hom u.hom (gV ≫ g₂).hom
  sqD : IsPullback q₀.hom (pU ≫ pV).hom (u ≫ pW).hom (v ≫ qW).hom

/-- The identity square on an object of `Sp` is fibered. -/
theorem isPullback_id_sp (X : Sp B S hS hZ) :
    IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom :=
  IsPullback.id_vert (𝟙 X.obj)

/-- **Non-vacuity of `ChartData`** (CLAUDE.md, step 5): the identity square on the space
`T = h_{T₀}` represented by an affine object `T₀` carries chart data (all charts identities).  With
`Supported.nonVacuity_affine_univ`, `T` is quasi-compact and quasi-separated
(`chartData_id_affine`). -/
theorem chartData_id (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (hT : IsQcqs hZ (Supported.representedSpace T₀)) :
    Nonempty (ChartData hZ (isPullback_id_sp hZ ⟨Supported.representedSpace T₀, hT⟩)) := by
  let T : Sp B S hS hZ := ⟨Supported.representedSpace T₀, hT⟩
  have het : IsEtale B S hS (𝟙 T : T ⟶ T).hom.hom := isEtale_of_isIso B S hS (𝟙 T.obj.1)
  have hsurj : IsSurjective B S hS (𝟙 T : T ⟶ T).hom.hom := by
    change Function.Surjective (pointsMap B S hS T.obj.1 (𝟙 T.obj.1))
    rw [pointsMap_id]
    exact Function.surjective_id
  have hid : (𝟙 T : T ⟶ T).hom.hom = yoneda.map (𝟙 T₀) := (yoneda.map_id T₀).symm
  have hpb : IsPullback (𝟙 T : T ⟶ T).hom (𝟙 T : T ⟶ T).hom (𝟙 T : T ⟶ T).hom
      (𝟙 T : T ⟶ T).hom := isPullback_id_sp hZ T
  exact ⟨
    { W₀ := T₀, affW := hT₀, hW := hT, c := 𝟙 T, c_etale := het, c_surj := hsurj,
      PX := T, s := 𝟙 T, pW := 𝟙 T, sqX := hpb, s_etale := het,
      s_sep := isSeparated_of_isIso B S hS _,
      PY := T, t := 𝟙 T, qW := 𝟙 T, sqY := hpb, t_etale := het,
      XW := T, g₁ := 𝟙 T, g₂ := 𝟙 T, f₀ := 𝟙 T, sq₁ := hpb, sqW := hpb, cube := rfl,
      U₀ := T₀, affU := hT₀, hU := hT, uw := 𝟙 T₀, u := 𝟙 T, u_etale := het, u_surj := hsurj,
      us_etale := by rw [Category.comp_id]; exact het,
      hu := by rw [Category.comp_id]; exact hid,
      V₀ := T₀, affV := hT₀, hV := hT, vw := 𝟙 T₀, v := 𝟙 T, v_etale := het, v_surj := hsurj,
      vt_etale := by rw [Category.comp_id]; exact het,
      hv := by rw [Category.comp_id]; exact hid,
      XV := T, gV := 𝟙 T, pV := 𝟙 T, sqV := hpb,
      U' := T, q₀ := 𝟙 T, pU := 𝟙 T,
      sqT := by rw [Category.comp_id]; exact hpb,
      sqD := by simp only [Category.comp_id]; exact hpb }⟩

/-- `chartData_id` at an affine object, with quasi-compactness and quasi-separatedness from
`Supported.nonVacuity_affine_univ` (input `AffineQuasiSeparatedInput`). -/
theorem chartData_id_affine (hqs : Supported.AffineQuasiSeparatedInput B S hS)
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ hT : IsQcqs hZ (Supported.representedSpace T₀),
      Nonempty (ChartData hZ (isPullback_id_sp hZ ⟨Supported.representedSpace T₀, hT⟩)) :=
  have h := Supported.nonVacuity_affine_univ hqs hZ T₀ hT₀
  ⟨⟨h.1, h.2.1⟩, chartData_id hZ T₀ hT₀ _⟩

variable (B S hS) in
/-- **Charts exist** (the statement, proved in `SpacesVerified`, `charts_unconditional`): every
fibered square of quasi-compact quasi-separated algebraic spaces carries `ChartData`. Stacks 03H0
(affine étale surjective charts of a quasi-compact space, AxiomMath's
`exists_specFppfOver_surjective_etale_chart`), fibre products in `AlgebraicSpaces`, their
quasi-compactness and quasi-separatedness, stability of étale, surjective and separated morphisms
under base change, and Stacks 03KR (a morphism out of an affine scheme is separated). -/
def ChartsStatement : Prop :=
  ∀ {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
    (sq : IsPullback q'.hom p'.hom p.hom q.hom), Nonempty (ChartData hZ sq)

/-- **Lemma 7.20, (1) ⟹ (3)** (`lem:characterize_tor-independence`), **conditional** on Lank 2026c
Prop 1.4 (`EssentialDensityStatement`) and the affine case (`AffineLipmanStatement`), for a
fibered square carrying chart data (`ChartData`, existence `ChartsStatement`): if the `^*`-`_*`
base change map `θ_□` of functors `D_qc(X) ⥤ D_qc(Z')` is invertible, then `X` and `Z'` are Tor
independent over `Z`.  GL26's proof:

1. base change along `c : W ⟶ Z` by the cube with two decompositions
   (`isIso_theta_left_app_of_two_decompositions`, Lemma 7.19 for the étale faces): `θ_{XW}` is
   invertible at every `Ls^*E`;
2. Prop 1.4 and Lemma 2.3 (3) (retracts): `θ_{XW}` is invertible;
3. base change along `v : V ⟶ PY` (Lemma 7.17, Lemma 7.19);
4. base change along `u : U ⟶ PX` (Remark `rem:hor_pasting_bc2`, `isIso_theta_horiz_comp`, with
   Stacks 08IR for the flat `u`);
5. the affine case on `U ×_W V`, then Stacks 0FXV and 08IQ (4) ⟹ (1)
   (`torIndep_of_affine_chart_diagram`).

Inputs: 08F4, 08FA (1), 08IR, 0D6D, "flat ⟹ Tor independent" and its symmetry. -/
theorem torIndep_of_isIso_theta_of_chartData (h08IR : Tag08IRInput B S hS)
    (hA : BaseChange.CompIsoAgreeInput B S hS) (hTF : TorIndependentOfFlatInput B S hS)
    (hTS : TorIndependentSymmInput B S hS)
    (hED : EssentialDensityStatement hZ h08F4 h08FA) (hL : AffineLipmanStatement hZ h08F4 h08FA)
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (cd : ChartData hZ sq)
    (hθ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq))) :
    TorIndep p.hom q.hom := by
  have := cd.affW
  have := cd.affU
  have := cd.affV
  -- 1. the cube
  have hθW : ∀ E : (dqcPullPushData hZ h08F4 h08FA).obj X,
      IsIso (((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback cd.sqW)).app
        (((dqcPullPushData hZ h08F4 h08FA).pull cd.s).obj E)) := fun E =>
    (dqcPullPushData hZ h08F4 h08FA).isIso_theta_left_app_of_two_decompositions
      (commSq_of_isPullback cd.sq₁)
      (commSq_of_isPullback sq) (commSq_of_isPullback cd.sqW) (commSq_of_isPullback cd.sqX)
      cd.cube (ObjectProperty.hom_ext _ cd.sqY.w) E inferInstance
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _
        (isIso_theta_of_isEtale h08F4 h08FA h08IR hA hTF hTS cd.sq₁ cd.t_etale) _)
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _
        (isIso_theta_of_isEtale h08F4 h08FA h08IR hA hTF hTS cd.sqX cd.c_etale) _)
  -- 2. Prop 1.4
  have hθW' : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback cd.sqW)) :=
    (dqcPullPushData hZ h08F4 h08FA).isIso_of_isIso_app_pull_of_retract cd.s _ hθW
      (hED cd.s cd.s_etale cd.s_sep)
  -- 3. base change along `v`
  have hθV : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta ((commSq_of_isPullback cd.sqV).vert_comp
      (commSq_of_isPullback cd.sqW))) := by
    have hl := isIso_theta_of_isEtale h08F4 h08FA h08IR hA hTF hTS cd.sqV cd.v_etale
    have : ∀ F, IsIso (((dqcPullPushData hZ h08F4 h08FA).theta ((commSq_of_isPullback
        cd.sqV).vert_comp
        (commSq_of_isPullback cd.sqW))).app F) := fun F =>
      (dqcPullPushData hZ h08F4 h08FA).isIso_theta_vert_comp_app (commSq_of_isPullback cd.sqV)
        (commSq_of_isPullback cd.sqW) F
        inferInstance inferInstance
    exact NatIso.isIso_of_isIso_app _
  -- 4. base change along `u`
  have hθT : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback cd.sqT)) :=
    isIso_theta_of_torIndep h08F4 h08FA h08IR hA cd.sqT
      (hTF cd.u.hom (cd.gV ≫ cd.g₂).hom (isFlat_of_isEtale B S hS cd.u_etale))
  have hθD := (dqcPullPushData hZ h08F4 h08FA).isIso_theta_horiz_comp (commSq_of_isPullback cd.sqT)
    ((commSq_of_isPullback cd.sqV).vert_comp (commSq_of_isPullback cd.sqW))
  -- 5. the affine case
  have hD₀ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback cd.sqD)) := hθD
  have hD := thetaIsoAtStructure_of_isIso hZ h08F4 h08FA cd.sqD hD₀
  have hring := hL cd.uw cd.vw cd.hU cd.hV cd.hW (cd.u ≫ cd.pW) (cd.v ≫ cd.qW) cd.hu cd.hv
    (cd.pU ≫ cd.pV) cd.q₀ cd.sqD hD
  exact torIndep_of_affine_chart_diagram p.hom q.hom cd.c.hom.hom (cd.u ≫ cd.s).hom.hom cd.uw
    (cd.v ≫ cd.t).hom.hom cd.vw cd.s.hom cd.pW.hom.hom cd.t.hom cd.qW.hom.hom cd.u.hom.hom
    cd.v.hom.hom (AlgebraicSpaces.isPullback_hom B S hS cd.sqX)
    (AlgebraicSpaces.isPullback_hom B S hS cd.sqY) rfl cd.hu rfl cd.hv cd.c_etale cd.c_surj
    cd.us_etale cd.vt_etale cd.u_etale cd.u_surj cd.v_etale cd.v_surj hring

end Assembly

end RelativeFM.Spaces.Mates
