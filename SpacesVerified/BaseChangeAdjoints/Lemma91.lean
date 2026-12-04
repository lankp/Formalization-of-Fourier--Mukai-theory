/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.FlatPerfectBaseChange
import SpacesVerified.Duality.NonVacuity
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBaseChangeAffineIso
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationBaseChange

/-!
# GL26 Lemma 9.1: upper shriek base change, for the base change map of Stacks 0E5D

Guisado Villalgordo–Lank (GL26), §9, **Lemma 9.1** (`lem:base_change_relative_formula`): for a
fibered square of Noetherian algebraic spaces

```
Y' --g'--> Y
|f'        |f
v          v
X' --g---> X
```

with `f` proper, flat and of finite presentation, the base change morphism of Stacks 0E5D,
`L(g')^* f^× E ⟶ (f')^× Lg^* E`, is an isomorphism for every `E ∈ D_qc(X)`
(`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper`).
(GL26 writes `S` for `X`; for `f` proper, `f^! ≅ f^×`, GL26 Lemma 2.22.)

## Main results

* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper`: **Lemma 9.1**, for the
  base change map of Stacks 0E5D.
* `rightAdjointBaseChange_map_eq_mateEquiv_inv`: the base change map of Stacks 0E5D is the mate
  of the inverse of `θ` (the description of GL26 Lemma-Definition 7.15).
* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity`: non-vacuity
  of Lemma 9.1 (the square of identities of `h_S` over an affine, locally Noetherian base).

## Implementation notes

### Rendering

The map is AxiomMath's `quasicoherentDerivedRightAdjointBaseChangeMap` (Stacks 0E5D), for the Tor
independence of `X'` and `Y` over `X` given by the flatness of `f`; `g` is arbitrary.  This is the
map GL26 states: GL26 defines the base change morphisms of upper shriek functors as those of
Stacks 0E5D, through `f^× ≅ f^!` for proper `f` (Lemma 2.22).  It is equal to
`Spaces.BaseChangeAdjoints.upperTimesBeta` (the mate of `θ⁻¹`, GL26 Lemma-Definition 7.15, used
by `Spaces.BaseChangeAdjoints.isIso_upperTimesBeta_app_of_etaleChartBaseChange` and inside Lemma
9.2):
`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap` in
`BaseChangeAdjoints/BetaBaseChangeMap.lean`, from the generic
`rightAdjointBaseChange_map_eq_mateEquiv_inv` below (the 0E5D map is the mate of `θ⁻¹`).  There,
`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper` discharges the premises of
`isIso_upperTimesBeta_app_of_etaleChartBaseChange`
(`isIso_upperTimesBeta_app_of_isProper_unconditional`).

### Proof

**Proof** (GL26's, with the two étale charts composed): choose an affine étale surjective chart
`s : U ⟶ X` and an affine étale surjective chart `r : W ⟶ X' ×_X U`, and put
`t = r ≫ pr₁ : W ⟶ X'`, `c = r ≫ pr₂ : W ⟶ U`, so that `t ≫ g = c ≫ s`.  The rectangle
`Y'_W ⟶ Y` over `W ⟶ X` is the pasting of the squares of `g` and `t`, and also of the squares
of `s` and `c` (Stacks 0E5F, AxiomMath's
`quasicoherentDerivedRightAdjointBaseChangeMap_horizontal`):

* the maps for `s` and `t` (flat) are invertible by GL26 Lemma 2.23, second part, case (1)
  (`Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`: the base changes of `f` are
  proper and perfect, being proper, flat and of finite presentation);
* the map for `c`, a morphism of affine schemes, is invertible by Stacks 0E5I (1) (AxiomMath's
  `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat`).

Hence `L(t')^*` of the map for `g` is invertible, and so is the map for `g`, `t'` being flat and
surjective (GL26 Lemma 2.14).  No boundedness is assumed of `E`.

## References

* GL26, §9, Lemma 9.1 (`lem:base_change_relative_formula`); Lemma-Definition 7.15
  (`def:upper_star_upper_cross_bc`); Lemmas 2.14, 2.22, 2.23.
* Stacks Project, tags 0E5D, 0E5F, 0E5I.

## Tags

base change, upper shriek, right adjoint, Tor independence, proper flat morphism, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.Kernels
  RelativeFM.Spaces.Statements RelativeFM.SpacesVerified RelativeFM.SpacesVerified.Duality

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

section Mate

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {DX : Type u₁} {DY : Type u₂} {DX' : Type u₃} {DY' : Type u₄}
  [Category.{v₁} DX] [Category.{v₂} DY] [Category.{v₃} DX'] [Category.{v₄} DY']
  {Rf : DX ⥤ DY} {a : DY ⥤ DX} {Rf' : DX' ⥤ DY'} {a' : DY' ⥤ DX'}
  {Lg : DY ⥤ DY'} {Rg : DY' ⥤ DY} {Lg' : DX ⥤ DX'} {Rg' : DX' ⥤ DX}

/-- **The base change map of Stacks 0E5D is the mate of the inverse of `θ`**: AxiomMath's
`RightAdjointBaseChange.map` (the unit of `Lg ⊣ Rg`, the inverse of the mate of `θ` under the
composite adjunctions, the counit of `Lg' ⊣ Rg'`) is the mate of `θ⁻¹` for `Rf ⊣ a` and
`Rf' ⊣ a'`, the description of GL26 Lemma-Definition 7.15 (`def:upper_star_upper_cross_bc`).  Both
transpose to `θ⁻¹` followed by `Lg` of the counit (`map_app_eq_homEquiv`, `mateEquiv_apply`). -/
theorem rightAdjointBaseChange_map_eq_mateEquiv_inv (adjF : Rf ⊣ a) (adjF' : Rf' ⊣ a')
    (adjG : Lg ⊣ Rg) (adjG' : Lg' ⊣ Rg') (θ : Rf ⋙ Lg ⟶ Lg' ⋙ Rf') [IsIso θ] :
    RightAdjointBaseChange.map adjF adjF' adjG adjG' θ = mateEquiv adjF adjF' (inv θ) := by
  ext K
  rw [RightAdjointBaseChange.map_app_eq_homEquiv, mateEquiv_apply, Adjunction.homEquiv_unit]
  simp [NatIso.isIso_inv_app]

end Mate

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hZ : B.Contains (⊤_ Scheme.{u}))

/-- The base change map of Stacks 0E5D depends on the square only through its arrows. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr
    {X Y X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {g₁ g₂ : X' ⟶ X} {f' : Y' ⟶ X'}
    {u₁ u₂ : Y' ⟶ Y} (hu : u₁ = u₂) (hg : g₁ = g₂) (sq₁ : IsPullback u₁ f' f g₁)
    (sq₂ : IsPullback u₂ f' f g₂) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hX'qc : IsQuasiCompactSpace B S hS X'.1)
    (hX'qs : IsAbsolutelyQuasiSeparated B S hS hZ X'.1)
    (hT₁ : TorIndependent Y.2 X'.2 X.2 f.hom g₁.hom)
    (hT₂ : TorIndependent Y.2 X'.2 X.2 f.hom g₂.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (h₁ : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sq₁ hYqc hYqs hXqs hX'qc hX'qs
      hT₁).app E)) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sq₂ hYqc hYqs hXqs hX'qc hX'qs
      hT₂).app E) := by
  subst hu hg
  exact h₁

/-- **GL26 Lemma 9.1** (`lem:base_change_relative_formula`, upper shriek base change), for the base
change map of Stacks 0E5D: in a fibered square of Noetherian algebraic spaces with `f : Y ⟶ X`
proper, flat and of finite presentation, `L(g')^* f^× E ⟶ (f')^× Lg^* E` is an isomorphism for
every `E ∈ D_qc(X)`.  Proof: module docstring.

Rendering: module docstring (the map of Stacks 0E5D, for `f^×`). -/
@[paper GL26 "lem:base_change_relative_formula"]
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper {X Y X' Y' :
    AlgebraicSpaces B S hS} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'}
    {g' : Y' ⟶ Y} (sq : IsPullback g' f' f g) (hXN : IsNoetherian B S hS hZ X.1)
    (hX'N : IsNoetherian B S hS hZ X'.1) (hf : IsProper B S hS f.hom) (hfl : IsFlat B S hS f.hom)
    (hfp : IsFinitePresentation B S hS f.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sq
      (isNoetherian_of_isProper' hZ f hXN hf).1 (isNoetherian_of_isProper' hZ f hXN hf).2.1
      hXN.2.1 hX'N.1 hX'N.2.1 (torIndependent_of_isFlat_left f g hfl)).app E) := by
  have hYN := isNoetherian_of_isProper' hZ f hXN hf
  have hfq : IsQcqsHom hZ f := ⟨hYN.1, hYN.2.1, hXN.2.1, hfp.2.1, hfp.2.2⟩
  -- an affine étale surjective chart `s : U ⟶ X`
  obtain ⟨Us, hssurj, hsaff, -, hUN, -⟩ := exists_noetherian_chart hZ X hXN
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj Us.1.left) := hsaff
  let s := chartToSpace B S hS X Us
  have hsét : IsEtale B S hS s.hom := isEtale_chartToSpace B S hS X Us
  have hsf : IsFlat B S hS s.hom := isFlat_of_isEtale B S hS hsét
  -- `V = X' ×_X U` is Noetherian; an affine étale surjective chart `r : W ⟶ V`
  have sqV := IsPullback.of_hasPullback g s
  have hgq : IsQcqsHom hZ g := ⟨hX'N.1, hX'N.2.1, hXN.2.1,
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXN.2.1 hX'N.1 g.hom,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ X'.2 hX'N.2.1 g.hom⟩
  have hsnd : IsQcqsHom hZ (pullback.snd g s) := isQcqsHom_of_isPullback sqV hgq hUN.1 hUN.2.1
  have hfstét : IsEtale B S hS (pullback.fst g s).hom :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS sqV)
      (pullback g s).2 X'.2 (chartSpace B S hS X Us).2 X.2 hsét
  have hVN : IsNoetherian B S hS hZ (pullback g s).1 :=
    ⟨hsnd.srcQc, hsnd.srcQs, isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (pullback g s).2
      X'.2 (pullback.fst g s).hom (isLocallyOfFiniteType_of_isEtale' B S hS _ hfstét) hX'N.2.2⟩
  obtain ⟨Ur, hrsurj, hraff, -, hWN, -⟩ := exists_noetherian_chart hZ (pullback g s) hVN
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj Ur.1.left) := hraff
  let r := chartToSpace B S hS (pullback g s) Ur
  have hrét : IsEtale B S hS r.hom := isEtale_chartToSpace B S hS (pullback g s) Ur
  let t := r ≫ pullback.fst g s
  let c := r ≫ pullback.snd g s
  have htét : IsEtale B S hS t.hom := isEtale_comp B S hS hrét hfstét
  have htf : IsFlat B S hS t.hom := isFlat_of_isEtale B S hS htét
  have htsurj : IsSurjective B S hS t.hom :=
    isSurjective_comp B S hS hrsurj (isSurjective_of_isPullback B S hS sqV.flip hssurj)
  have hbot : t ≫ g = c ≫ s := by
    simp only [t, c, Category.assoc, pullback.condition]
  -- the base changes of `f` to `U` and of `f'` to `W`
  have sqU := IsPullback.of_hasPullback f s
  let b := pullback.snd f s
  have sqT := IsPullback.of_hasPullback f' t
  let t' := pullback.fst f' t
  let fW := pullback.snd f' t
  have w : (t' ≫ g') ≫ f = (fW ≫ c) ≫ s := by
    rw [Category.assoc, sq.w, ← Category.assoc, sqT.w, Category.assoc, hbot, Category.assoc]
    rfl
  let k : pullback f' t ⟶ pullback f s := pullback.lift (t' ≫ g') (fW ≫ c) w
  have hk₂ : k ≫ b = fW ≫ c := pullback.lift_snd _ _ _
  have sqC : IsPullback k fW b c := by
    have big : IsPullback (k ≫ pullback.fst f s) fW f (c ≫ s) := by
      rw [pullback.lift_fst, ← hbot]
      exact sqT.paste_horiz sq
    exact IsPullback.of_right big hk₂ sqU
  -- properness, flatness, perfectness and Noetherianity of the base changes
  have hbp : IsProper B S hS b.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sqU hf
  have hbfl : IsFlat B S hS b.hom := isFlat_of_isPullback' sqU hfl
  have hbfp : IsFinitePresentation B S hS b.hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sqU hfp
  have hf'p : IsProper B S hS f'.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hf
  have hf'fl : IsFlat B S hS f'.hom := isFlat_of_isPullback' sq hfl
  have hf'fp : IsFinitePresentation B S hS f'.hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq hfp
  have hfperf := isPerfect_of_isFlat_of_isLocallyOfFinitePresentation f hfl hfp.1
  have hf'perf := isPerfect_of_isFlat_of_isLocallyOfFinitePresentation f' hf'fl hf'fp.1
  have hY'N := isNoetherian_of_isProper' hZ f' hX'N hf'p
  have hf'q : IsQcqsHom hZ f' := isQcqsHom_of_isPullback sq hfq hX'N.1 hX'N.2.1
  have hU'N := isNoetherian_of_isProper' hZ b hUN hbp
  have hW'N := isNoetherian_of_isProper' hZ (pullback.snd f' t) hWN
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sqT hf'p)
  -- Tor independence
  have hTg : TorIndependent Y.2 X'.2 X.2 f.hom g.hom := torIndependent_of_isFlat_left f g hfl
  have hTt : TorIndependent Y'.2 (chartSpace B S hS (pullback g s) Ur).2 X'.2 f'.hom t.hom :=
    torIndependent_of_isFlat_left f' t hf'fl
  have hTs : TorIndependent Y.2 (chartSpace B S hS X Us).2 X.2 f.hom s.hom :=
    torIndependent_of_isFlat_left f s hfl
  have hTc : TorIndependent (pullback f s).2 (chartSpace B S hS (pullback g s) Ur).2
      (chartSpace B S hS X Us).2 b.hom c.hom := torIndependent_of_isFlat_left b c hbfl
  -- second decomposition: the rectangle over `c ≫ s` is invertible
  have hS₁ : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sqU hYN.1 hYN.2.1 hXN.2.1
      hUN.1 hUN.2.1 hTs).app E) :=
    isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect hZ sqU hfq hf hYN hXN hUN hsf
      (isPerfect_of_isFlat_of_isLocallyOfFinitePresentation b hbfl hbfp.1) E
  have hC := isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat hZ sqC hbp hbfl hbfp
    (isAffineSpace_yoneda B S hS _ hsaff) (isAffineSpace_yoneda B S hS _ hraff)
    ((quasicoherentDerivedModulePullback s).obj E)
  have h₂ : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ (sqC.paste_horiz sqU)
      hYN.1 hYN.2.1 hXN.2.1 hWN.1 hWN.2.1 (torIndependent_rectangle_horizontal sqU hTs hTc)).app
        E) := by
    rw [quasicoherentDerivedRightAdjointBaseChangeMap_horizontal hZ sqU sqC hYN.1 hYN.2.1
      hXN.2.1 hU'N.1 hU'N.2.1 hUN.1 hUN.2.1 hWN.1 hWN.2.1 hTs hTc E]
    exact IsIso.comp_isIso'
      (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso k
        (pullback.fst f s)).app _).inv))
      (IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso' hC
        (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso c s).app E).hom)))
  -- first decomposition: the same rectangle, over `t ≫ g`
  have h₁ := isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr hZ
    (pullback.lift_fst _ _ _) hbot.symm (sqC.paste_horiz sqU) (sqT.paste_horiz sq) hYN.1 hYN.2.1
    hXN.2.1 hWN.1 hWN.2.1 _ (torIndependent_rectangle_horizontal sq hTg hTt) E h₂
  rw [quasicoherentDerivedRightAdjointBaseChangeMap_horizontal hZ sq sqT hYN.1 hYN.2.1
    hXN.2.1 hY'N.1 hY'N.2.1 hX'N.1 hX'N.2.1 hWN.1 hWN.2.1 hTg hTt E] at h₁
  have hT := isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect hZ sqT hf'q hf'p hY'N hX'N hWN
    htf (isPerfect_of_isFlat_of_isLocallyOfFinitePresentation _ (isFlat_of_isPullback' sqT hf'fl)
      ((isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sqT hf'fp).1)
    ((quasicoherentDerivedModulePullback g).obj E)
  have h1 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso t' g').app _).inv)) h₁
  have hCD := IsIso.comp_isIso' hT
    (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso t g).app E).hom)
  have hB := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hCD h1
  -- `L(t')^*` reflects isomorphisms
  have ht'f : Statements.IsFlatHom t' :=
    isFlat_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS sqT)
      (chartSpace B S hS (pullback g s) Ur).2 X'.2 htf
  have ht's : IsSurjective B S hS t'.hom := isSurjective_of_isPullback B S hS sqT.flip htsurj
  let φ := (quasicoherentDerivedRightAdjointBaseChangeMap hZ sq hYN.1 hYN.2.1 hXN.2.1 hX'N.1
    hX'N.2.1 hTg).app E
  have hφ : IsIso ((pull t').map φ.hom) :=
    Iso.isIso_hom ((ObjectProperty.ι _).mapIso (@asIso _ _ _ _ _ hB))
  have := isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional t' ht'f ht's φ.hom
    (by exact ((quasicoherentDerivedRightAdjoint hZ f hYN.1 hYN.2.1 hXN.2.1 ⋙
      quasicoherentDerivedModulePullback g').obj E).property)
    (by exact ((quasicoherentDerivedModulePullback g ⋙ quasicoherentDerivedRightAdjoint hZ f'
      hY'N.1 hY'N.2.1 hX'N.2.1).obj E).property) hφ
  have : IsIso ((ObjectProperty.ι _).map φ) := this
  exact isIso_of_reflects_iso φ (ObjectProperty.ι _)

variable (B S hS) in
/-- **Non-vacuity of Lemma 9.1** (`lem:base_change_relative_formula`), unconditionally: over an
affine, locally Noetherian base `S`, the square of identities of `h_S` has `h_S` Noetherian and
`f = 𝟙` proper, flat and of finite presentation, so it satisfies every hypothesis of
`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper`, whose conclusion holds at
every `E ∈ D_qc(h_S)`. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (𝟙 (baseSpace B S hS))) (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1)
      (hf : IsProper B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom)
      (hfl : IsFlat B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom)
      (hfp : IsFinitePresentation B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom),
      ∀ E, IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sq
        (isNoetherian_of_isProper' hZ _ hN hf).1 (isNoetherian_of_isProper' hZ _ hN hf).2.1
        hN.2.1 hN.1 hN.2.1 (torIndependent_of_isFlat_left _ _ hfl)).app E) := by
  have hN := isNoetherianSpace_baseSpace B S hS (affineQuasiSeparated B S hS) hZ
  have hq := (isNoethSepFpHom_id hZ (isQuasiCompactOfIsIso B S hS) hN).isQcqsHom
  have hp : IsProper B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom :=
    isProperHom_id B S hS (tag06LT B S hS) (isQuasiCompactOfIsIso B S hS)
      (universallyClosedOfIsIso B S hS) _
  have hfl : IsFlat B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom :=
    isFlatId B S hS (baseSpace B S hS).2
  have hfp : IsFinitePresentation B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom :=
    ⟨isLocallyOfFinitePresentation_id B S hS (baseSpace B S hS).2, hq.qc, hq.qs⟩
  exact ⟨IsPullback.of_id_fst, hN, hp, hfl, hfp, fun E =>
    isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper hZ IsPullback.of_id_fst hN
        hN hp hfl hfp E⟩

end RelativeFM.SpacesVerified.BaseChangeAdjoints

open RelativeFM.SpacesVerified.BaseChangeAdjoints in
#print axioms isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr
open RelativeFM.SpacesVerified.BaseChangeAdjoints in
#print axioms isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper
open RelativeFM.SpacesVerified.BaseChangeAdjoints in
#print axioms rightAdjointBaseChange_map_eq_mateEquiv_inv
open RelativeFM.SpacesVerified.BaseChangeAdjoints in
#print axioms isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity
