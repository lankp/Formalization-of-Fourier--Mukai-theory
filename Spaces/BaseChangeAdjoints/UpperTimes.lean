/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.BetaCube
import Spaces.Mates.BaseChange
import Spaces.RelPerfect.Locality
import Spaces.Conservative.Flat

/-!
# GL26 Lemma 9.1 (`lem:base_change_relative_formula`): upper shriek base change

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`), **Lemma 9.1** (`lem:base_change_relative_formula`): for a
fibered square of Noetherian algebraic spaces

```
Y' --g'--> Y
|f'        |f
v          v
S' --g---> S
```

with `f` proper, finitely presented and flat, the base change morphism (Stacks 0E5D)
`β_{f,g}(E) : L(g')^* f^! E ⟶ (f')^! Lg^* E` is an isomorphism for every `E ∈ D_qc(S)`.

## Rendering

* For `f` proper, `f^! ≅ f^×` (Lemma 2.22,
  `Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom`), and GL26 defines `β` for `f^!`
  through this isomorphism ("the base change morphisms involving upper shriek functors are the base
  change morphisms of 0E5D induced from these natural isomorphisms").  The lemma is therefore a
  statement about `f^×`, and is rendered for `f^× = Mates.upperTimes`;
  `isIso_upperTimesBeta_app_of_etaleChartBaseChange_of_iso` transports it along any isomorphisms
  `f^× ≅ F`, `(f')^× ≅ F'`.
* `β` is the `^*`-`^×` base change map of GL26 Lemma-Definition 7.15
  (`def:upper_star_upper_cross_bc`, `PullPushData.beta` for `Mates.dqcPullPushData`), the mate of
  `θ⁻¹` for the adjunctions `Rf_* ⊣ f^×`: `upperTimesBeta`.  This is the definition of Stacks 0E5D.
  It is defined for fibered squares of quasi-compact quasi-separated spaces with invertible
  `^*`-`_*` base change map `θ`; `θ` is invertible here because `f` is flat (Stacks 08IR).

## What is proved

`isIso_upperTimesBeta_app_of_etaleChartBaseChange`: Lemma 9.1 **from the two results of the
literature that GL26's proof quotes**,
stated as explicit premises about `f` and its base changes:

* `EtaleChartBaseChange f` (GL26 **Lemma 2.23**, `lem:neeman188`, second part, case (1), in the
  form used): for every base change `f_T : Y_T ⟶ T` of `f` to a Noetherian space `T` and every
  étale `v : U ⟶ T` from an affine scheme, `β_{f_T,v}(E)` is invertible for all `E ∈ D_qc(T)`.
* `AffineBaseChange f` (**Stacks 0E5I (1)**, in the form used): for every base change
  `f_U : Y_U ⟶ U` of `f` to an affine scheme `U` and every morphism `c : W ⟶ U` of affine
  schemes, `β_{f_U,c}(E)` is invertible for all `E ∈ D_qc(U)`.

Both are quantified over the base changes of `f`, so that the stability of "proper, flat, of
finite presentation" and of "Noetherian" under base change is not needed here; for `f` proper,
flat, of finite presentation between Noetherian spaces they are consequences of Lemma 2.23 and of
Stacks 0E5I for those base changes.  Neither is available in the import closure of `Spaces`:

* AxiomMath proves 0E5I (1) for algebraic spaces with both bases affine
  (`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat`,
  `Spaces/DualityRightAdjointBaseChangeAffineIso.lean`), for its own base change map
  `quasicoherentDerivedRightAdjointBaseChangeMap`, in modules whose closure contains
  `MilnorPatching.Relative`;
* Lemma 2.23, second part, case (1) is proved in `SpacesVerified/Duality/` for that map, for `f`
  perfect and flat base change (`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`).

The premises are discharged in `SpacesVerified/BaseChangeAdjoints/BetaBaseChangeMap.lean`, for `f`
proper, flat and of finite presentation, with the identification of `upperTimesBeta` with
AxiomMath's map (both are mates of `θ⁻¹`); the result is
`SpacesVerified.BaseChangeAdjoints.isIso_upperTimesBeta_app_of_isProper_unconditional`.

## Proof

GL26's, with one simplification.  Choose an étale presentation `s : U ⟶ S` by an affine scheme
and an étale presentation `r : W ⟶ S' ×_S U` by an affine scheme; put `t : W ⟶ S'`,
`c : W ⟶ U`, so that `g ∘ t = s ∘ c`.  The outer rectangle over `W ⟶ S` decomposes as
`(f, g)`, `(f', t)` and as `(f, s)`, `(f_U, c)`; by Lemma 7.21 (2)
(`lem:upper_star_upper_cross_pastes_horizontally`) and the chase
`PullPushData.isIso_beta_app_of_cube`, `L(t')^* β_{f,g}(E)` is invertible as soon as
`β_{f,s}(E)`, `β_{f',t}(Lg^*E)` (Lemma 2.23) and `β_{f_U,c}(Ls^*E)` (0E5I) are; and `t'`, a base
change of `t`, is flat and surjective, so `L(t')^*` reflects isomorphisms of `D_qc`
(Lemma 2.14).  GL26 uses the cube over `S' ×_S U` and then a second presentation `W`; taking the
cube over `W` directly needs Lemma 2.23 only for étale maps from affine schemes, and one
application less.

## Generality

"`f` proper and of finite presentation" enters only through the two
premises; the proof uses that `f` is flat and that `S`, `S'` are Noetherian (to apply the first
premise), and `Y`, `Y'` are quasi-compact and quasi-separated (objects of `Sp`), not assumed
Noetherian.

## Inputs

AxiomMath theorems: `Spaces.Tag08F4Input`, `Spaces.Tag08FAInput`, `Duality.Tag0E55Input`,
`Mates.Tag08IRInput`, `BaseChange.CompIsoAgreeInput`, `Mates.TorIndependentOfFlatInput`,
`LP26.QuasiCompactSourceInput`, `Supported.AffineQuasiSeparatedInput`,
`Conservative.FlatPullbackExactInput`, `Conservative.FlatPullbackSupportInput`,
`LP26.SupportEmptyInput`, `Spaces.Tag06UQInput`.  No new input.

## Non-vacuity

`Spaces/BaseChangeAdjoints/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Kernels
  RelativeFM.Spaces.RelPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h0E55 : Duality.Tag0E55Input B S hS)

/-- **The `^*`-`^×` base change map** `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` (Stacks 0E5D; GL26
Lemma-Definition 7.15, `def:upper_star_upper_cross_bc`) of a fibered square of quasi-compact
quasi-separated algebraic spaces with invertible `^*`-`_*` base change map `θ_□`: the mate of
`θ_□⁻¹` for `Rp_* ⊣ p^×` and `Rp'_* ⊣ (p')^×` (`PullPushData.beta` for `Mates.dqcPullPushData`). -/
abbrev upperTimesBeta {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
    {q' : X' ⟶ X} (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (_hθ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq))) :
    upperTimes h08FA h0E55 p ⋙ (dqcPullPushData hZ h08F4 h08FA).pull q' ⟶
      (dqcPullPushData hZ h08F4 h08FA).pull q ⋙ upperTimes h08FA h0E55 p' :=
  (dqcPullPushData hZ h08F4 h08FA).beta (commSq_of_isPullback sq)
    (upperTimesAdj h08F4 h08FA h0E55 p) (upperTimesAdj h08F4 h08FA h0E55 p')

/-- **Base change of `f^×` along étale charts** (GL26 Lemma 2.23, `lem:neeman188`, second part,
case (1), in the form used by Lemma 9.1): for every base change `f_T : Y_T ⟶ T` of `f` to a
Noetherian space `T` and every fibered square over an étale morphism `v : U ⟶ T` from an affine
scheme, `β_{f_T,v}(E) : L(v')^* f_T^× E ⟶ f_U^× Lv^* E` is invertible for all `E ∈ D_qc(T)`.  A
premise of `isIso_upperTimesBeta_app_of_etaleChartBaseChange`; see the module docstring. -/
def EtaleChartBaseChange {Y X : Sp B S hS hZ} (f : Y ⟶ X) : Prop :=
  ∀ {T YT U YU : Sp B S hS hZ} (t : T ⟶ X) (t' : YT ⟶ Y) (fT : YT ⟶ T) (v : U ⟶ T)
    (v' : YU ⟶ YT) (fU : YU ⟶ U), IsPullback t'.hom fT.hom f.hom t.hom →
    IsNoetherian B S hS hZ T.obj.1 → IsAffineSpace B S hS U.obj.1 → IsEtale B S hS v.hom.hom →
    ∀ (sq : IsPullback v'.hom fU.hom fT.hom v.hom)
      (hθ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
      (E : (Dqc T.obj).FullSubcategory), IsIso ((upperTimesBeta h08F4 h08FA h0E55 sq hθ).app E)

/-- **Base change of `f^×` between affine bases** (Stacks 0E5I (1), in the form used by
Lemma 9.1): for every base change `f_U : Y_U ⟶ U` of `f` to an affine scheme `U` and every
fibered square over a morphism `c : W ⟶ U` of affine schemes,
`β_{f_U,c}(E) : L(c')^* f_U^× E ⟶ f_W^× Lc^* E` is invertible for all `E ∈ D_qc(U)`.  A premise of
`isIso_upperTimesBeta_app_of_etaleChartBaseChange`; see the module docstring. -/
def AffineBaseChange {Y X : Sp B S hS hZ} (f : Y ⟶ X) : Prop :=
  ∀ {U YU W YW : Sp B S hS hZ} (s : U ⟶ X) (s' : YU ⟶ Y) (fU : YU ⟶ U) (c : W ⟶ U)
    (c' : YW ⟶ YU) (fW : YW ⟶ W), IsPullback s'.hom fU.hom f.hom s.hom →
    IsAffineSpace B S hS U.obj.1 → IsAffineSpace B S hS W.obj.1 →
    ∀ (sq : IsPullback c'.hom fW.hom fU.hom c.hom)
      (hθ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
      (E : (Dqc U.obj).FullSubcategory), IsIso ((upperTimesBeta h08F4 h08FA h0E55 sq hθ).app E)

/-! ### Fibre products in `Sp` -/

section Pullback

variable (hsrc : LP26.QuasiCompactSourceInput B S hS)

include hsrc in
/-- The fibre product of two morphisms of `Sp` is quasi-compact and quasi-separated: its
projection to the second factor is a base change of a quasi-compact quasi-separated morphism. -/
theorem isQcqs_pullback {Y X U : Sp B S hS hZ} (f : Y ⟶ X) (s : U ⟶ X) :
    IsQcqs hZ (pullback f.hom s.hom) :=
  ⟨hsrc U.obj.2 U.property.1 _
      (isQuasiCompact_of_isPullback' (IsPullback.of_hasPullback f.hom s.hom) (isQcqsHom f).qc),
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ (pullback f.hom s.hom).2
      U.property.2
      (isQuasiSeparated_of_isPullback' (IsPullback.of_hasPullback f.hom s.hom) (isQcqsHom f).qs)⟩

/-- The fibre product `Y ×_X U` of two morphisms of `Sp`, as an object of `Sp`. -/
def pullbackSp {Y X U : Sp B S hS hZ} (f : Y ⟶ X) (s : U ⟶ X) : Sp B S hS hZ :=
  ⟨pullback f.hom s.hom, isQcqs_pullback hsrc f s⟩

/-- The first projection `Y ×_X U ⟶ Y`. -/
def pullbackSp.fst {Y X U : Sp B S hS hZ} (f : Y ⟶ X) (s : U ⟶ X) : pullbackSp hsrc f s ⟶ Y :=
  ObjectProperty.homMk (pullback.fst f.hom s.hom)

/-- The second projection `Y ×_X U ⟶ U`. -/
def pullbackSp.snd {Y X U : Sp B S hS hZ} (f : Y ⟶ X) (s : U ⟶ X) : pullbackSp hsrc f s ⟶ U :=
  ObjectProperty.homMk (pullback.snd f.hom s.hom)

/-- The square of `pullbackSp` is fibered. -/
theorem pullbackSp.isPullback {Y X U : Sp B S hS hZ} (f : Y ⟶ X) (s : U ⟶ X) :
    IsPullback (pullbackSp.fst hsrc f s).hom (pullbackSp.snd hsrc f s).hom f.hom s.hom :=
  IsPullback.of_hasPullback f.hom s.hom

end Pullback

/-! ### Lemma 9.1 -/

section Lemma91

variable (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (hTF : TorIndependentOfFlatInput B S hS) (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (haffqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (h06UQ : Tag06UQInput B S hS)

include hex hsupp hempty h06UQ in
/-- `Lq^*` reflects isomorphisms of `D_qc` for `q` flat and surjective (Lemma 2.14,
`Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`), in the form used for the functors
of `dqcPullPushData`. -/
theorem isIso_of_isIso_pull_map {X' X : Sp B S hS hZ} (q : X' ⟶ X)
    (hq : IsFlat B S hS q.hom.hom) (hqs : IsSurjective B S hS q.hom.hom)
    {E F : (Dqc X.obj).FullSubcategory} (φ : E ⟶ F)
    (h : IsIso (((dqcPullPushData hZ h08F4 h08FA).pull q).map φ)) : IsIso φ := by
  have h' : IsIso ((pull q.hom).map φ.hom) := by
    let e := @asIso _ _ _ _ _ h
    exact ⟨e.inv.hom, congrArg (fun ψ => ψ.hom) e.hom_inv_id,
      congrArg (fun ψ => ψ.hom) e.inv_hom_id⟩
  have h'' : IsIso ((Dqc X.obj).ι.map φ) :=
    Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective hex hsupp hempty h06UQ q.hom hq
        hqs φ.hom E.property F.property
      h'
  exact (ObjectProperty.fullyFaithfulι (Dqc X.obj)).isIso_of_isIso_map φ

include h08IR hA hTF hsrc haffqs hex hsupp hempty h06UQ in
/-- **Lemma 9.1** (`lem:base_change_relative_formula`, upper shriek base change), from GL26
Lemma 2.23 and Stacks 0E5I as explicit premises.  Consider a fibered square of quasi-compact
quasi-separated algebraic spaces `g' : Y' ⟶ Y`, `f' : Y' ⟶ S'`, `f : Y ⟶ S`, `g : S' ⟶ S` (here
`X = S`, `X' = S'`) with `S`, `S'` Noetherian and `f` flat, such that the base changes of `f`
satisfy `EtaleChartBaseChange` (Lemma 2.23 (1)) and `AffineBaseChange` (Stacks 0E5I (1)), as
they do for `f` proper, flat and of finite presentation.  Then the base change morphism
`β_{f,g}(E) : L(g')^* f^× E ⟶ (f')^× Lg^* E` is an isomorphism for every `E ∈ D_qc(S)`.
(`f^× ≅ f^!` for proper `f`, Lemma 2.22; `isIso_upperTimesBeta_app_of_etaleChartBaseChange_of_iso`.)
-/
@[paper GL26 "lem:base_change_relative_formula" "from Lemma 2.23 (1) and Stacks 0E5I as premises"]
theorem isIso_upperTimesBeta_app_of_etaleChartBaseChange {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶ X} {g :
    X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g'.hom f'.hom f.hom g.hom)
    (hXN : IsNoetherian B S hS hZ X.obj.1) (hX'N : IsNoetherian B S hS hZ X'.obj.1)
    (hfl : IsFlat B S hS f.hom.hom) (hét : EtaleChartBaseChange h08F4 h08FA h0E55 f)
    (haff : AffineBaseChange h08F4 h08FA h0E55 f)
    (hθ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
    (E : (Dqc X.obj).FullSubcategory) :
    IsIso ((upperTimesBeta h08F4 h08FA h0E55 sq hθ).app E) := by
  -- an affine étale chart `s : U ⟶ X`
  obtain ⟨U₀, s₀, hU₀, hs₀, hs₀surj⟩ := exists_affine_etale_chart X.obj X.property.1
  let U : Sp B S hS hZ := ⟨yonedaSpace B S hS U₀,
    isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hU₀).1, haffqs hZ U₀ hU₀⟩
  let s : U ⟶ X := ObjectProperty.homMk s₀
  -- `X' ×_X U` is quasi-compact; an affine étale chart `r₀ : W ⟶ X' ×_X U`
  have sqV := IsPullback.of_hasPullback g.hom s₀
  have hfst : IsEtale B S hS (pullback.fst g.hom s₀).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sqV.flip hs₀
  have hfstsurj : IsSurjective B S hS (pullback.fst g.hom s₀).hom :=
    isSurjective_of_isPullback B S hS sqV.flip hs₀surj
  have hVqc : IsQuasiCompactSpace B S hS (pullback g.hom s₀).1 :=
    hsrc X'.obj.2 X'.property.1 _ (isQuasiCompact_of_isPullback' sqV.flip (isQcqsHom s).qc)
  obtain ⟨W₀, r₀, hW₀, hr₀, hr₀surj⟩ := exists_affine_etale_chart (pullback g.hom s₀) hVqc
  let W : Sp B S hS hZ := ⟨yonedaSpace B S hS W₀,
    isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hW₀).1, haffqs hZ W₀ hW₀⟩
  let t : W ⟶ X' := ObjectProperty.homMk (r₀ ≫ pullback.fst g.hom s₀)
  let c : W ⟶ U := ObjectProperty.homMk (r₀ ≫ pullback.snd g.hom s₀)
  have htét : IsEtale B S hS t.hom.hom := isEtale_comp B S hS hr₀ hfst
  have htsurj : IsSurjective B S hS t.hom.hom := isSurjective_comp B S hS hr₀surj hfstsurj
  have hbot : t ≫ g = c ≫ s := ObjectProperty.hom_ext _ (by
    change (r₀ ≫ pullback.fst g.hom s₀) ≫ g.hom = (r₀ ≫ pullback.snd g.hom s₀) ≫ s₀
    rw [Category.assoc, Category.assoc, pullback.condition])
  -- the base changes of `f` to `U` and of `f'` to `W`
  let s₁ := pullbackSp.fst hsrc f s
  let b := pullbackSp.snd hsrc f s
  have sq₂ : IsPullback s₁.hom b.hom f.hom s.hom := pullbackSp.isPullback hsrc f s
  let t' := pullbackSp.fst hsrc f' t
  let fW := pullbackSp.snd hsrc f' t
  have sq₁ : IsPullback t'.hom fW.hom f'.hom t.hom := pullbackSp.isPullback hsrc f' t
  have w : (t'.hom ≫ g'.hom) ≫ f.hom = (fW.hom ≫ c.hom) ≫ s.hom := by
    have h1 : t.hom ≫ g.hom = c.hom ≫ s.hom := congrArg (fun φ => φ.hom) hbot
    rw [Category.assoc, sq.w, ← Category.assoc, sq₁.w, Category.assoc, h1, Category.assoc]
  let a' : pullbackSp hsrc f' t ⟶ pullbackSp hsrc f s :=
    ObjectProperty.homMk (pullback.lift (t'.hom ≫ g'.hom) (fW.hom ≫ c.hom) w)
  have ha'₁ : a'.hom ≫ s₁.hom = t'.hom ≫ g'.hom := pullback.lift_fst _ _ _
  have ha'₂ : a'.hom ≫ b.hom = fW.hom ≫ c.hom := pullback.lift_snd _ _ _
  have sq₃ : IsPullback a'.hom fW.hom b.hom c.hom := by
    have big : IsPullback (a'.hom ≫ s₁.hom) fW.hom f.hom (c.hom ≫ s.hom) := by
      have h1 : t.hom ≫ g.hom = c.hom ≫ s.hom := congrArg (fun φ => φ.hom) hbot
      rw [ha'₁, ← h1]
      exact sq₁.paste_horiz sq
    exact IsPullback.of_right big ha'₂ sq₂
  have htop : t' ≫ g' = a' ≫ s₁ := ObjectProperty.hom_ext _ ha'₁.symm
  -- flatness and the `^*`-`_*` base change maps
  have hf'fl : IsFlat B S hS f'.hom.hom := isFlat_of_isPullback' sq hfl
  have hbfl : IsFlat B S hS b.hom.hom := isFlat_of_isPullback' sq₂ hfl
  have hθ₁ := isIso_theta_of_torIndep h08F4 h08FA h08IR hA sq₁ (hTF f'.hom t.hom hf'fl)
  have hθ₂ := isIso_theta_of_torIndep h08F4 h08FA h08IR hA sq₂ (hTF f.hom s.hom hfl)
  have hθ₃ := isIso_theta_of_torIndep h08F4 h08FA h08IR hA sq₃ (hTF b.hom c.hom hbfl)
  have hθ₁₀ := (dqcPullPushData hZ h08F4 h08FA).isIso_theta_vert_comp (commSq_of_isPullback sq₁)
    (commSq_of_isPullback sq)
  have hθ₃₂ := (dqcPullPushData hZ h08F4 h08FA).isIso_theta_vert_comp (commSq_of_isPullback sq₃)
    (commSq_of_isPullback sq₂)
  -- the base change `t'` of `t` is flat and surjective
  have ht'fl : IsFlat B S hS t'.hom.hom :=
    isFlat_of_isPullback' sq₁.flip (isFlat_of_isEtale B S hS htét)
  have ht'surj : IsSurjective B S hS t'.hom.hom :=
    isSurjective_of_isPullback B S hS sq₁.flip htsurj
  exact (dqcPullPushData hZ h08F4 h08FA).isIso_beta_app_of_cube (commSq_of_isPullback sq)
    (commSq_of_isPullback sq₁) (commSq_of_isPullback sq₂) (commSq_of_isPullback sq₃) htop hbot
    (upperTimesAdj h08F4 h08FA h0E55 f) (upperTimesAdj h08F4 h08FA h0E55 f')
    (upperTimesAdj h08F4 h08FA h0E55 b) (upperTimesAdj h08F4 h08FA h0E55 fW) E
    (hét (𝟙 X) (𝟙 Y) f s s₁ b (IsPullback.id_horiz f.hom) hXN
      (isAffineSpace_yoneda B S hS U₀ hU₀) hs₀ sq₂ hθ₂ E)
    (hét g g' f' t t' fW sq hX'N (isAffineSpace_yoneda B S hS W₀ hW₀) htét sq₁ hθ₁ _)
    (haff s s₁ b c a' fW sq₂ (isAffineSpace_yoneda B S hS U₀ hU₀)
      (isAffineSpace_yoneda B S hS W₀ hW₀) sq₃ hθ₃ _)
    (isIso_of_isIso_pull_map h08F4 h08FA hex hsupp hempty h06UQ t' ht'fl ht'surj _)

include h08IR hA hTF hsrc haffqs hex hsupp hempty h06UQ in
/-- **Lemma 9.1** (`lem:base_change_relative_formula`) for functors isomorphic to `f^×` and
`(f')^×`, e.g. `f^!` and `(f')^!` for proper `f` (Lemma 2.22,
`Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom`): the base change morphism
`L(g')^* F E ⟶ F' Lg^* E` induced by `β_{f,g}` through isomorphisms `e : f^× ≅ F` and
`e' : (f')^× ≅ F'` is an isomorphism. -/
theorem isIso_upperTimesBeta_app_of_etaleChartBaseChange_of_iso {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶
    X} {g : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g'.hom f'.hom f.hom g.hom)
    (hXN : IsNoetherian B S hS hZ X.obj.1) (hX'N : IsNoetherian B S hS hZ X'.obj.1)
    (hfl : IsFlat B S hS f.hom.hom) (hét : EtaleChartBaseChange h08F4 h08FA h0E55 f)
    (haff : AffineBaseChange h08F4 h08FA h0E55 f)
    (hθ : IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
    {F : (Dqc X.obj).FullSubcategory ⥤ (Dqc Y.obj).FullSubcategory}
    {F' : (Dqc X'.obj).FullSubcategory ⥤ (Dqc Y'.obj).FullSubcategory}
    (e : upperTimes h08FA h0E55 f ≅ F) (e' : upperTimes h08FA h0E55 f' ≅ F')
    (E : (Dqc X.obj).FullSubcategory) :
    IsIso (((dqcPullPushData hZ h08F4 h08FA).pull g').map (e.inv.app E) ≫
      (upperTimesBeta h08F4 h08FA h0E55 sq hθ).app E ≫
        e'.hom.app (((dqcPullPushData hZ h08F4 h08FA).pull g).obj E)) := by
  have h := isIso_upperTimesBeta_app_of_etaleChartBaseChange h08F4 h08FA h0E55 h08IR hA hTF hsrc
      haffqs hex hsupp hempty h06UQ sq hXN
    hX'N hfl hét haff hθ E
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    (Iso.isIso_hom (((dqcPullPushData hZ h08F4 h08FA).pull g').mapIso (e.symm.app E)))
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h
      (Iso.isIso_hom (e'.app (((dqcPullPushData hZ h08F4 h08FA).pull g).obj E))))

end Lemma91

end RelativeFM.Spaces.BaseChangeAdjoints
