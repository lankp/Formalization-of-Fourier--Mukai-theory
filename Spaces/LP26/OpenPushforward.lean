/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.LP26.Inputs
import Spaces.BaseChange.TorIndependence
import Spaces.Supported.CompactGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSupportInvariance
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackBounded
import FourierMukai.Tags.Attribute

/-!
# LP26 Lemma 5.7: `Rj_*` along a quasi-compact open immersion, over algebraic spaces

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), **Lemma 5.7**
(`lem:qcqs_open_pushforward`): for `j : U ⟶ X` a quasi-compact open immersion of algebraic
spaces with `X` quasi-compact,

1. `Rj_* : D_qc(U) ⥤ D_qc(X)` (it lands in `D_qc(X)`) preserves small coproducts;
2. there is `r ≥ 0` with `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}_qc(X)`;
3. for any open `V ⊆ |U|`, the same holds for the restriction
   `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ V}(X)`.

`push_of_isOpenImmersion` states 1–2 and the fact that `Rj_*` sends `D_{qc,|U| ∖ V}(U)` into
`D_{qc,|X| ∖ V}(X)`; `push_of_isOpenImmersion_supported` states 1–2 for the restricted functor.

## Proof

LP26's proof, step by step.  An open immersion is a monomorphism, hence quasi-separated
(`isQuasiSeparated_of_mono'`, AxiomMath's two-line proof, reproduced).

* `Rj_*` maps `D_qc(U)` into `D_qc(X)` (Stacks 08FA, `Spaces.Tag08FAInput`) and preserves
  coproducts (Stacks 08FB, `Tag08FBInput`).
* The bound.  `X` being quasi-compact, it has an étale surjective presentation `s : W ⟶ X` by an
  affine scheme (Stacks 03H6; AxiomMath's
  `isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`).  In the fibered square
  `s' : U ×_X W ⟶ U`, `j' : U ×_X W ⟶ W`, the base change `j'` is a quasi-compact open immersion
  (Stacks 03HF and the stability of open immersions under base change).  By Lipman's
  Proposition 3.9.2 (`exists_nonneg_forall_isLE_push_obj`) there is `r ≥ 0` with
  `Rj'_* D^{≤ 0}_qc(U ×_X W) ⊆ D^{≤ r}(W)`.  For `E ∈ D^{≤ 0}_qc(U)`, `L(s')^*E` lies in
  `D^{≤ 0}_qc(U ×_X W)` (Stacks 08F4, `Spaces.Tag08F4Input`, and the right t-exactness of `L(-)^*`),
  and, `s` being flat, the square is Tor independent (Stacks 08IP,
  `Mates.TorIndependentOfFlatInput`, `Mates.TorIndependentSymmInput`), so
  `Ls^* Rj_* E ≅ Rj'_* L(s')^* E` by Stacks 08IR (`Mates.Tag08IRInput`) and
  `Ls^* Rj_* E ∈ D^{≤ r}(W)`.  As `s` is étale, `Hⁱ(Ls^* Rj_* E)` is the restriction of
  `Hⁱ(Rj_* E)` to `W` (`smallEtaleDerivedModulePullbackIsoEtale`,
  `Functor.mapDerivedCategoryHomologyIso`); its support
  is the preimage of that of `Hⁱ(Rj_* E)` (AxiomMath's
  `supportOfSheaf_toSheaf_etaleModulePullback`), so, `s` being surjective, a sheaf on `X` whose
  restriction to `W` vanishes has empty support and is zero (Stacks 04K5, `SupportEmptyInput`).
  Hence `Hⁱ(Rj_* E) = 0` for `i > r`.
* The support (`push_dqcSupported`).  For `E ∈ D_{qc,|U| ∖ V}(U)`, let `ι : V ⟶ U` be the open
  subspace with points `V` (Stacks 03BZ, AxiomMath's `openSubspaceOfPoints`) and `v = ι ≫ j`, the
  open immersion of the open subspace of `X` with points `j(V)`.  As `v` factors through the
  monomorphism `j`, the base change of `j` along `v` is the identity of `V`; `v` being flat (étale),
  by Stacks 08IR `Lv^* Rj_* E ≅ R(𝟙)_* Lι^* E`, and `Lι^* E`, the restriction of `E` to `V`, is
  zero (Stacks 08GF, 04K5, `PullbackDisjointInput`).  An object whose restriction along the étale
  `v` vanishes is supported off `|v|(|V|) = j(V)` (`EtaleRestrictionSupportInput`).
* The restricted statements of `push_of_isOpenImmersion_supported` follow, since coproducts and the
  bound are computed in `D(𝒪)`.

## Rendering

* `Rj_*` is `Spaces.push j` (AxiomMath's `smallEtaleDerivedModulePushforward`) on all of `D(𝒪_U)`;
  that it lands in `D_qc(X)` is Stacks 08FA (1) (`Spaces.Tag08FAInput`).
* The declarations of this file state the lemma on `D(𝒪)`: "preserves small coproducts" is the
  preservation by `Rj_*` of the coproduct of every `Type u`-indexed family of objects of
  `D_qc(U)`.  They are variants; the statement as printed, for the functors
  `Rj_* : D_qc(U) ⥤ D_qc(X)` and `D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)`, is
  `preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion` (`Spaces/LP26/OpenPushforwardQc.lean`).
* `D^{≤ n}` is `E.IsLE n` (Mathlib's standard `t`-structure on `D(𝒪)`).
* `j(V)` is the image of `V` under the points map of `j`, and `|X| ∖ V` is `(j '' V)ᶜ`.
* LP26 notes that `U ×_X W` is a scheme, to apply Lipman's proposition (stated for schemes);
  `exists_nonneg_forall_isLE_push_obj` is stated for algebraic spaces, so this is not needed.
  LP26 deduces `L(s')^*E ∈ D^{≤ 0}` from the flatness of `s'`; the derived pullback along any
  morphism is right t-exact (AxiomMath's `isLE_smallEtaleDerivedModulePullback_obj`).

## Assumptions

`Spaces.Tag08FAInput`, `Spaces.Tag08F4Input`, the tagged AxiomMath inputs `Tag08FBInput`,
`Tag08FABoundInput`, `SupportEmptyInput`, `PullbackDisjointInput`,
`EtaleRestrictionSupportInput` (`Spaces/LP26/Inputs.lean`) and `Mates.Tag08IRInput`,
`Mates.TorIndependentOfFlatInput`, `Mates.TorIndependentSymmInput`
(`Spaces/BaseChange/TorIndependence.lean`); nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.LP26

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

open Supported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An isomorphism of presheaves on the big fppf site is quasi-compact.  This is AxiomMath's
`AlgebraicGeometry.Space.isQuasiCompact_of_isIso` (`Stacks/QuasiSeparatedDiagonal.lean`,
outside the import list), reproduced with its proof (Apache 2.0). -/
theorem isQuasiCompact_of_isIso' {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G)
    [IsIso e] : IsQuasiCompact B S hS e := by
  intro Z _ hqc g
  have : IsIso (pullback.fst g e) := (IsPullback.of_hasPullback g e).isIso_fst_of_isIso
  exact hqc.of_iso B S hS (asIso (pullback.fst g e)).symm

/-- A monomorphism of presheaves on the big fppf site is quasi-separated: its diagonal is an
isomorphism.  AxiomMath's `AlgebraicGeometry.Space.isQuasiSeparated_of_mono`
(`Stacks/QuasiSeparatedDiagonal.lean`, outside the import list), reproduced with its proof. -/
theorem isQuasiSeparated_of_mono' {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ G)
    [Mono g] : IsQuasiSeparated B S hS g :=
  isQuasiCompact_of_isIso' (pullback.diagonal g)

/-- An open immersion of algebraic spaces is quasi-separated. -/
theorem isQuasiSeparated_of_isOpenImmersion {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) : IsQuasiSeparated B S hS j.hom :=
  have : Mono j.hom := mono_of_presheaf_isOpenImmersion hj
  isQuasiSeparated_of_mono' j.hom

/-- **Lipman, Proposition 3.9.2**, for algebraic spaces, in the form LP26 uses in the proof of
Lemma 5.7 (`lem:qcqs_open_pushforward`): for a quasi-compact quasi-separated morphism
`f : X ⟶ Y` of algebraic spaces with `Y` quasi-compact, there is `r ≥ 0` with
`Rf_* D^{≤ 0}_qc(X) ⊆ D^{≤ r}(Y)`.

Source: J. Lipman, *Notes on derived functors and Grothendieck duality* (2009), Proposition
3.9.2, stated there for schemes.  Proved from the uniform bound of Stacks 08FA (2)
(`Tag08FABoundInput`). -/
@[paper Lip09 "3.9.2" "(3.9.2.3), for algebraic spaces"]
theorem exists_nonneg_forall_isLE_push_obj (h08FAb : Tag08FABoundInput B S hS)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (hY : IsQuasiCompactSpace B S hS Y.1) :
    ∃ r : ℤ, 0 ≤ r ∧ ∀ E : D B S hS X, Dqc X E → E.IsLE 0 → ((push f).obj E).IsLE r := by
  obtain ⟨N, hN⟩ := h08FAb f hfqc hfqs hY
  refine ⟨max N 0, le_max_right _ _, fun E hE h0 => ?_⟩
  have := hN E hE 0 h0
  rw [zero_add] at this
  exact DerivedCategory.TStructure.t.isLE_of_le _ N (max N 0) (le_max_left _ _)

section

variable {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)

/-- **Support under `Rj_*`** (part of Lemma 5.7, `lem:qcqs_open_pushforward`): for `j` a
quasi-compact open immersion and `V ⊆ |U|` open, `Rj_*` sends `D_{qc,|U| ∖ V}(U)` into
`D_{qc,|X| ∖ j(V)}(X)`.  LP26's argument: with `v : V ⟶ X` the open subspace with points `j(V)`,
the base change of `j` along `v` is the identity of `V`, and `v` is flat, so by Stacks 08IR
`Lv^* Rj_* E` is the restriction of `E` to `V`, which is zero; hence `Rj_* E` is supported on
`|X| ∖ j(V)`.  `Rj_* E ∈ D_qc(X)` is Stacks 08FA (1). -/
theorem push_dqcSupported (h08FA : Tag08FAInput B S hS) (h08IR : Mates.Tag08IRInput B S hS)
    (hTorFlat : Mates.TorIndependentOfFlatInput B S hS)
    (hTorSymm : Mates.TorIndependentSymmInput B S hS) (hdisj : PullbackDisjointInput B S hS)
    (hres : EtaleRestrictionSupportInput B S hS)
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (V : Set (points B S hS U.1)) (hV : IsOpen V) {E : D B S hS U}
    (hE : DqcSupported U Vᶜ E) :
    DqcSupported X (pointsMap B S hS U.1 j.hom '' V)ᶜ ((push j).obj E) := by
  have hjqs := isQuasiSeparated_of_isOpenImmersion j hj
  refine ⟨h08FA j hjqc hjqs E hE.1, ?_⟩
  -- the open subspace `ι : V ⟶ U` with points `V`, and `v = ι ≫ j`
  have hVsub := isOpenSubspace_openSubspaceOfPoints B S hS U.2 V hV
  let V' : AlgebraicSpaces B S hS := ⟨(openSubspaceOfPoints B S hS U.1 V).toFunctor, hVsub.1⟩
  let ι : V' ⟶ U := ObjectProperty.homMk (openSubspaceOfPoints B S hS U.1 V).ι
  have hrange : Set.range (pointsMap B S hS V'.1 ι.hom) = V :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS V
  have hjet := isEtale_of_isOpenImmersion B S hS hj
  have hv : IsEtale B S hS (ι ≫ j).hom :=
    isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hVsub.2) hjet
  -- `v` factors through the monomorphism `j`: the base change of `j` along `v` is `𝟙 V`
  have : Mono j := Functor.mono_of_mono_map (ObjectProperty.ι _)
    (mono_of_presheaf_isOpenImmersion hj)
  have sq : IsPullback ι (𝟙 V') j (ι ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  -- Stacks 08IR, the square being Tor independent as `v` is flat:
  -- `Lv^* Rj_* E ≅ R(𝟙)_* Lι^* E`
  have := h08IR sq hjqc hjqs (hTorSymm (hTorFlat (ι ≫ j) j (isFlat_of_isEtale B S hS hv))) E hE.1
  let e : (pull (ι ≫ j)).obj ((push j).obj E) ≅ (push (𝟙 V')).obj ((pull ι).obj E) :=
    asIso (Stacks.CategoryTheory.BaseChange.map (pullPushAdj j) (pullPushAdj (𝟙 V'))
      (BaseChange.moduleCompIso (𝟙 V') (ι ≫ j))
      (BaseChange.moduleCompIso ι j ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w)) E)
  -- the restriction `Lι^* E` of `E` to `V` is zero, as `E` is supported on `|U| ∖ V`
  have h0 : IsZero ((pull ι).obj E) :=
    hdisj ι Vᶜ E hE.2 (by rw [hrange]; exact disjoint_compl_right)
  have h1 : IsZero ((pull (ι ≫ j)).obj ((push j).obj E)) :=
    (isZero_push_obj (𝟙 V') h0).of_iso e
  -- hence `Rj_* E` is supported off `|v|(|V|) = j(V)`
  have h2 := hres (ι ≫ j) hv _
    (h1.of_iso ((smallEtaleDerivedModulePullbackIsoEtale B S hS _ hv).app _).symm)
  have hrange' : Set.range (pointsMap B S hS V'.1 (ι ≫ j).hom) =
      pointsMap B S hS U.1 j.hom '' V := by
    rw [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp, Set.range_comp, hrange]
  rwa [hrange'] at h2

end

/-- **Lemma 5.7** (`lem:qcqs_open_pushforward`), variant on `D(𝒪)`: let `j : U ⟶ X` be a
quasi-compact open immersion of algebraic spaces with `X` quasi-compact.  Then

1. `Rj_*` sends `D_qc(U)` into `D_qc(X)`;
2. `Rj_*` preserves the (`Type u`-indexed) coproducts of objects of `D_qc(U)`;
3. there is `r ≥ 0` with `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}(X)`;
4. for every open `V ⊆ |U|`, `Rj_*` sends `D_{qc,|U| ∖ V}(U)` into `D_{qc,|X| ∖ j(V)}(X)`.

The statement as printed, for the functors between the full subcategories, is
`preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion` (`Spaces/LP26/OpenPushforwardQc.lean`).
The proof is
LP26's (module docstring, "Proof"): 1 and 2 are Stacks 08FA and 08FB; 3 is Lipman's Proposition
3.9.2 (`exists_nonneg_forall_isLE_push_obj`) on an affine étale presentation `s : W ⟶ X`,
transported by Stacks 08IR along the flat `s` and detected on cohomology sheaves along `s`; 4 is
`push_dqcSupported`. -/
@[paper LP26 "lem:qcqs_open_pushforward" "D(𝒪) form"]
theorem push_of_isOpenImmersion (h08FA : Tag08FAInput B S hS) (h08FB : Tag08FBInput B S hS)
    (h08FAb : Tag08FABoundInput B S hS) (h08F4 : Tag08F4Input B S hS)
    (h08IR : Mates.Tag08IRInput B S hS) (hTorFlat : Mates.TorIndependentOfFlatInput B S hS)
    (hTorSymm : Mates.TorIndependentSymmInput B S hS) (hempty : SupportEmptyInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    {U X : AlgebraicSpaces B S hS} (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hX : IsQuasiCompactSpace B S hS X.1) :
    (∀ E : D B S hS U, Dqc U E → Dqc X ((push j).obj E)) ∧
      (∀ {I : Type u} (E : I → D B S hS U), (∀ i, Dqc U (E i)) →
        PreservesColimit (Discrete.functor E) (push j)) ∧
      (∃ r : ℤ, 0 ≤ r ∧ ∀ E : D B S hS U, Dqc U E → E.IsLE 0 → ((push j).obj E).IsLE r) ∧
      (∀ V : Set (points B S hS U.1), IsOpen V → ∀ E : D B S hS U, DqcSupported U Vᶜ E →
        DqcSupported X (pointsMap B S hS U.1 j.hom '' V)ᶜ ((push j).obj E)) := by
  have hjqs := isQuasiSeparated_of_isOpenImmersion j hj
  refine ⟨fun E hE => h08FA j hjqc hjqs E hE, fun E hE => h08FB j hjqc hjqs E hE, ?_,
    fun V hV E hE => push_dqcSupported j h08FA h08IR hTorFlat hTorSymm hdisj hres hj hjqc V hV hE⟩
  -- an étale surjective presentation `s : W ⟶ X` by an affine scheme (Stacks 03H6)
  obtain ⟨W₀, s₀, hW₀, hs₀surj, hs₀⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  let W := yonedaSpace B S hS W₀
  let s : W ⟶ X := ObjectProperty.homMk s₀
  have hs : IsEtale B S hS s.hom := hs₀
  have hssurj : IsSurjective B S hS s.hom :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 W₀ s₀).1 hs₀surj
  have hWqc : IsQuasiCompactSpace B S hS W.1 :=
    isQuasiCompact_yoneda_of_compact B S hS W₀ inferInstance
  clear_value s W
  -- the fibered square `s' : U ×_X W ⟶ U`, `j' : U ×_X W ⟶ W`; `j'` is a quasi-compact open
  -- immersion
  have sq := IsPullback.of_hasPullback j s
  have hsq := AlgebraicSpaces.isPullback_hom B S hS sq
  have hj'qc : IsQuasiCompact B S hS (pullback.snd j s).hom :=
    isQuasiCompact_of_isPullback B S hS hsq hjqc
  have hj' : IsOpenImmersion B S hS (pullback.snd j s).hom := by
    have : (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange _
    exact MorphismProperty.of_isPullback hsq hj
  -- Lipman, Proposition 3.9.2: `Rj'_* D^{≤ 0}_qc(U ×_X W) ⊆ D^{≤ r}(W)`
  obtain ⟨r, hr, hb⟩ := exists_nonneg_forall_isLE_push_obj h08FAb (pullback.snd j s) hj'qc
    (isQuasiSeparated_of_isOpenImmersion _ hj') hWqc
  refine ⟨r, hr, fun E hE h0 => ?_⟩
  -- `L(s')^* E ∈ D^{≤ 0}_qc(U ×_X W)`
  have hE' : Dqc _ ((pull (pullback.fst j s)).obj E) := h08F4 _ E hE
  have h0' : ((pull (pullback.fst j s)).obj E).IsLE 0 :=
    isLE_smallEtaleDerivedModulePullback_obj _ E 0 h0
  -- Stacks 08IR, the square being Tor independent as `s` is flat:
  -- `Ls^* Rj_* E ≅ Rj'_* L(s')^* E ∈ D^{≤ r}(W)`
  have := h08IR sq hjqc hjqs (hTorSymm (hTorFlat s j (isFlat_of_isEtale B S hS hs))) E hE
  let e : (pull s).obj ((push j).obj E) ≅ (push (pullback.snd j s)).obj
      ((pull (pullback.fst j s)).obj E) :=
    asIso (Stacks.CategoryTheory.BaseChange.map (pullPushAdj j) (pullPushAdj (pullback.snd j s))
      (BaseChange.moduleCompIso (pullback.snd j s) s)
      (BaseChange.moduleCompIso (pullback.fst j s) j ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w)) E)
  have h1 : ((pull s).obj ((push j).obj E)).IsLE r :=
    have := hb _ hE' h0'
    DerivedCategory.TStructure.t.isLE_of_iso e.symm r
  -- `Hⁱ(Ls^* Rj_* E)` is the restriction of `Hⁱ(Rj_* E)` to `W` (`s` étale), and a sheaf on `X`
  -- whose restriction to `W` vanishes is zero (`s` surjective)
  rw [DerivedCategory.isLE_iff]
  intro i hi
  let H := (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
    ((push j).obj E)
  have h2 : IsZero ((etaleModulePullback.{u, u} B S hS s hs).obj H) :=
    ((DerivedCategory.isLE_iff _ r).1 h1 i hi).of_iso
      ((((etaleModulePullback.{u, u} B S hS s hs).mapDerivedCategoryHomologyIso i).app
        ((push j).obj E)).symm ≪≫
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS W.1 W.2) i).mapIso
          ((smallEtaleDerivedModulePullbackIsoEtale B S hS s hs).app ((push j).obj E))).symm)
  have h3 := (hempty W _).2 h2
  rw [supportOfSheaf_toSheaf_etaleModulePullback B S hS s hs] at h3
  refine (hempty X H).1 (Set.eq_empty_of_forall_notMem fun x hx => ?_)
  obtain ⟨w, rfl⟩ := hssurj x
  exact Set.eq_empty_iff_forall_notMem.1 h3 w hx

/-- **Lemma 5.7** (`lem:qcqs_open_pushforward`), last clause, variant on `D(𝒪)`: for `j : U ⟶ X`
a quasi-compact open immersion with `X` quasi-compact and `V ⊆ |U|` open, the restriction
`Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)` is defined (lands in the target), preserves the
coproducts of families of objects of `D_{qc,|U| ∖ V}(U)`, and there is `r ≥ 0` with
`Rj_* D^{≤ 0}_{qc,|U| ∖ V}(U) ⊆ D^{≤ r}_{qc,|X| ∖ j(V)}(X)`. -/
@[paper LP26 "lem:qcqs_open_pushforward" "D(𝒪) form, restricted functor"]
theorem push_of_isOpenImmersion_supported (h08FA : Tag08FAInput B S hS)
    (h08FB : Tag08FBInput B S hS)
    (h08FAb : Tag08FABoundInput B S hS) (h08F4 : Tag08F4Input B S hS)
    (h08IR : Mates.Tag08IRInput B S hS) (hTorFlat : Mates.TorIndependentOfFlatInput B S hS)
    (hTorSymm : Mates.TorIndependentSymmInput B S hS) (hempty : SupportEmptyInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    {U X : AlgebraicSpaces B S hS} (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hX : IsQuasiCompactSpace B S hS X.1)
    (V : Set (points B S hS U.1)) (hV : IsOpen V) :
    (∀ E : D B S hS U, DqcSupported U Vᶜ E →
        DqcSupported X (pointsMap B S hS U.1 j.hom '' V)ᶜ ((push j).obj E)) ∧
      (∀ {I : Type u} (E : I → D B S hS U), (∀ i, DqcSupported U Vᶜ (E i)) →
        PreservesColimit (Discrete.functor E) (push j)) ∧
      (∃ r : ℤ, 0 ≤ r ∧ ∀ E : D B S hS U, DqcSupported U Vᶜ E → E.IsLE 0 →
        DqcSupported X (pointsMap B S hS U.1 j.hom '' V)ᶜ ((push j).obj E) ∧
          ((push j).obj E).IsLE r) := by
  obtain ⟨-, hcop, ⟨r, hr, hb⟩, hsupp⟩ :=
    push_of_isOpenImmersion h08FA h08FB h08FAb h08F4 h08IR hTorFlat hTorSymm hempty hdisj hres j
      hj hjqc hX
  exact ⟨hsupp V hV, fun E hE => hcop E fun i => (hE i).1,
    ⟨r, hr, fun E hE h0 => ⟨hsupp V hV E hE, hb E hE.1 h0⟩⟩⟩

end RelativeFM.Spaces.LP26
