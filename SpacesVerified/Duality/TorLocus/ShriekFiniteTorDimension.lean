/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.FlatBoundedBaseChange
import SpacesVerified.Duality.TorLocus.Localizing
import SpacesVerified.Duality.TorLocus.CoproductInduction
import SpacesVerified.PerfectLocus.MorphismDescent
import SpacesVerified.Duality.FiniteTorDimension
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactPointSpace
import StacksFrontier.AlgebraicGeometry.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated

/-!
# GL26 Lemma 2.23, first part, case (1): `Lu^*g^! ≅ f^!Lv^*` for `f` of finite tor-dimension

Guisado Villalgordo–Lank (GL26), **Lemma 2.23** (`lem:neeman188`), first part, case (1): for a
cartesian square of `(Sp/S)_{Noeth,sep,fp}`

`W --u--> X`, `W --f--> Y`, `X --g--> Z`, `Y --v--> Z`

with `u`, `v` flat and `f` of finite tor-dimension, the base change morphism
`Lu^*g^! ⟶ f^!Lv^*` is an isomorphism on all of `D_qc(Z)`.  Neeman, *An improvement on the
base-change theorem and the functor f^!*, arXiv:1406.7599 ([Nee23]), Proposition 11.13 (i).

The Lean names follow `SpacesVerified/Duality/ShriekBaseChange.lean`: the square is
`sq : IsPullback u f' f v` with `f : Y ⟶ X` compactified by `c`, `v : X' ⟶ X` flat, and the
hypothesis is on the base change `f' : Y' ⟶ X'` (GL26's `f`).  The statement as printed is
`isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension`; it reduces to the form with `f'`
perfect by Stacks 068B / 069C (`isPerfect_of_hasFiniteTorDimension`).

## Main results

* `exists_isOpenImmersion_isPerfect_of_isFlat`: The open set where `f` is perfect, near the image of
  a flat morphism of finite presentation ([Nee23], the …
* `exists_isOpenImmersion_isPerfect_of_isPullback`: The open set where `f` is perfect, near the
  image of a flat base change ([Nee23], the open set `U` of Theorem …
* `isIso_shriekBaseChange_app_of_isPerfect`: `Lu^*f^! ⟶ f'^!Lv^*` is invertible for `f'` perfect
  (GL26 Lemma 2.23, first part, case (1), `lem:neeman188` …
* `isIso_shriekBaseChange_app_of_isFlat_of_isPerfect`: GL26 Lemma 2.23, first part, case (1), for
  `f'` perfect (`lem:neeman188`; [Nee23], Proposition 11.13 (i)).
* `isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension`: GL26 Lemma 2.23, first part, case
  (1) (`lem:neeman188`; [Nee23], Proposition 11.13 (i)).

## Proof ([Nee23], Proposition 11.13 (i), through Theorem 6.10)

`shriekBaseChange` is `Lj'^*` of the base change map of `(ū, p', p, v)` up to isomorphisms; the
localizing argument (`isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts`) makes it
invertible once `Lj'^*Lū^*p^×` and `Lj'^*p'^×Lv^*` respect coproducts.
* `Lj'^*p'^×Lv^*`: [Nee23, Theorem 6.10], coproduct clause
  (`preservesCoproducts_upperTimes_comp_pullQc`), as `p' ∘ j' = f'` is perfect.
* `Lj'^*Lū^*p^× ≅ Lu^*Lj^*p^×`: `v` is flat and of finite presentation, so `u` is too, and
  `f ∘ u = v ∘ f'` is perfect; hence `f` is perfect on the open image `Y₀` of `u`
  (`exists_isOpenImmersion_isPerfect_of_isPullback`, from Stacks 042S and 069D,
  `SpacesVerified/PerfectLocus/MorphismDescent.lean`), `u` factors through `Y₀`, and Theorem 6.10
  applies to `Y₀ ⟶ Y ⟶ Ȳ` (this is the open set `U` of [Nee23, Theorem 6.10]).

Nothing is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.SpacesVerified.PerfectLocus

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable {Y X X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {v : X' ⟶ X} {u : Y' ⟶ Y}
  {f' : Y' ⟶ X'}

include hZ in
/-- **The open set where `f` is perfect, near the image of a flat morphism of finite
presentation** ([Nee23], the open set `U` of Theorem 6.10): for `w : V ⟶ Y` flat and locally of
finite presentation between Noetherian algebraic spaces and `f : Y ⟶ X` with `f ∘ w` perfect, `w`
factors through an open subspace `Y₀ ⊆ Y`, Noetherian, on which `f` is perfect (Stacks 042S and
069D, `isPerfect_openSubspaceOfPoints_ι_comp`). -/
theorem exists_isOpenImmersion_isPerfect_of_isFlat {V : AlgebraicSpaces B S hS} (w : V ⟶ Y)
    (f : Y ⟶ X) (hYN : IsNoetherian B S hS hZ Y.1) (hVN : IsNoetherian B S hS hZ V.1)
    (hwf : IsFlat B S hS w.hom) (hwlfp : IsLocallyOfFinitePresentation B S hS w.hom)
    (hperf : Space.IsPerfect B S hS (w.hom ≫ f.hom)) :
    ∃ (Y₀ : AlgebraicSpaces B S hS) (ι : Y₀ ⟶ Y) (w₀ : V ⟶ Y₀),
      IsOpenImmersion B S hS ι.hom ∧ w₀ ≫ ι = w ∧ IsNoetherian B S hS hZ Y₀.1 ∧
        Space.IsPerfect B S hS (ι ≫ f).hom := by
  have h₀ := isPerfect_openSubspaceOfPoints_ι_comp V.2 Y.2 X.2 w.hom f.hom hwf hwlfp hperf
  set Wp := Set.range (pointsMap B S hS V.1 w.hom)
  have hWo : IsOpen Wp :=
    (isOpenMap_pointsMap_of_isFlat_of_isLocallyOfFinitePresentation B S hS V.2 Y.2 w.hom hwf
      hwlfp).isOpen_range
  have hsub := isOpenSubspace_openSubspaceOfPoints B S hS Y.2 Wp hWo
  set Y₀ := openSubspaceOfPoints B S hS Y.1 Wp
  let ι : (⟨Y₀.toFunctor, hsub.1⟩ : AlgebraicSpaces B S hS) ⟶ Y := ObjectProperty.homMk Y₀.ι
  have hle := range_le_openSubspaceOfPoints_range_pointsMap w.hom
  let w₀ : V ⟶ ⟨Y₀.toFunctor, hsub.1⟩ := ObjectProperty.homMk (Subfunctor.lift w.hom hle)
  have hw₀ : w₀ ≫ ι = w := ObjectProperty.hom_ext _ (Subfunctor.lift_ι w.hom hle)
  -- `Y₀` is Noetherian
  have : Mono Y₀.ι := mono_of_isOpenImmersion B S hS _ hsub.2
  have hemb : Topology.IsOpenEmbedding (pointsMap B S hS Y₀.toFunctor Y₀.ι) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_pointsMap B S hS _)
      (pointsMap_injective_of_mono B S hS _)
      (isOpenMap_pointsMap_of_isOpenImmersion B S hS Y₀.ι hsub.2)
  have hVc : CompactSpace (points B S hS V.1) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS _ V.2).1 hVN.1
  have hqc : IsQuasiCompactSpace B S hS Y₀.toFunctor := by
    refine (isQuasiCompactSpace_iff_compactSpace_points B S hS _ hsub.1).2 ⟨?_⟩
    refine hemb.isEmbedding.isCompact_iff.2 ?_
    rw [Set.image_univ, range_pointsMap_ι_openSubspaceOfPoints]
    exact isCompact_range (continuous_pointsMap B S hS w.hom)
  have hqs : IsAbsolutelyQuasiSeparated B S hS hZ Y₀.toFunctor :=
    isAbsolutelyQuasiSeparated_of_mono B S hS hZ hsub.1 Y₀.ι inferInstance hYN.2.1
  have hln := isLocallyNoetherian_of_isLocallyOfFiniteType B S hS hsub.1 Y.2 Y₀.ι
    (isLocallyOfFiniteType_of_isEtale' B S hS Y₀.ι (isEtale_of_isOpenImmersion B S hS hsub.2))
    hYN.2.2
  exact ⟨_, ι, w₀, hsub.2, hw₀, ⟨hqc, hqs, hln⟩, h₀⟩

include hZ in
/-- **The open set where `f` is perfect, near the image of a flat base change** ([Nee23], the open
set `U` of Theorem 6.10): in a cartesian square `Y' = Y ×_X X'` of Noetherian algebraic spaces
with `v` flat and locally of finite presentation and `f'` perfect, `u` factors through an open
subspace `Y₀ ⊆ Y`, Noetherian, on which `f` is perfect (Stacks 042S and 069D). -/
theorem exists_isOpenImmersion_isPerfect_of_isPullback (sq : IsPullback u f' f v)
    (hYN : IsNoetherian B S hS hZ Y.1) (hY'N : IsNoetherian B S hS hZ Y'.1)
    (hvf : IsFlat B S hS v.hom) (hvlfp : IsLocallyOfFinitePresentation B S hS v.hom)
    (hf' : Space.IsPerfect B S hS f'.hom) :
    ∃ (Y₀ : AlgebraicSpaces B S hS) (ι : Y₀ ⟶ Y) (u₀ : Y' ⟶ Y₀),
      IsOpenImmersion B S hS ι.hom ∧ u₀ ≫ ι = u ∧ IsNoetherian B S hS hZ Y₀.1 ∧
        Space.IsPerfect B S hS (ι ≫ f).hom := by
  have huf : IsFlat B S hS u.hom :=
    isFlat_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS sq)
      X'.2 X.2 hvf
  have hulfp : IsLocallyOfFinitePresentation B S hS u.hom :=
    (isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq.flip hvlfp
  have hvperf : Space.IsPerfect B S hS v.hom :=
    isPerfect_of_isFlat_of_isLocallyOfFinitePresentation v hvf hvlfp
  have hperf : Space.IsPerfect B S hS (u.hom ≫ f.hom) := by
    have h : (u ≫ f).hom = (f' ≫ v).hom := by rw [sq.w]
    change Space.IsPerfect B S hS (u ≫ f).hom
    rw [h]
    exact isPerfect_comp B S hS (perfect_isEtaleLocalOnSourceAndTarget inferInstance) Y'.2 X'.2
      X.2 _ _ hf' hvperf
  exact exists_isOpenImmersion_isPerfect_of_isFlat u f hYN hY'N huf hulfp hperf

variable (sq : IsPullback u f' f v) (c : Compactification f)

include hZ in
/-- **`Lu^*f^! ⟶ f'^!Lv^*` is invertible for `f'` perfect** (GL26 Lemma 2.23, first part,
case (1), `lem:neeman188`; [Nee23], Proposition 11.13 (i)): for a cartesian square of Noetherian
algebraic spaces with `v` flat and locally of finite presentation and `f'` perfect, the base
change morphism (`shriekBaseChange`, with `f'^!` computed at the base change of the
compactification `c` of `f`) is an isomorphism at every `E ∈ D_qc(X)`. -/
@[paper Nee23 "11.13" "(i), Noetherian spaces, v flat of finite presentation, f perfect"]
theorem isIso_shriekBaseChange_app_of_isPerfect (hXN : IsNoetherian B S hS hZ X.1)
    (hX'N : IsNoetherian B S hS hZ X'.1) (hYN : IsNoetherian B S hS hZ Y.1)
    (hY'N : IsNoetherian B S hS hZ Y'.1) (hvf : IsFlat B S hS v.hom)
    (hvlfp : IsLocallyOfFinitePresentation B S hS v.hom) (hf' : Space.IsPerfect B S hS f'.hom)
    (E : (Spaces.Dqc X).FullSubcategory) :
    IsIso ((shriekBaseChange sq c hXN hX'N hvf).app E) := by
  have hp := pQcqs hZ c hXN.1 hXN.2.1
  have hPN := isNoetherian_of_isProper' hZ c.p hXN c.isProper_p
  have sq₀ := IsPullback.of_hasPullback c.p v
  have hp'p : IsProper B S hS (pullback.snd c.p v).hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq₀ c.isProper_p
  have hP'N := isNoetherian_of_isProper' hZ (pullback.snd c.p v) hX'N hp'p
  have hp' := isQcqsHom_of_isPullback sq₀ hp hX'N.1 hX'N.2.1
  let c' := compactificationBaseChange sq c
  let j' := compactificationBaseChangeJ sq c
  have hj'ét : IsEtale B S hS j'.hom := isEtale_of_isOpenImmersion B S hS c'.isOpenImmersion_j
  have hvqc : IsQuasiCompact B S hS v.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXN.2.1 hX'N.1 v.hom
  have hvqs : IsQuasiSeparated B S hS v.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ X'.2 hX'N.2.1 v.hom
  -- the open subspace `Y₀` of `Y` on which `f` is perfect
  obtain ⟨Y₀, ι, u₀, hι, hu₀, hY₀N, hιf⟩ :=
    exists_isOpenImmersion_isPerfect_of_isPullback sq hYN hY'N hvf hvlfp hf'
  have hu₀qc : IsQuasiCompact B S hS u₀.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y₀.2 hY₀N.2.1 hY'N.1 u₀.hom
  have hu₀qs : IsQuasiSeparated B S hS u₀.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y'.2 hY'N.2.1 u₀.hom
  have hιj : IsEtale B S hS (ι ≫ c.j).hom :=
    isEtale_of_isOpenImmersion B S hS (isOpenImmersion_comp B S hS _ _ hι c.isOpenImmersion_j)
  have hιjp : Space.IsPerfect B S hS ((ι ≫ c.j) ≫ c.p).hom := by
    rw [Category.assoc, c.fac]
    exact hιf
  have hj'u : j' ≫ pullback.fst c.p v = u₀ ≫ ι ≫ c.j := by
    rw [← Category.assoc, hu₀]
    exact pullback.lift_fst _ _ _
  -- the two coproduct clauses
  have hl : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((upperTimes c.p hp ⋙ pullQc (pullback.fst c.p v)) ⋙ pullQc j') := fun J => by
    have h := preservesCoproducts_upperTimes_comp_pullQc hXN c.p (ι ≫ c.j) hp c.isProper_p hPN
      hY₀N hιj hιjp J
    have h₂ : PreservesColimitsOfShape (Discrete J) (pullQc u₀) :=
      preservesCoproducts_pullQc u₀ hu₀qc hu₀qs J
    have e : (upperTimes c.p hp ⋙ pullQc (ι ≫ c.j)) ⋙ pullQc u₀ ≅
        (upperTimes c.p hp ⋙ pullQc (pullback.fst c.p v)) ⋙ pullQc j' :=
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (quasicoherentDerivedModulePullbackCompIso u₀ (ι ≫ c.j) ≪≫
          eqToIso (by rw [hj'u]) ≪≫
          (quasicoherentDerivedModulePullbackCompIso j' (pullback.fst c.p v)).symm) ≪≫
        (Functor.associator _ _ _).symm
    exact @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _ e inferInstance
  have hr : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((pullQc v ⋙ upperTimes (pullback.snd c.p v) hp') ⋙ pullQc j') := fun J => by
    have h₁ := preservesCoproducts_pullQc v hvqc hvqs J
    have h₂ := preservesCoproducts_upperTimes_comp_pullQc hX'N (pullback.snd c.p v) j' hp' hp'p
      hP'N hY'N hj'ét (by rw [pullback.lift_snd]; exact hf') J
    exact preservesColimitsOfShape_of_natIso (Functor.associator _ _ _).symm
  have hγ := isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts sq₀ hp
    c.isProper_p hPN hXN hX'N hvf j' hY'N.1 hY'N.2.1 hl hr E
  simp only [shriekBaseChange]
  exact IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E) hγ

include hZ in
/-- **GL26 Lemma 2.23, first part, case (1), for `f'` perfect** (`lem:neeman188`; [Nee23],
Proposition 11.13 (i)): for a cartesian square of 1-morphisms of `(Sp/S)_{Noeth,sep,fp}` with `u`,
`v` flat and the base change `f'` of `f` perfect, and a compactification `c` of `f` defining
`f^!`, the base change morphism `Lu^*f^! ⟶ f'^!Lv^*` (`shriekBaseChange`) is an isomorphism on all
of `D_qc(X)` (`isIso_shriekBaseChange_app_of_isPerfect`; `u` is flat as a base change of `v`). -/
@[paper GL26 "lem:neeman188" "first part (1), f perfect"]
theorem isIso_shriekBaseChange_app_of_isFlat_of_isPerfect (hf : IsNoethSepFpHom hZ f)
    (_hf' : IsNoethSepFpHom hZ f') (hu : IsNoethSepFpHom hZ u) (hv : IsNoethSepFpHom hZ v)
    (_huf : IsFlat B S hS u.hom) (hvf : IsFlat B S hS v.hom)
    (hf'perf : Space.IsPerfect B S hS f'.hom) (E : (Spaces.Dqc X).FullSubcategory) :
    IsIso ((shriekBaseChange sq c hf.noetherian_target hv.noetherian_source hvf).app E) :=
  isIso_shriekBaseChange_app_of_isPerfect sq c hf.noetherian_target hv.noetherian_source
    hf.noetherian_source hu.noetherian_source hvf hv.finitePresentation.1 hf'perf E

include hZ in
/-- **GL26 Lemma 2.23, first part, case (1)** (`lem:neeman188`; [Nee23], Proposition 11.13 (i)):
for a cartesian square of 1-morphisms of `(Sp/S)_{Noeth,sep,fp}` with `u`, `v` flat and the base
change `f'` of `f` of finite tor-dimension, and a compactification `c` of `f` defining `f^!`, the
base change morphism `Lu^*f^! ⟶ f'^!Lv^*` (`shriekBaseChange`) is an isomorphism on all of
`D_qc(X)`.  `f'` is perfect by Stacks 068B / 069C (`isPerfect_of_hasFiniteTorDimension`). -/
@[paper GL26 "lem:neeman188" "(first part, (1))"]
theorem isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension (hf : IsNoethSepFpHom hZ f)
    (hf' : IsNoethSepFpHom hZ f') (hu : IsNoethSepFpHom hZ u) (hv : IsNoethSepFpHom hZ v)
    (huf : IsFlat B S hS u.hom) (hvf : IsFlat B S hS v.hom) (hftd : HasFiniteTorDimension f')
    (E : (Spaces.Dqc X).FullSubcategory) :
    IsIso ((shriekBaseChange sq c hf.noetherian_target hv.noetherian_source hvf).app E) :=
  isIso_shriekBaseChange_app_of_isFlat_of_isPerfect sq c hf hf' hu hv huf hvf
    (isPerfect_of_hasFiniteTorDimension hZ f' hf'.noetherian_target
      (isFiniteType_of_isNoethSepFpHom hf').1 hftd) E

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.exists_isOpenImmersion_isPerfect_of_isFlat
#print axioms RelativeFM.SpacesVerified.Duality.exists_isOpenImmersion_isPerfect_of_isPullback
#print axioms RelativeFM.SpacesVerified.Duality.isIso_shriekBaseChange_app_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.isIso_shriekBaseChange_app_of_isFlat_of_isPerfect
#print axioms
  RelativeFM.SpacesVerified.Duality.isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension
