/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.FlatPerfectBaseChange
import SpacesVerified.Duality.ShriekBaseChange
import FourierMukai.Tags.Attribute

/-!
# Lemma 2.23, case (2), for a flat base change: flat base change on `D^+_qc`

Guisado Villalgordo–Lank (GL26), **Lemma 2.23** (`lem:neeman188`; Neeman, arXiv:1406.7599,
Theorem 1.8.8), case (2) of both parts, for an arbitrary flat `v`:

* `isIso_upperTimesBaseChange_app_of_isFlat`: **second part, case (2)**: in a cartesian square
  `W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper and `v : Y ⟶ Z` flat, the
  base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D, `upperTimesBaseChange`) is an isomorphism
  for every `E ∈ D^+_qc(Z)`;
* `isIso_shriekBaseChange_app_of_isFlat`: **first part, case (2)**: for `f : Y ⟶ X` with a
  compactification and `v : X' ⟶ X` flat between Noetherian spaces, the base change morphism
  `Lu^*f^!E ⟶ f'^!Lv^*E` (`shriekBaseChange`) is an isomorphism for every `E ∈ D^+_qc(X)`.

This is Stacks 0E9U for algebraic spaces (AxiomMath's `Stacks.Duality.upperShriekFlatBaseChangeIso`
is the scheme case, for schemes of finite type over a Noetherian scheme).  The proof reduces to
Stacks 0E5I (3) (`isIso_upperTimesBaseChange_app_of_isAffine`: `Z` and `Y` affine) by affine étale
charts:

* the base change maps paste along a composite `Y' ⟶ Y ⟶ Z` (Stacks 0E5F,
  `isIso_upperTimesBaseChange_app_comp`), and an isomorphism for the composite descends to `v`
  when the map for `Y' ⟶ Y` is invertible and `Y' ⟶ Y` is flat and surjective, `L(t')^*` being
  conservative (GL26 Lemma 2.14; `isIso_upperTimesBaseChange_app_of_comp`);
* the maps for the étale quasi-affine charts are invertible on `D^+_qc`
  (`isIso_upperTimesBaseChange_app_of_isEtale`), and `Lv^*` preserves `D^+_qc` for `v` flat
  (`isBoundedBelow_pull_of_isFlat`).

First `Z` affine (chart of `Y`), then any `Z` (chart `Z' ⟶ Z`, and `Y ×_Z Z'` in place of `Y`).

## Main results

* `isBoundedBelow_pull_of_isFlat`: `Lv^*` preserves `D^+` for `v` flat.
* `dplusQc_pullQc_of_isFlat`: `Lv^*` maps `D^+_qc(X)` into `D^+_qc(Y)` for `v` flat.
* `isIso_upperTimesBaseChange_app_congr₂`: The base change map of a square depends on its top and
  bottom arrows only through their values.
* `upperTimesBaseChange_paste_app`: The base change maps paste (Stacks 0E5F).
* `isIso_upperTimesBaseChange_app_comp`: Pasting isomorphisms.
* `isIso_upperTimesBaseChange_app_of_comp`: Descent of isomorphisms along a flat surjective base
  change.
* `isIso_upperTimesBaseChange_app_of_isFlat_of_isAffine`: Lemma 2.23, second part, case (2), over an
  affine base (`lem:neeman188`).
* `isIso_upperTimesBaseChange_app_of_isFlat`: GL26 Lemma 2.23, second part, case (2)
  (`lem:neeman188`; Neeman, arXiv:1406.7599, Theorem 1.8.8; Stacks 0E9U).
* `isIso_shriekBaseChange_app_of_isFlat`: GL26 Lemma 2.23, first part, case (2) (`lem:neeman188`;
  Stacks 0E9U for algebraic spaces).
* `upperTimesBaseChange_flat_nonVacuity`: Non-vacuity of Lemma 2.23, case (2), for a flat base
  change (`lem:neeman188`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Lv^*` preserves `D^+` for `v` flat**: `Hⁱ(Lv^*E) ≅ v^*Hⁱ(E)` (Stacks 08DW for the flat
morphism of ringed topoi; `Conservative.homologyPullIsoOfIsFlat`). -/
theorem isBoundedBelow_pull_of_isFlat {X Y : AlgebraicSpaces B S hS} (v : Y ⟶ X)
    (hv : IsFlat B S hS v.hom) {E : D B S hS X} (hE : DerivedCategoryB.IsBoundedBelow E) :
    DerivedCategoryB.IsBoundedBelow ((pull v).obj E) := by
  have : (modulePullback B S hS v).IsLeftAdjoint :=
    (modulePullbackAdjunction B S hS v).isLeftAdjoint
  have : (modulePullback B S hS v).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  obtain ⟨n₀, hn₀⟩ := hE
  exact ⟨n₀, fun n hn => ((modulePullback B S hS v).map_isZero (hn₀ n hn)).of_iso
    (Conservative.homologyPullIsoOfIsFlat (flatPullbackExact B S hS) v hv n E)⟩

/-- `Lv^*` maps `D^+_qc(X)` into `D^+_qc(Y)` for `v` flat. -/
theorem dplusQc_pullQc_of_isFlat {X Y : AlgebraicSpaces B S hS} (v : Y ⟶ X)
    (hv : IsFlat B S hS v.hom) {E : (Spaces.Dqc X).FullSubcategory} (hE : DplusQc X E.obj) :
    DplusQc Y ((pullQc v).obj E).obj :=
  ⟨isBoundedBelow_pull_of_isFlat v hv hE.1, ((pullQc v).obj E).property⟩

variable (hZ : B.Contains (⊤_ Scheme.{u}))

section Paste

variable {W X Y Z W' Y' : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z}
  {v : Y ⟶ Z} {t' : W' ⟶ W} {f' : W' ⟶ Y'} {t : Y' ⟶ Y}
  (sq : IsPullback u f g v) (sqt : IsPullback t' f' f t) (hg : IsQcqsHom hZ g)
  (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS hZ Y'.1)
  (hv : IsFlat B S hS v.hom) (ht : IsFlat B S hS t.hom) (htv : IsFlat B S hS (t ≫ v).hom)

/-- The base change map of a square depends on its top and bottom arrows only through their
values. -/
theorem isIso_upperTimesBaseChange_app_congr₂ {u₁ u₂ : W ⟶ X} {v₁ v₂ : Y ⟶ Z} (hu : u₁ = u₂)
    (hv : v₁ = v₂) (sq₁ : IsPullback u₁ f g v₁) (sq₂ : IsPullback u₂ f g v₂)
    (hv₁ : IsFlat B S hS v₁.hom) (hv₂ : IsFlat B S hS v₂.hom) (E : (Spaces.Dqc Z).FullSubcategory)
    (h₁ : IsIso ((upperTimesBaseChange sq₁ hg hYqc hYqs hv₁).app E)) :
    IsIso ((upperTimesBaseChange sq₂ hg hYqc hYqs hv₂).app E) := by
  subst hu hv
  exact h₁

include hY'qc hY'qs in
/-- **The base change maps paste** (Stacks 0E5F): for cartesian squares over `t : Y' ⟶ Y` and
`v : Y ⟶ Z`, the base change map of the rectangle at `E` is, up to the isomorphisms
`L(t' ∘ u)^* ≅ Lt'^*Lu^*` and `L(v ∘ t)^* ≅ Lt^*Lv^*`, `Lt'^*` of the map of the right square at
`E` followed by the map of the left square at `Lv^*E`. -/
theorem upperTimesBaseChange_paste_app (E : (Spaces.Dqc Z).FullSubcategory) :
    (upperTimesBaseChange (sqt.paste_horiz sq) hg hY'qc hY'qs htv).app E =
      (quasicoherentDerivedModulePullbackCompIso t' u).inv.app ((upperTimes g hg).obj E) ≫
        (pullQc t').map ((upperTimesBaseChange sq hg hYqc hYqs hv).app E) ≫
          (upperTimesBaseChange sqt (isQcqsHom_of_isPullback sq hg hYqc hYqs) hY'qc hY'qs
            ht).app ((pullQc v).obj E) ≫
            (upperTimes f' (isQcqsHom_of_isPullback (sqt.paste_horiz sq) hg hY'qc hY'qs)).map
              ((quasicoherentDerivedModulePullbackCompIso t v).hom.app E) := by
  have hf := isQcqsHom_of_isPullback sq hg hYqc hYqs
  exact quasicoherentDerivedRightAdjointBaseChangeMap_horizontal hZ sq sqt hg.srcQc hg.srcQs
    hg.tgtQs hf.srcQc hf.srcQs hYqc hYqs hY'qc hY'qs (torIndependent_of_isFlat g hv)
    (torIndependent_of_isFlat f ht) E

include hY'qc hY'qs in
/-- **Pasting isomorphisms**: if the base change map of the right square is invertible at `E`
and that of the left square at `Lv^*E`, the base change map of the rectangle is invertible at
`E`. -/
theorem isIso_upperTimesBaseChange_app_comp (E : (Spaces.Dqc Z).FullSubcategory)
    (hr : IsIso ((upperTimesBaseChange sq hg hYqc hYqs hv).app E))
    (hl : IsIso ((upperTimesBaseChange sqt (isQcqsHom_of_isPullback sq hg hYqc hYqs) hY'qc hY'qs
      ht).app ((pullQc v).obj E))) :
    IsIso ((upperTimesBaseChange (sqt.paste_horiz sq) hg hY'qc hY'qs htv).app E) := by
  rw [upperTimesBaseChange_paste_app hZ sq sqt hg hYqc hYqs hY'qc hY'qs hv ht htv E]
  exact IsIso.comp_isIso'
    (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso t' u).app _).inv))
    (IsIso.comp_isIso' (Iso.isIso_hom ((pullQc t').mapIso (@asIso _ _ _ _ _ hr)))
      (IsIso.comp_isIso' hl
        (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso t v).app E).hom)))

include hY'qc hY'qs in
/-- **Descent of isomorphisms along a flat surjective base change**: if the base change map of
the rectangle is invertible at `E`, that of the left square at `Lv^*E`, and `t' : W' ⟶ W` is
flat and surjective, then the base change map of the right square is invertible at `E`
(`Lt'^*` reflects isomorphisms, GL26 Lemma 2.14). -/
theorem isIso_upperTimesBaseChange_app_of_comp (ht' : Statements.IsFlatHom t')
    (ht's : IsSurjective B S hS t'.hom) (E : (Spaces.Dqc Z).FullSubcategory)
    (ho : IsIso ((upperTimesBaseChange (sqt.paste_horiz sq) hg hY'qc hY'qs htv).app E))
    (hl : IsIso ((upperTimesBaseChange sqt (isQcqsHom_of_isPullback sq hg hYqc hYqs) hY'qc hY'qs
      ht).app ((pullQc v).obj E))) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hv).app E) := by
  rw [upperTimesBaseChange_paste_app hZ sq sqt hg hYqc hYqs hY'qc hY'qs hv ht htv E] at ho
  have h₁ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso t' u).app _).inv)) ho
  have h₂ := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (IsIso.comp_isIso' hl
    (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso t v).app E).hom)) h₁
  let φ := (upperTimesBaseChange sq hg hYqc hYqs hv).app E
  have hφ : IsIso ((pull t').map φ.hom) :=
    Iso.isIso_hom ((ObjectProperty.ι _).mapIso (@asIso _ _ _ _ _ h₂))
  have := isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional t' ht' ht's φ.hom
    ((upperTimes g hg ⋙ pullQc u).obj E).property
    ((pullQc v ⋙ upperTimes f (isQcqsHom_of_isPullback sq hg hYqc hYqs)).obj E).property hφ
  have : IsIso ((ObjectProperty.ι (Spaces.Dqc W)).map φ) := this
  exact isIso_of_reflects_iso φ (ObjectProperty.ι _)

end Paste

section Affine

variable {U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  {W X Y : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y}
  {g : X ⟶ ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩}
  {v : Y ⟶ ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩}

/-- **Lemma 2.23, second part, case (2), over an affine base** (`lem:neeman188`): for `Z` an
affine Noetherian scheme and `Y` any Noetherian space, `Lu^*g^×E ≅ f^×Lv^*E` for
`E ∈ D^+_qc(Z)`.  For an affine étale surjective chart `t : Y' ⟶ Y`, the map of the rectangle
over `v ∘ t` is invertible by Stacks 0E5I (3) (`isIso_upperTimesBaseChange_app_of_isAffine`), that
of the square
over `t` at `Lv^*E ∈ D^+_qc(Y)` by the étale case, and the map for `v` descends along
`t' : W ×_Y Y' ⟶ W`. -/
theorem isIso_upperTimesBaseChange_app_of_isFlat_of_isAffine (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom)
    (hZN : IsNoetherian B S hS hZ (yoneda.obj U)) (hYN : IsNoetherian B S hS hZ Y.1)
    (hvf : IsFlat B S hS v.hom) (E : (Spaces.Dqc _).FullSubcategory) (hE : DplusQc _ E.obj) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := isNoetherian_of_isProper' hZ f hYN hfp
  have hf : IsQcqsHom hZ f := isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1
  -- an affine étale surjective chart `t : Y' ⟶ Y`
  obtain ⟨V, htsurj, htaff, -, hY'N, htqa⟩ := exists_noetherian_chart hZ Y hYN
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left) := htaff
  let t := chartToSpace B S hS Y V
  have htét : IsEtale B S hS t.hom := isEtale_chartToSpace B S hS Y V
  have htf : IsFlat B S hS t.hom := isFlat_of_isEtale B S hS htét
  have sqt := IsPullback.of_hasPullback f t
  have htvf : IsFlat B S hS (t ≫ v).hom :=
    isFlat_comp B S hS (chartSpace B S hS Y V).2 Y.2 (isAlgebraicSpace_yoneda B S hS U) t.hom
      v.hom htf hvf
  -- the rectangle, from an affine scheme to an affine scheme (Stacks 0E5I (3))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V.1.left ⟶ U, representedSpaceMap B S hS v₀ = t ≫ v :=
    ⟨Yoneda.fullyFaithful.preimage (t ≫ v).hom,
      ObjectProperty.hom_ext _ (Yoneda.fullyFaithful.map_preimage _)⟩
  have hv₀f : IsFlat B S hS (representedSpaceMap B S hS v₀).hom := hv₀ ▸ htvf
  have ho := isIso_upperTimesBaseChange_app_congr₂ hZ hg hY'N.1 hY'N.2.1 rfl hv₀
    (hv₀.symm ▸ sqt.paste_horiz sq) (sqt.paste_horiz sq) hv₀f htvf E
    (isIso_upperTimesBaseChange_app_of_isAffine v₀ (hv₀.symm ▸ sqt.paste_horiz sq) hgp hg hZN hY'N.1
        hY'N.2.1 hv₀f
      E hE.1)
  -- the square over the étale chart `t`, at `Lv^*E ∈ D^+_qc(Y)`
  have hl := isIso_upperTimesBaseChange_app_of_isEtale hZ sqt hf hfp hWN hYN hY'N htét htqa htf
    ((pullQc v).obj E) (dplusQc_pullQc_of_isFlat v hvf hE)
  exact isIso_upperTimesBaseChange_app_of_comp hZ sq sqt hg hYN.1 hYN.2.1 hY'N.1 hY'N.2.1 hvf htf
    htvf (isFlat_of_isPullback_of_isAlgebraicSpace B S hS
      (AlgebraicSpaces.isPullback_hom B S hS sqt) (chartSpace B S hS Y V).2 Y.2 htf)
    (isSurjective_of_isPullback B S hS sqt.flip htsurj) E ho hl

end Affine

section General

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **GL26 Lemma 2.23, second part, case (2)** (`lem:neeman188`; Neeman, arXiv:1406.7599,
Theorem 1.8.8; Stacks 0E9U): in a cartesian square `W = X ×_Z Y` of Noetherian algebraic spaces
with `g : X ⟶ Z` proper and `v : Y ⟶ Z` flat, the base change map `Lu^*g^×E ⟶ f^×Lv^*E`
(Stacks 0E5D) is an isomorphism for every `E ∈ D^+_qc(Z)`.

Proof: for an affine étale surjective chart `s : Z' ⟶ Z` and `Y₁ = Y ×_Z Z'`, the rectangle
`W₁ = W ×_Y Y₁` over `Y₁ ⟶ Z' ⟶ Z` is the pasting of the square over `s` (invertible at `E`, the
étale case) and the square over `v₁ : Y₁ ⟶ Z'` (invertible at `Ls^*E`,
`isIso_upperTimesBaseChange_app_of_isFlat_of_isAffine`); the same rectangle over
`Y₁ ⟶ Y ⟶ Z` is the pasting of the square over `v` and the square over the étale quasi-affine
`s₁ : Y₁ ⟶ Y` (invertible at `Lv^*E`), so the map for `v` descends along the flat surjective
`W₁ ⟶ W`. -/
@[paper GL26 "lem:neeman188" "second part, (2)"]
theorem isIso_upperTimesBaseChange_app_of_isFlat (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
    (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1) (hYN : IsNoetherian B S hS hZ Y.1)
    (hvf : IsFlat B S hS v.hom) (E : (Spaces.Dqc Z).FullSubcategory) (hE : DplusQc Z E.obj) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := isNoetherian_of_isProper' hZ f hYN hfp
  have hf : IsQcqsHom hZ f := isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1
  -- an affine étale surjective chart `s : Z' ⟶ Z`
  obtain ⟨V, hssurj, hsaff, -, hZ'N, hsqa⟩ := exists_noetherian_chart hZ Z hZN
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left) := hsaff
  let s := chartToSpace B S hS Z V
  have hsét : IsEtale B S hS s.hom := isEtale_chartToSpace B S hS Z V
  have hsf : IsFlat B S hS s.hom := isFlat_of_isEtale B S hS hsét
  -- `Y₁ = Y ×_Z Z'`, with `s₁ : Y₁ ⟶ Y` étale quasi-affine and `v₁ : Y₁ ⟶ Z'` flat
  have sqY := IsPullback.of_hasPullback v s
  have hsqY := AlgebraicSpaces.isPullback_hom B S hS sqY
  let s₁ := pullback.fst v s
  let v₁ := pullback.snd v s
  have hs₁ét : IsEtale B S hS s₁.hom :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS hsqY (pullback v s).2 Y.2
      (chartSpace B S hS Z V).2 Z.2 hsét
  have hs₁f : IsFlat B S hS s₁.hom := isFlat_of_isEtale B S hS hs₁ét
  have hs₁qa : Statements.IsQuasiAffineHom s₁ := IsQuasiAffineHom.of_isPullback hsqY.flip hsqa
  have hv₁f : IsFlat B S hS v₁.hom :=
    isFlat_of_isPullback_of_isAlgebraicSpace B S hS hsqY.flip Y.2 Z.2 hvf
  have hY₁N : IsNoetherian B S hS hZ (pullback v s).1 :=
    ⟨isQuasiCompactSpace_of_isPullback hZ sqY hYN.1 hZN.2.1 hZ'N.1,
      isAbsolutelyQuasiSeparated_of_isPullback hZ sqY hYN.2.1 hZ'N.2.1,
      isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (pullback v s).2 Y.2 s₁.hom
        (isLocallyOfFiniteType_of_isEtale' B S hS s₁.hom hs₁ét) hYN.2.2⟩
  -- `X' = X ×_Z Z'` and `W₁ = W ×_Y Y₁`
  have sqs := IsPullback.of_hasPullback g s
  have hg'p : IsProper B S hS (pullback.snd g s).hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqs hgp
  have hX'N := isNoetherian_of_isProper' hZ (pullback.snd g s) hZ'N hg'p
  have hg' : IsQcqsHom hZ (pullback.snd g s) := isQcqsHom_of_isPullback sqs hg hZ'N.1 hZ'N.2.1
  have sqt := IsPullback.of_hasPullback f s₁
  let u₁ : pullback f s₁ ⟶ pullback g s :=
    pullback.lift (pullback.fst f s₁ ≫ u) (pullback.snd f s₁ ≫ v₁) (by
      rw [Category.assoc, sq.w, ← Category.assoc, pullback.condition, Category.assoc,
        Category.assoc, pullback.condition])
  have sql : IsPullback u₁ (pullback.snd f s₁) (pullback.snd g s) v₁ :=
    IsPullback.of_right (by rw [pullback.lift_fst, ← pullback.condition]; exact sqt.paste_horiz sq)
      (pullback.lift_snd _ _ _) sqs
  have hsv₁f : IsFlat B S hS (v₁ ≫ s).hom :=
    isFlat_comp B S hS (pullback v s).2 (chartSpace B S hS Z V).2 Z.2 v₁.hom s.hom hv₁f hsf
  have hs₁vf : IsFlat B S hS (s₁ ≫ v).hom :=
    isFlat_comp B S hS (pullback v s).2 Y.2 Z.2 s₁.hom v.hom hs₁f hvf
  -- the rectangle over `Y₁ ⟶ Z' ⟶ Z`
  have hr := isIso_upperTimesBaseChange_app_of_isEtale hZ sqs hg hgp hXN hZN hZ'N hsét hsqa hsf E hE
  have hl := isIso_upperTimesBaseChange_app_of_isFlat_of_isAffine (U := V.1.left) hZ sql hg' hg'p
    hZ'N hY₁N hv₁f ((pullQc s).obj E) (dplusQc_pullQc_of_isFlat s hsf hE)
  have ho := isIso_upperTimesBaseChange_app_comp hZ sqs sql hg hZ'N.1 hZ'N.2.1 hY₁N.1 hY₁N.2.1 hsf
    hv₁f hsv₁f E hr hl
  have ho' := isIso_upperTimesBaseChange_app_congr₂ hZ hg hY₁N.1 hY₁N.2.1 (pullback.lift_fst _ _ _)
    pullback.condition.symm (sql.paste_horiz sqs) (sqt.paste_horiz sq) hsv₁f hs₁vf E ho
  -- the square over `s₁ : Y₁ ⟶ Y`, at `Lv^*E`
  have hY₁ := isIso_upperTimesBaseChange_app_of_isEtale hZ sqt hf hfp hWN hYN hY₁N hs₁ét hs₁qa
    hs₁f ((pullQc v).obj E) (dplusQc_pullQc_of_isFlat v hvf hE)
  exact isIso_upperTimesBaseChange_app_of_comp hZ sq sqt hg hYN.1 hYN.2.1 hY₁N.1 hY₁N.2.1 hvf
    hs₁f hs₁vf (isFlat_of_isPullback_of_isAlgebraicSpace B S hS
      (AlgebraicSpaces.isPullback_hom B S hS sqt) (pullback v s).2 Y.2 hs₁f)
    (isSurjective_of_isPullback B S hS sqt.flip
      (isSurjective_of_isPullback B S hS sqY.flip hssurj)) E ho' hY₁

end General

section Shriek

variable {Y X X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {v : X' ⟶ X} {u : Y' ⟶ Y}
  {f' : Y' ⟶ X'} (sq : IsPullback u f' f v) (c : Compactification f)
  (hXN : IsNoetherian B S hS hZ X.1) (hX'N : IsNoetherian B S hS hZ X'.1)
  (hvf : IsFlat B S hS v.hom)

include hZ in
/-- **GL26 Lemma 2.23, first part, case (2)** (`lem:neeman188`; Stacks 0E9U for algebraic
spaces): for `f : Y ⟶ X` with a compactification `c`, `v : X' ⟶ X` flat and `X`, `X'`
Noetherian, the base change morphism `Lu^*f^!E ⟶ f'^!Lv^*E` (`shriekBaseChange`, with `f'^!`
computed at the base change of `c`) is an isomorphism for every `E ∈ D^+_qc(X)`: it is `Lj'^*` of
the base change map of `(ū, p', p, v)` (`isIso_shriekBaseChange_app`), invertible by the second
part (`isIso_upperTimesBaseChange_app_of_isFlat`). -/
@[paper GL26 "lem:neeman188" "first part, (2)"]
theorem isIso_shriekBaseChange_app_of_isFlat (E : (Spaces.Dqc X).FullSubcategory)
    (hE : DplusQc X E.obj) : IsIso ((shriekBaseChange sq c hXN hX'N hvf).app E) :=
  isIso_shriekBaseChange_app sq c hXN hX'N hvf E
    (isIso_upperTimesBaseChange_app_of_isFlat hZ (IsPullback.of_hasPullback c.p v) _ c.isProper_p
      (isNoetherian_of_isProper' hZ c.p hXN c.isProper_p) hXN hX'N hvf E hE)

end Shriek

/-- **Non-vacuity of Lemma 2.23, case (2), for a flat base change** (`lem:neeman188`),
unconditionally: over an affine, locally Noetherian base `S`, the square of identities of `h_S`
over `v = h(𝟙_S)` (flat) has `g = 𝟙_{h_S}` proper and `h_S` Noetherian, the zero object lies in
`D^+_qc(h_S)`, and `isIso_upperTimesBaseChange_app_of_isFlat` applies to it. -/
theorem upperTimesBaseChange_flat_nonVacuity (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom hZ (𝟙 (baseSpace B S hS)))
      (hN : IsNoetherian B S hS hZ (baseSpace B S hS).1)
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      Statements.IsProperHom (𝟙 (baseSpace B S hS)) ∧
        DplusQc (baseSpace B S hS) (zeroQc (baseSpace B S hS)).obj ∧
        IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app (zeroQc _)) := by
  obtain ⟨sq, hg, hN, hv, hp, -, -, hE, -⟩ := upperTimesBaseChange_etale_nonVacuity B S hS hZ
  exact ⟨sq, hg, hN, hv, hp, hE,
    isIso_upperTimesBaseChange_app_of_isFlat hZ sq hg hp hN hN hN hv _ hE⟩

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_comp
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_comp
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isFlat
#print axioms RelativeFM.SpacesVerified.Duality.isIso_shriekBaseChange_app_of_isFlat
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_flat_nonVacuity
