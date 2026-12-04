/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.BaseChange
import SpacesVerified.Duality.Independence
import SpacesVerified.Conservative
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBaseChangeAffineIso
import StacksFrontier.AlgebraicGeometry.Spaces.SectionSpaceFinitePart
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineTfae
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackPerfect
import
    StacksFrontier.AlgebraicGeometry.Spaces.Perfect.AffineChartwiseBaseChangeSheafHomPseudoCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsCompactGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.DualityPushforwardTraceProper

/-!
# The base change map of `g^×` along a flat morphism, tested on a perfect generator

GL26 `lem:neeman188` (Lemma 2.23), second part, is used in GL26 along étale presentations
`s : U ⟶ X` from affine schemes (proofs of `lem:upper_shriek_coherent_cohomology` and of
the relative dualizing results), which are flat and quasi-affine but neither affine nor open
immersions.  AxiomMath's reduction of Stacks 0E5I
(`AlgebraicGeometry.Space.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isIso`) is
stated for `g` affine; the affineness is used only for three facts about the base change `g'`,
which are taken here as hypotheses (`isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects`):
`g'` is quasi-compact and quasi-separated, `L(g')^*R𝓗om(M, a(K)) ⟶ R𝓗om(L(g')^*M, L(g')^*a(K))`
is invertible, and `Rg'_*` reflects zero objects.  The proof is AxiomMath's, line by line, with
those three facts in place of their derivation from affineness.  This is the argument of
Neeman, arXiv:1406.7599, Lemma 5.20 (ii) (and of Lipman's Lemma 4.6.5).

Nothing is assumed.

## Main results

* `isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects`: The base change map of Stacks 0E5D is an
  isomorphism once it is on a perfect generator (the argument of …
* `isIso_upperTimesBaseChange_app_of_isEtale`: GL26 Lemma 2.23, second part, case (2), along an
  étale quasi-affine morphism (`lem:neeman188`; Stacks 0E5I's …
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hZ : B.Contains (⊤_ Scheme.{u}))

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS hZ Y'.1)
  (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)

/-- **The base change map of Stacks 0E5D is an isomorphism once it is on a perfect generator**
(the argument of Stacks 0E5I; AxiomMath's
`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isIso` with the affineness of `g`
replaced by the three facts about `g'` it was used for). -/
theorem isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects
    (hg'qc : IsQuasiCompact B S hS g'.hom) (hg'qs : IsQuasiSeparated B S hS g'.hom)
    (M : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hM : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) M.obj)
    (hMgen : (ObjectProperty.singleton M).IsWeakTriangulatedGenerator)
    (K : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (hTr : IsIso (smallEtalePushforwardTrace hZ f hXqc hXqs hYqs M K))
    (hTr' : IsIso (smallEtalePushforwardTrace hZ f'
      (isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc)
      (isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs) hY'qs
      ((quasicoherentDerivedModulePullback g').obj M)
      ((quasicoherentDerivedModulePullback g).obj K)))
    (hρ : IsIso (smallEtaleDerivedPullbackSheafHomMap g
      ((derivedModulePushforward B S hS f).obj M.obj) K.obj))
    (hρ' : IsIso (smallEtaleDerivedPullbackSheafHomMap g' M.obj
      ((quasicoherentDerivedRightAdjoint hZ f hXqc hXqs hYqs).obj K).obj))
    (hrefl : ∀ E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X'.1 X'.2,
      IsZero ((quasicoherentDerivedPushforward B S hS g' hg'qc hg'qs).obj E) → IsZero E) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sq hXqc hXqs hYqs hY'qc hY'qs
      hTor).app K) := by
  have hfqc := isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y.2 hYqs hXqc f.hom
  have hfqs := isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ X.2 hXqs f.hom
  have hBCM : IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w M.obj) :=
    isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f g f' g' sq hfqc hfqs hTor
      M.obj M.property
  have hBCH : IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w
      (((smallEtaleDerivedSheafHom B S hS X).obj (op M.obj)).obj
        ((quasicoherentDerivedRightAdjoint hZ f hXqc hXqs hYqs).obj K).obj)) :=
    isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f g f' g' sq hfqc hfqs hTor _
      (qcohDerived_smallEtaleDerivedSheafHom X _ _
        (Or.inr ⟨hM, ((quasicoherentDerivedRightAdjoint hZ f hXqc hXqs hYqs).obj K).property⟩))
  have hρA : IsIso (PullbackInternalHom.pullbackHomMap (smallEtaleDerivedTensor B S hS Y)
      (smallEtaleDerivedTensor B S hS Y') (smallEtaleDerivedPullbackTensorIso g)
      (smallEtaleDerivedSheafHom B S hS Y) (smallEtaleDerivedSheafHom B S hS Y')
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y)
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y')
      ((derivedModulePushforward B S hS f).obj M.obj) K.obj) :=
    (smallEtaleDerivedPullbackSheafHomMap_eq g _ _) ▸ hρ
  have hρ'A : IsIso (PullbackInternalHom.pullbackHomMap (smallEtaleDerivedTensor B S hS X)
      (smallEtaleDerivedTensor B S hS X') (smallEtaleDerivedPullbackTensorIso g')
      (smallEtaleDerivedSheafHom B S hS X) (smallEtaleDerivedSheafHom B S hS X')
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS X') M.obj
      ((quasicoherentDerivedRightAdjoint hZ f hXqc hXqs hYqs).obj K).obj) :=
    (smallEtaleDerivedPullbackSheafHomMap_eq g' _ _) ▸ hρ'
  have hTrA : IsIso (InternalHomTrace.pushforwardTrace (smallEtaleDerivedModuleAdjunction B S hS f)
      (smallEtaleDerivedTensor B S hS X) (smallEtaleDerivedTensor B S hS Y)
      (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedSheafHom B S hS X)
      (smallEtaleDerivedSheafHom B S hS Y)
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y) M.obj
      ((squareAdjF hZ hXqc hXqs hYqs).counit.app K).hom) := hTr
  have hTr'A : IsIso (InternalHomTrace.pushforwardTrace
      (smallEtaleDerivedModuleAdjunction B S hS f')
      (smallEtaleDerivedTensor B S hS X') (smallEtaleDerivedTensor B S hS Y')
      (smallEtaleDerivedPullbackTensorIso f').hom (smallEtaleDerivedSheafHom B S hS X')
      (smallEtaleDerivedSheafHom B S hS Y') (smallEtaleDerivedTensorSheafHomAdjunction B S hS X')
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y')
      ((smallEtaleDerivedModulePullback B S hS g').obj M.obj)
      (((squareAdjF' hZ sq hXqc hXqs hYqs hY'qc hY'qs).counit.app
        ((quasicoherentDerivedModulePullback g).obj K)).hom :
          _ ⟶ (smallEtaleDerivedModulePullback B S hS g).obj K.obj)) := hTr'
  have h := smallEtalePushforwardTrace_baseChange hZ sq hXqc hXqs hYqs hY'qc hY'qs hTor M K
  have h₀ := (congrArg IsIso h).mpr
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ hTrA) hρA)
  have h₂ := isIso_of_isIso_comp₅ _ _ _ _ _ ?_ ?_ ?_ ?_ h₀
  rotate_left
  · exact hBCH
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ hρ'A
  · exact hTr'A
  · exact NatIso.hom_app_isIso _ _
  -- the generator `L(g')^*M` of `D_QCoh(𝒪_{X'})`
  let G := (quasicoherentDerivedModulePullback g').obj M
  have := (quasicoherentDerivedModuleAdjunction B S hS g' hg'qc hg'qs).left_adjoint_additive
  have hgen : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator :=
    ObjectProperty.isWeakTriangulatedGenerator_singleton_map_of_reflects_isZero
      (quasicoherentDerivedModuleAdjunction B S hS g' hg'qc hg'qs)
      hrefl hMgen
  refine Pretriangulated.isIso_of_generator_hom_bijective G hgen _ fun P hP => ?_
  obtain ⟨Y₀, a, e, hY₀⟩ := hP
  rw [ObjectProperty.singleton_iff] at hY₀
  subst hY₀
  have hD := InternalHomTrace.bijective_comp_of_isIso_map
    ((smallEtaleDerivedModuleAdjunction B S hS f').comp
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS X' G.obj)) _ h₂
    ((structureDerived Y')⟦a⟧)
  let eD := pullbackStructureShiftTensorIso f' G.obj a ≪≫
    (((QcohDerived B S hS X').ι.commShiftIso a).app G).symm ≪≫
      (QcohDerived B S hS X').ι.mapIso e.symm
  let α :=
    (quasicoherentDerivedRightAdjointBaseChangeMap hZ sq hXqc hXqs hYqs hY'qc hY'qs hTor).app K
  let e (T : Space.QuasicoherentDerivedCategory.{u, u} B S hS X'.1 X'.2) : (P ⟶ T) ≃ (_ ⟶ T.obj) :=
    { toFun := fun φ => eD.hom ≫ φ.hom
      invFun := fun u => ObjectProperty.homMk (eD.inv ≫ u)
      left_inv := fun φ => by ext; exact eD.inv_hom_id_assoc _
      right_inv := fun u => eD.hom_inv_id_assoc u }
  have key : (fun map : P ⟶ _ => map ≫ α) = (e _).symm ∘ (fun u => u ≫ α.hom) ∘ e _ := by
    funext map
    change map ≫ α = ObjectProperty.homMk (eD.inv ≫ ((eD.hom ≫ map.hom) ≫ α.hom))
    ext
    change map.hom ≫ α.hom = eD.inv ≫ (eD.hom ≫ map.hom) ≫ α.hom
    exact comp_eq_inv_comp_hom_comp_comp eD map.hom α.hom
  rw [key]
  exact (e _).symm.bijective.comp (hD.comp (e _).bijective)

end Square

section Etale

open RelativeFM.Spaces RelativeFM.Spaces.Duality

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **GL26 Lemma 2.23, second part, case (2), along an étale quasi-affine morphism**
(`lem:neeman188`; Stacks 0E5I's argument; Neeman, arXiv:1406.7599, Lemma 5.20 (ii)): in a
cartesian square `W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper and
`v : Y ⟶ Z` étale and quasi-affine (for instance an étale presentation by an affine scheme,
GL26 `lem:quasi_affine_diagonal`), the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an
isomorphism for every `E ∈ D^+_qc(Z)`.

The hypotheses of `isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects`: the trace maps at
`(M, E)` and `(Lu^*M, Lv^*E)` for a perfect generator `M` are invertible (Stacks 0GG5, AxiomMath's
`isIso_smallEtalePushforwardTrace_of_isProper`); `R𝓗om` commutes with the étale pullbacks `Lv^*`,
`Lu^*` (AxiomMath's `isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`); `Ru_*` reflects zero
objects, `u` being quasi-affine (Stacks 03WO; GL26 Lemma 3.2,
`isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`). -/
@[paper GL26 "lem:neeman188" "second part (2), v étale quasi-affine"]
theorem isIso_upperTimesBaseChange_app_of_isEtale (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1) (hYN : IsNoetherian B S hS hZ Y.1)
    (hv : IsEtale B S hS v.hom) (hvqa : Statements.IsQuasiAffineHom v)
    (hvf : IsFlat B S hS v.hom) (E : (Spaces.Dqc Z).FullSubcategory) (hE : DplusQc Z E.obj) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := isNoetherian_of_isProper' hZ f hYN hfp
  have hsq := AlgebraicSpaces.isPullback_hom B S hS sq
  have hu : IsEtale B S hS u.hom :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS hsq W.2 X.2 Y.2 Z.2 hv
  have huqa : Statements.IsQuasiAffineHom u := IsQuasiAffineHom.of_isPullback hsq.flip hvqa
  have huqc : IsQuasiCompact B S hS u.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXN.2.1 hWN.1 u.hom
  have huqs : IsQuasiSeparated B S hS u.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ W.2 hWN.2.1 u.hom
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS hZ X hg.srcQc hg.srcQs
  have hM := (isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs M).1 hMc
  have hLM := (isPseudoCoherent_iff_isCoherent_homology hZ X hXN M).1
    (RingedSite.isPseudoCoherent_of_isPerfect_general _ hM)
  have huM := isPerfect_smallEtaleDerivedModulePullback u M.obj hM
  have hLuM := (isPseudoCoherent_iff_isCoherent_homology hZ W hWN
    ((quasicoherentDerivedModulePullback u).obj M)).1
    (RingedSite.isPseudoCoherent_of_isPerfect_general _ huM)
  have hTr := isIso_smallEtalePushforwardTrace_of_isProper hZ g hgp hXN hZN M.obj ⟨hLM.1, hLM.2⟩
    E.obj hE
  have hTr' := isIso_smallEtalePushforwardTrace_of_isProper hZ f hfp hWN hYN
    ((quasicoherentDerivedModulePullback u).obj M).obj ⟨hLuM.1, hLuM.2⟩
    ((quasicoherentDerivedModulePullback v).obj E).obj
    ⟨isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale v hv E.obj hE.1,
      ((quasicoherentDerivedModulePullback v).obj E).property⟩
  exact isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects hZ sq hg.srcQc hg.srcQs hg.tgtQs
    hYN.1 hYN.2.1 (torIndependent_of_isFlat g hvf) huqc huqs M hM hMgen E hTr hTr'
    (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale v hv _ _)
    (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale u hu _ _)
    (fun E' hE' => (isZero_iff_isZero_obj _).2
        (isZero_of_isZero_push_of_isQuasiAffineHom_unconditional hZ u huqa hWN.1 hWN.2.1
      hXN.2.1 E'.obj E'.property ((isZero_iff_isZero_obj _).1 hE')))

end Etale

end RelativeFM.SpacesVerified.Duality

#print axioms
    RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isEtale
