/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.CoproductClause
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPushforwardCoproductQuasicoherent
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.NoetherianDerivedEquivalence

/-!
# The coproduct clause of Neeman's Theorem 6.10 over a Noetherian base

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), **Theorem 6.10**, coproduct clause, for the trivial square (`v = id`), over any
Noetherian algebraic space `Z`: for `g : X ⟶ Z` proper and `a : V ⟶ X` étale with `g ∘ a`
perfect, `La^*g^× : D_qc(Z) ⥤ D_qc(V)` respects coproducts
(`preservesCoproducts_upperTimes_comp_pullQc`).

## Main results

* `pushQcPullQcIso`: Flat base change for the direct image on `D_qc` (Stacks 08IR).
* `pushQcUpperTimesIso`: `(-)^×` commutes with flat direct images.
* `isPerfect_of_isIso`: An isomorphism of algebraic spaces is perfect (it is étale).
* `preservesCoproducts_upperTimes_comp_pullQc_of_isAffineSpace`: [Nee23, Theorem 6.10], coproduct
  clause, for the trivial square over an affine base.
* `preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc`: The step on an affine étale `y : Y ⟶ Z`.
* `preservesColimit_comp_of_preservesColimit`: If `F` and `F ⋙ H` preserve the colimit of `K`, which
  exists, then `H` preserves the colimit of `K ⋙ F`.
* `preservesCoproducts_upperTimes_comp_pullQc`: [Nee23, Theorem 6.10], coproduct clause, for the
  trivial square.

## Proof

[Nee23] passes from an affine étale cover of `Z` to `Z` by Proposition 6.8.  Here the passage is
the induction principle of Stacks 08GP with the natural Mayer–Vietoris triangles of Stacks 08JK,
as AxiomMath runs it for direct images
(`isIso_sigmaComparison_derivedPushforward_of_affine_quasicoherent`, applied to `x = 𝟙_Z` and the
exact functor `G = La^* ∘ g^× ∘ DQ_Z`, `DQ_Z` the coherator).  On an affine `y : Y ⟶ Z` étale
over `Z`, with `X_Y = X ×_Z Y`, `V_Y = V ×_X X_Y`:

`La^*g^×Ry_* ≅ La^*Ry_{X*}g_Y^× ≅ Ry_{V*}La_Y^*g_Y^×`

(flat base change for the direct image, Stacks 08IR, and its conjugate for `(-)^×`), and
`La_Y^*g_Y^×` respects coproducts by the affine case
(`preservesCoproducts_upperTimes_comp_pullQc_of_isAffine_base`).  Nothing is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

section BaseChange

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **Flat base change for the direct image on `D_qc`** (Stacks 08IR): for a cartesian square
`W = X ×_Z Y` with `v` flat, `Lv^* ∘ Rg_* ≅ Rf_* ∘ Lu^*` (AxiomMath's
`quasicoherentDerivedBaseChange`, invertible for Tor independent squares). -/
def pushQcPullQcIso (sq : IsPullback u f g v) (hgqc : IsQuasiCompact B S hS g.hom)
    (hgqs : IsQuasiSeparated B S hS g.hom) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (hvf : IsFlat B S hS v.hom) :
    pushQc g hgqc hgqs ⋙ pullQc v ≅ pullQc u ⋙ pushQc f hfqc hfqs :=
  @asIso _ _ _ _ (quasicoherentDerivedBaseChange g v f u sq.w hgqc hgqs hfqc hfqs)
    (isIso_quasicoherentDerivedBaseChange _ _ _ _ _ _ _ _ _ fun K =>
      isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g v f u sq hgqc hgqs
        (torIndependent_of_isFlat g hvf) K.obj K.property)

/-- **`(-)^×` commutes with flat direct images**: for a cartesian square `W = X ×_Z Y` with `v`
flat, `g^× ∘ Rv_* ≅ Ru_* ∘ f^×`, the conjugate of `pushQcPullQcIso` (uniqueness of right
adjoints). -/
def pushQcUpperTimesIso (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g) (hf : IsQcqsHom hZ f)
    (hvqc : IsQuasiCompact B S hS v.hom) (hvqs : IsQuasiSeparated B S hS v.hom)
    (huqc : IsQuasiCompact B S hS u.hom) (huqs : IsQuasiSeparated B S hS u.hom)
    (hvf : IsFlat B S hS v.hom) :
    pushQc v hvqc hvqs ⋙ upperTimes g hg ≅ upperTimes f hf ⋙ pushQc u huqc huqs :=
  (((upperTimesAdj g hg).comp
      (quasicoherentDerivedModuleAdjunction B S hS v hvqc hvqs)).ofNatIsoLeft
    (pushQcPullQcIso sq hg.qc hg.qs hf.qc hf.qs hvf)).rightAdjointUniq
    ((quasicoherentDerivedModuleAdjunction B S hS u huqc huqs).comp (upperTimesAdj f hf))

end BaseChange

/-- An isomorphism of algebraic spaces is perfect (it is étale). -/
theorem isPerfect_of_isIso {X Y : AlgebraicSpaces B S hS} (e : X ⟶ Y) [IsIso e.hom] :
    Space.IsPerfect B S hS e.hom :=
  isPerfect_of_isFlat_of_isLocallyOfFinitePresentation e
    (isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS e.hom))
    (isLocallyOfFinitePresentation_of_isEtale B S hS (isEtale_of_isIso B S hS e.hom))

/-- **[Nee23, Theorem 6.10], coproduct clause, for the trivial square over an affine base**, for
a base which is affine up to isomorphism (`IsAffineSpace`). -/
theorem preservesCoproducts_upperTimes_comp_pullQc_of_isAffineSpace {X Z V : AlgebraicSpaces B S hS}
    (hZa : IsAffineSpace B S hS Z.1) (hZN : Space.IsNoetherian B S hS hZ Z.1) (g : X ⟶ Z)
    (a : V ⟶ X) (hg : IsQcqsHom hZ g) (hgp : Space.IsProper B S hS g.hom)
    (hXN : Space.IsNoetherian B S hS hZ X.1) (hVN : Space.IsNoetherian B S hS hZ V.1)
    (hét : IsEtale B S hS a.hom) (hperf : Space.IsPerfect B S hS (a ≫ g).hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc a) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hZa
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj T) := hT
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T) :=
    (exists_atlas_iff_of_representable B S hS Z.1 (fun W : Scheme.{u} => IsLocallyNoetherian W)
      T e).1 hZN.2.2
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) := {}
  let eZ : Z ≅ representedSpace T := (ObjectProperty.fullyFaithfulι _).preimageIso e
  have heZ : IsIso eZ.hom.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map eZ.hom))
  have heZ' : IsIso eZ.inv.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map eZ.inv))
  have hTN : Space.IsNoetherian B S hS hZ (representedSpace T).1 :=
    isNoetherian_yoneda_of_isNoetherian T
  let g' := g ≫ eZ.hom
  have hg' : IsQcqsHom hZ g' := isQcqsHom_of_qcqs hZ _ hXN.1 hXN.2.1 hTN.2.1
  have hg'p : Space.IsProper B S hS g'.hom :=
    isProper_comp' B S hS _ _ Z.2 (representedSpace T).2 hgp (isProper_of_isIso B S hS _)
  have hperf' : Space.IsPerfect B S hS (a ≫ g').hom := by
    change Space.IsPerfect B S hS ((a ≫ g) ≫ eZ.hom).hom
    exact isPerfect_comp B S hS (perfect_isEtaleLocalOnSourceAndTarget inferInstance) V.2 Z.2
      (representedSpace T).2 _ _ hperf (isPerfect_of_isIso eZ.hom)
  have h := preservesCoproducts_upperTimes_comp_pullQc_of_isAffine_base g' a hg' hg'p hXN hVN hét
    hperf' J
  have hinv : IsQcqsHom hZ eZ.inv := isQcqsHom_of_qcqs hZ _ hTN.1 hTN.2.1 hZN.2.1
  have hg'inv : IsQcqsHom hZ (g' ≫ eZ.inv) := isQcqsHom_of_qcqs hZ _ hXN.1 hXN.2.1 hZN.2.1
  have := preservesCoproducts_upperTimes_of_isProper_of_isPerfect eZ.inv hinv
    (isProper_of_isIso B S hS _) (isPerfect_of_isIso eZ.inv) hZN J
  have e' : upperTimes eZ.inv hinv ⋙ (upperTimes g' hg' ⋙ pullQc a) ≅
      upperTimes g hg ⋙ pullQc a :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      ((upperTimesCompIso (tag08FA B S hS) (tag0E55 B S hS) g' eZ.inv hg' hinv hg'inv).symm ≪≫
        upperTimesCongr (by simp [g']) hg'inv hg) _
  exact preservesColimitsOfShape_of_natIso e'

/-- **The step on an affine étale `y : Y ⟶ Z`**: `La^*g^×Ry_* ≅ Ry_{V*}La_Y^*g_Y^×`
(`pushQcUpperTimesIso`, `pushQcPullQcIso`) respects coproducts, `La_Y^*g_Y^×` doing so by the
affine case. -/
theorem preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc {X Y Z V : AlgebraicSpaces B S hS}
    (y : Y ⟶ Z) (hy : IsEtale B S hS y.hom) (hYa : IsAffineSpace B S hS Y.1)
    (hZN : Space.IsNoetherian B S hS hZ Z.1) (g : X ⟶ Z) (a : V ⟶ X) (hg : IsQcqsHom hZ g)
    (hgp : Space.IsProper B S hS g.hom) (hXN : Space.IsNoetherian B S hS hZ X.1)
    (hVN : Space.IsNoetherian B S hS hZ V.1) (hét : IsEtale B S hS a.hom)
    (hperf : Space.IsPerfect B S hS (a ≫ g).hom) (hyqc : IsQuasiCompact B S hS y.hom)
    (hyqs : IsQuasiSeparated B S hS y.hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (pushQc y hyqc hyqs ⋙ upperTimes g hg ⋙ pullQc a) := by
  have hYN : Space.IsNoetherian B S hS hZ Y.1 :=
    isNoetherian_of_isEtale_of_isAffineSpace B S hS hZ Y.2 Z.2 y.hom hy hYa hZN.2.2
  have hyf : IsFlat B S hS y.hom := isFlat_of_isEtale B S hS hy
  -- `X_Y = X ×_Z Y` and `V_Y = V ×_X X_Y`
  have sqX := IsPullback.of_hasPullback g y
  set xY := pullback.fst g y
  set gY := pullback.snd g y
  have sqV := IsPullback.of_hasPullback a xY
  set vY := pullback.fst a xY
  set aY := pullback.snd a xY
  have hgYp : Space.IsProper B S hS gY.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqX hgp
  have hXYN := isNoetherian_of_isProper' hZ gY hYN hgYp
  have hgY : IsQcqsHom hZ gY := isQcqsHom_of_qcqs hZ _ hXYN.1 hXYN.2.1 hYN.2.1
  have hxY : IsQcqsHom hZ xY := isQcqsHom_of_qcqs hZ _ hXYN.1 hXYN.2.1 hXN.2.1
  have haYét : IsEtale B S hS aY.hom :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS
      sqV.flip) (pullback a xY).2 (pullback g y).2 V.2 X.2 hét
  have hVYN : Space.IsNoetherian B S hS hZ (pullback a xY).1 :=
    ⟨isQuasiCompactSpace_of_isPullback hZ sqV hVN.1 hXN.2.1 hXYN.1,
      isAbsolutelyQuasiSeparated_of_isPullback hZ sqV hVN.2.1 hXYN.2.1,
      isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (pullback a xY).2 (pullback g y).2
        aY.hom (isLocallyOfFiniteType_of_isEtale' B S hS aY.hom haYét) hXYN.2.2⟩
  have hvY : IsQcqsHom hZ vY := isQcqsHom_of_qcqs hZ _ hVYN.1 hVYN.2.1 hVN.2.1
  have hperfY : Space.IsPerfect B S hS (aY ≫ gY).hom :=
    isPerfect_of_isPullback_of_isFlat B S hS inferInstance (sqV.paste_vert sqX) hyf hperf
  have h := preservesCoproducts_upperTimes_comp_pullQc_of_isAffineSpace hYa hYN gY aY hgY hgYp
    hXYN hVYN haYét hperfY J
  have := preservesCoproducts_quasicoherentDerivedPushforward B S hS vY hvY.qc hvY.qs J
  have : PreservesColimitsOfShape (Discrete J) (pushQc vY hvY.qc hvY.qs) := this
  have e : (upperTimes gY hgY ⋙ pullQc aY) ⋙ pushQc vY hvY.qc hvY.qs ≅
      pushQc y hyqc hyqs ⋙ upperTimes g hg ⋙ pullQc a :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (pushQcPullQcIso sqV.flip hxY.qc hxY.qs hvY.qc hvY.qs
        (isFlat_of_isEtale B S hS hét)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (pushQcUpperTimesIso sqX hg hgY hyqc hyqs hxY.qc hxY.qs hyf).symm _ ≪≫
      Functor.associator _ _ _
  exact preservesColimitsOfShape_of_natIso e

/-- If `F` and `F ⋙ H` preserve the colimit of `K`, which exists, then `H` preserves the colimit of
`K ⋙ F`. -/
theorem preservesColimit_comp_of_preservesColimit {C D E : Type*} [Category C] [Category D]
    [Category E] {I : Type*} [Category I] (K : I ⥤ C) (F : C ⥤ D) (H : D ⥤ E) [HasColimit K]
    [PreservesColimit K F] [PreservesColimit K (F ⋙ H)] : PreservesColimit (K ⋙ F) H :=
  preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves F (colimit.isColimit K))
    (isColimitOfPreserves (F ⋙ H) (colimit.isColimit K))

/-- **[Nee23, Theorem 6.10], coproduct clause, for the trivial square**: for `g : X ⟶ Z` proper
with `Z` Noetherian and `a : V ⟶ X` étale with `V` Noetherian and `g ∘ a` perfect, the functor
`La^*g^× : D_qc(Z) ⥤ D_qc(V)` respects coproducts.  By the induction principle of Stacks 08GP
(AxiomMath's `isIso_sigmaComparison_derivedPushforward_of_affine_quasicoherent`, for `x = 𝟙_Z`
and `G = La^*g^× ∘ DQ_Z`), from the affine étale step
(`preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc`). -/
@[paper Nee23 "6.10" "coproduct clause, for v = id and Noetherian spaces"]
theorem preservesCoproducts_upperTimes_comp_pullQc {X Z V : AlgebraicSpaces B S hS}
    (hZN : Space.IsNoetherian B S hS hZ Z.1) (g : X ⟶ Z) (a : V ⟶ X) (hg : IsQcqsHom hZ g)
    (hgp : Space.IsProper B S hS g.hom) (hXN : Space.IsNoetherian B S hS hZ X.1)
    (hVN : Space.IsNoetherian B S hS hZ V.1) (hét : IsEtale B S hS a.hom)
    (hperf : Space.IsPerfect B S hS (a ≫ g).hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc a) := by
  have : HasColimitsOfShape (Discrete J) (DerivedCategory (Space.Modules.{u, u} B S hS Z.1 Z.2)) :=
    hasCoproducts_derivedCategory_modules B S hS Z J
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS Z J
  have : HasColimitsOfShape (Discrete J)
      (Space.QuasicoherentDerivedCategory.{u, u} B S hS V.1 V.2) :=
    (hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1 V.2 :
      HasCoproducts.{u} _) J
  obtain ⟨DQ, adj, _, _⟩ := exists_isTriangulated_rightAdjoint_ι_qcohDerived hZ Z hZN.1 hZN.2.1
  have haqc : IsQuasiCompact B S hS a.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXN.2.1 hVN.1 a.hom
  have haqs : IsQuasiSeparated B S hS a.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ V.2 hVN.2.1 a.hom
  have : (quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction hZ g hg.srcQc hg.srcQs hg.tgtQs).isTriangulated_rightAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS a haqc haqs).isTriangulated_leftAdjoint
  have := (quasicoherentDualityAdjunction hZ g hg.srcQc hg.srcQs hg.tgtQs).right_adjoint_additive
  have := (quasicoherentDerivedModuleAdjunction B S hS a haqc haqs).left_adjoint_additive
  have := adj.right_adjoint_additive
  let F : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2 ⥤
      Space.QuasicoherentDerivedCategory.{u, u} B S hS V.1 V.2 :=
    quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs ⋙
      quasicoherentDerivedModulePullback a
  let G := DQ ⋙ F
  -- `ι ⋙ DQ ≅ 𝟭`, `ι` being fully faithful
  have : IsIso adj.unit := by
    have := (QcohDerived B S hS Z).full_ι
    have := (QcohDerived B S hS Z).faithful_ι
    infer_instance
  let eDQ : (QcohDerived B S hS Z).ι ⋙ DQ ≅ 𝟭 _ := (asIso adj.unit).symm
  -- the affine étale step, in the form required by the induction
  have haff : ∀ (Y : AlgebraicSpaces B S hS) (y : Y ⟶ Z), IsEtale B S hS y.hom →
      IsAffineSpace B S hS Y.1 → ∀ K : J → DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2),
      (∀ j, DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
        (K j)) →
      ∀ (R : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2) ⥤
          DerivedCategory (Space.Modules.{u, u} B S hS Z.1 Z.2))
        (α : (modulePushforward B S hS (y ≫ 𝟙 Z)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R),
        R.IsRightDerivedFunctor α
          (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ)) →
        IsIso (sigmaComparison (R ⋙ G) K) := by
    intro Y y hy hYa K hK R α hR
    have hYN : Space.IsNoetherian B S hS hZ Y.1 :=
      isNoetherian_of_isEtale_of_isAffineSpace B S hS hZ Y.2 Z.2 y.hom hy hYa hZN.2.2
    have hyqc : IsQuasiCompact B S hS y.hom :=
      isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Z.2 hZN.2.1 hYN.1 y.hom
    have hyqs : IsQuasiSeparated B S hS y.hom :=
      isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYN.2.1 y.hom
    have : HasColimitsOfShape (Discrete J)
        (DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2)) :=
      hasCoproducts_derivedCategory_modules B S hS Y J
    have := isClosedUnderColimitsOfShape_qcohDerived B S hS Y J
    -- `R ≅ R(y ≫ 𝟙)_*`
    have eR : R ≅ derivedModulePushforward B S hS (y ≫ 𝟙 Z) :=
      Functor.rightDerivedUnique R _ α (derivedModulePushforwardUnit B S hS (y ≫ 𝟙 Z))
        (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))
    let K' : J → Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 := fun j => ⟨K j, hK j⟩
    have h := preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc y hy hYa hZN g a hg hgp hXN
      hVN hét hperf hyqc hyqs J
    have e : (QcohDerived B S hS Y).ι ⋙ R ⋙ G ≅
        pushQc y hyqc hyqs ⋙ upperTimes g hg ⋙ pullQc a :=
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (eR ≪≫ eqToIso (by simp)) G) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (quasicoherentDerivedPushforwardCompιIso B S hS y hyqc hyqs).symm G ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight eDQ F ≪≫ Functor.leftUnitor F)
    have hK' : PreservesColimit (Discrete.functor K')
        (pushQc y hyqc hyqs ⋙ upperTimes g hg ⋙ pullQc a) := h.preservesColimit
    have : PreservesColimit (Discrete.functor K') ((QcohDerived B S hS Y).ι ⋙ R ⋙ G) :=
      @preservesColimit_of_natIso _ _ _ _ _ _ _ _ _ e.symm hK'
    have : PreservesColimit (Discrete.functor K' ⋙ (QcohDerived B S hS Y).ι) (R ⋙ G) :=
      preservesColimit_comp_of_preservesColimit _ _ _
    have : PreservesColimit (Discrete.functor K) (R ⋙ G) :=
      preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete K' (QcohDerived B S hS Y).ι :
        Discrete.functor K' ⋙ (QcohDerived B S hS Y).ι ≅ Discrete.functor K)
    exact isIso_sigmaComparison_of_preservesColimit _ K inferInstance
  -- conclusion on `D_qc(Z)`
  let R := derivedModulePushforward B S hS (𝟙 Z)
  have e : (QcohDerived B S hS Z).ι ⋙ R ⋙ G ≅ upperTimes g hg ⋙ pullQc a :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (derivedModulePushforwardIdIso B S hS Z) G ≪≫
      Functor.leftUnitor G) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eDQ F ≪≫ Functor.leftUnitor F
  refine ⟨fun {K} => ?_⟩
  suffices H : ∀ E : J → Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2,
      PreservesColimit (Discrete.functor E) (upperTimes g hg ⋙ pullQc a) by
    exact @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ _ Discrete.natIsoFunctor.symm
      (H (K.obj ∘ Discrete.mk))
  intro E
  have hσ := isIso_sigmaComparison_derivedPushforward_of_affine_quasicoherent B S hS J hZ hZN.1
    hZN.2.1 (𝟙 Z) G haff (fun j => (E j).obj) (fun j => (E j).property) R
    (derivedModulePushforwardUnit B S hS (𝟙 Z))
  have h₁ : PreservesColimit (Discrete.functor fun j => (E j).obj) (R ⋙ G) :=
    preservesColimit_discreteFunctor_of_isIso_sigmaComparison _ _ hσ
  have h₂ : PreservesColimit (Discrete.functor E ⋙ (QcohDerived B S hS Z).ι) (R ⋙ G) :=
    @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ _
      (Discrete.compNatIsoDiscrete E (QcohDerived B S hS Z).ι :
        Discrete.functor E ⋙ (QcohDerived B S hS Z).ι ≅
          Discrete.functor fun j => (E j).obj).symm h₁
  have h₃ : PreservesColimit (Discrete.functor E) (QcohDerived B S hS Z).ι := inferInstance
  have h₄ : PreservesColimit (Discrete.functor E) ((QcohDerived B S hS Z).ι ⋙ R ⋙ G) :=
    @comp_preservesColimit _ _ _ _ _ _ _ _ _ _ _ h₃ h₂
  exact @preservesColimit_of_natIso _ _ _ _ _ _ _ _ _ e h₄

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.pushQcPullQcIso
#print axioms RelativeFM.SpacesVerified.Duality.pushQcUpperTimesIso
#print axioms
  RelativeFM.SpacesVerified.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isAffineSpace
#print axioms
  RelativeFM.SpacesVerified.Duality.preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc
#print axioms RelativeFM.SpacesVerified.Duality.preservesColimit_comp_of_preservesColimit
#print axioms RelativeFM.SpacesVerified.Duality.preservesCoproducts_upperTimes_comp_pullQc
