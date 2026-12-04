/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.LocallyClosedEmbedding
import SpacesVerified.Duality.Projective
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension

/-!
# A morphism of finite type between affine schemes embeds into projective space

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), **Lemma 6.9**, in its special case over an affine base with free modules: a morphism
`h : V ⟶ Z` of finite type between affine schemes factors as a closed immersion `e : V ⟶ V₀`
into an open subscheme `V₀` of `ℙⁿ_Z`, followed by the smooth proper projection
(`exists_locallyClosed_projectiveSpace`): `h` is quasi-affine and the structure sheaf of the affine
`Z` is ample (Stacks 01QE), so `h` is H-quasi-projective (AxiomMath's
`isHQuasiProjective_of_isAmple_base_of_isQuasiAffineHom`), and an immersion is a closed immersion
into an open subscheme (Mathlib's `Scheme.Hom.liftCoborder`).

With it, [Nee23, Theorem 6.10] for the trivial square over an affine base follows
(`preservesCoproducts_upperTimes_comp_pullQc_of_isAffine`): for `g : X ⟶ Z` proper with `Z`
affine Noetherian and `a : V ⟶ X` étale from an affine `V` with `g ∘ a` perfect,
`La^*g^×` respects coproducts.  Nothing is assumed.

## Main results

* `exists_locallyClosed_projectiveSpace`: A morphism of finite type between affine schemes is a
  closed immersion into an open subscheme of `ℙⁿ` …
* `isNoetherian_yoneda_of_isNoetherian`: A Noetherian object of the site is a Noetherian algebraic
  space.
* `preservesCoproducts_upperTimes_comp_pullQc_of_isAffine`: [Nee23, Theorem 6.10] for the trivial
  square over an affine base.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **A morphism of finite type between affine schemes is a closed immersion into an open
subscheme of `ℙⁿ` followed by the projection** ([Nee23], Lemma 6.9, over an affine base with free
modules). -/
@[paper Nee23 "6.9" "over an affine base, with free modules"]
theorem exists_locallyClosed_projectiveSpace {V Z : Scheme.{u}} (h : V ⟶ Z) [IsAffine V]
    [IsAffine Z] [LocallyOfFiniteType h] :
    ∃ (n : ℕ) (U : (projectiveSpaceOver n Z).Opens) (e : V ⟶ U),
      IsClosedImmersion e ∧ e ≫ U.ι ≫ (projectiveSpaceOver n Z ↘ Z) = h := by
  have hamp : Stacks.Ample.IsAmple Z (Stacks.Ample.unitModule Z) :=
    (Stacks.RelativeAmple.isQuasiAffine_iff_isAmple_of_iso_unitModule Z _ (Iso.refl _)).1
      inferInstance
  obtain ⟨n, i, hi, -, hfac⟩ :=
    Stacks.SectionRatioNoAmple.isHQuasiProjective_of_isAmple_base_of_isQuasiAffineHom
      Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform h _ hamp
  have := hi
  exact ⟨n, i.coborderRange, i.liftCoborder, inferInstance, by
    rw [← Category.assoc, Scheme.Hom.liftCoborder_ι, hfac]⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- A Noetherian object of the site is a Noetherian algebraic space. -/
theorem isNoetherian_yoneda_of_isNoetherian (T : BigFppfOver B S hS)
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)] :
    Space.IsNoetherian B S hS hZ (yoneda.obj T) :=
  ⟨isQuasiCompactSpace_yoneda_obj B S hS inferInstance,
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS hZ T).2 inferInstance,
    hasEtaleLocalProperty_of_representable B S hS _ _ T (Iso.refl _) inferInstance⟩

/-- **[Nee23, Theorem 6.10] for the trivial square over an affine base**: for `g : X ⟶ Z` proper
with `Z` affine Noetherian and `a : V ⟶ X` étale from an affine `V` with `g ∘ a` perfect, the
functor `La^*g^× : D_qc(Z) ⥤ D_qc(V)` respects coproducts. -/
theorem preservesCoproducts_upperTimes_comp_pullQc_of_isAffine {TZ TV : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TZ)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TV)]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj TZ)] {X : AlgebraicSpaces B S hS}
    (g : X ⟶ representedSpace TZ) (a : representedSpace TV ⟶ X) (hg : IsQcqsHom hZ g)
    (hgp : Space.IsProper B S hS g.hom) (hXN : Space.IsNoetherian B S hS hZ X.1)
    (hét : IsEtale B S hS a.hom) (hperf : Space.IsPerfect B S hS (a ≫ g).hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc a) := by
  let T := BigFppfOver.toScheme B S hS
  -- `g ∘ a` is represented by a morphism of finite type of affine schemes
  let gv : TV ⟶ TZ := yoneda.preimage (a ≫ g).hom
  have hgv : yoneda.map gv = (a ≫ g).hom := yoneda.map_preimage _
  have hP : IsEtaleLocalOnSourceAndTarget (@AlgebraicGeometry.Perfect.{u}) :=
    perfect_isEtaleLocalOnSourceAndTarget inferInstance
  have : Perfect (T.map gv) :=
    (holdsOnEveryEtaleChart_yoneda_map_iff B S hS hP gv).1 (hgv ▸ hperf)
  have := locallyOfFinitePresentation_of_perfect (T.map gv)
  obtain ⟨n, U, e, he, hfac⟩ := exists_locallyClosed_projectiveSpace (T.map gv)
  -- the objects `ℙⁿ_Z` and `U` of the site
  let π := projectiveSpaceOver n (T.obj TZ) ↘ T.obj TZ
  have hπprop := isProper_projectiveSpaceOver n (T.obj TZ)
  have : IsLocallyNoetherian (projectiveSpaceOver n (T.obj TZ)) :=
    LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace (projectiveSpaceOver n (T.obj TZ)) :=
    QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian (projectiveSpaceOver n (T.obj TZ)) := {}
  have : CompactSpace U.toScheme :=
    isCompact_iff_compactSpace.mp
      (TopologicalSpace.NoetherianSpace.isCompact (α := projectiveSpaceOver n (T.obj TZ)) U)
  have hPc : B.Contains (projectiveSpaceOver n (T.obj TZ)) :=
    (Scheme.size_le_of_locallyOfFiniteType π).trans_lt TZ.left.property
  have hUc : B.Contains U.toScheme :=
    (Scheme.size_le_of_locallyOfFiniteType (U.ι ≫ π)).trans_lt TZ.left.property
  let TP := siteObject B S hS hPc (π ≫ TZ.hom.hom)
  let TU := siteObject B S hS hUc (U.ι ≫ π ≫ TZ.hom.hom)
  let πs : TP ⟶ TZ := Over.homMk (ObjectProperty.homMk π) rfl
  let s₀s : TU ⟶ TP := Over.homMk (ObjectProperty.homMk U.ι) rfl
  let es : TV ⟶ TU := Over.homMk (ObjectProperty.homMk e) (by
    refine ObjectProperty.hom_ext _ ?_
    change ((e ≫ U.ι) ≫ π) ≫ TZ.hom.hom = TV.hom.hom
    rw [Category.assoc e, hfac]
    exact congrArg (fun φ => φ.hom) (Over.w gv))
  have hw' : es ≫ s₀s ≫ πs = gv := by
    ext
    exact hfac
  have hw : representedSpaceMap B S hS es ≫ representedSpaceMap B S hS s₀s ≫
      representedSpaceMap B S hS πs = a ≫ g := by
    refine ObjectProperty.hom_ext _ ?_
    change yoneda.map es ≫ yoneda.map s₀s ≫ yoneda.map πs = (a ≫ g).hom
    rw [← yoneda.map_comp, ← yoneda.map_comp, hw', hgv]
  -- properties of the three morphisms
  have hπp : Space.IsProper B S hS (yoneda.map πs) := isProper_yoneda_map B S hS πs hπprop
  have hπs : IsSmooth B S hS (yoneda.map πs) :=
    (holdsOnEveryEtaleChart_yoneda_map_iff B S hS Smooth.isEtaleLocalOnSourceAndTarget πs).2
      (inferInstanceAs (Smooth π))
  have hs₀ : IsOpenImmersion B S hS (yoneda.map s₀s) :=
    isOpenImmersion_yoneda_map B S hS s₀s (inferInstanceAs (AlgebraicGeometry.IsOpenImmersion U.ι))
  have hes : IsClosedImmersion B S hS (yoneda.map es) := by
    have := isClosedImmersion_isStableUnderBaseChange B S hS
    exact (presheaf_yoneda_map_iff B S hS inferInstance es).2 he
  -- Noetherian spaces
  have : IsLocallyNoetherian (T.obj TV) := LocallyOfFiniteType.isLocallyNoetherian (T.map gv)
  have : IsNoetherian (T.obj TV) := {}
  have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ π)
  have : IsNoetherian (T.obj TU) := (inferInstance : IsNoetherian U.toScheme)
  exact preservesCoproducts_upperTimes_comp_pullQc_of_locallyClosedEmbedding hw hg hgp hXN
    (isNoetherian_yoneda_of_isNoetherian TZ) (isNoetherian_yoneda_of_isNoetherian TV)
    (isNoetherian_yoneda_of_isNoetherian TU) hπp hπs hs₀ hes hét hperf J

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.exists_locallyClosed_projectiveSpace
#print axioms RelativeFM.SpacesVerified.Duality.isNoetherian_yoneda_of_isNoetherian
#print axioms
  RelativeFM.SpacesVerified.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isAffine
