/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.RepresentedCoherent
import StacksFrontier.AlgebraicGeometry.SectionRatioNoAmple.Pullback
import StacksFrontier.AlgebraicGeometry.ImmersionTwistGapUniform
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.RelativeLocalCriteria
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModulePullback
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.EtaleLocalProperty
import SpacesVerified.Coherence
import SpacesVerified.Conservative
import Spaces.Coherence.EtaleLocal

/-!
# Projective compactification of a morphism between affine schemes

A step of GL26 **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`): a morphism of finite
type between affine schemes factors as an open immersion followed by a proper (indeed projective) morphism
(`exists_isOpenImmersion_isProper_of_isAffine`): it is quasi-affine, the structure sheaf of the
affine target is ample (Stacks 01QE), so it is H-quasi-projective (AxiomMath's
`isHQuasiProjective_of_isAmple_base_of_isQuasiAffineHom`, with `immersionTwistGapUniform`), and an
H-quasi-projective morphism is an open immersion into a projective one (the closure in `ℙⁿ`).

Nothing is assumed: every input is an AxiomMath theorem.

## Main results

* `exists_isOpenImmersion_isProper_of_isAffine`: A morphism of finite type between affine schemes
  has a compactification by a projective morphism.
* `coherentPullback`: `CoherentPullbackInput`, discharged (Stacks 07UB (1) ⇔ (2)).
* `exists_siteCompactification_of_isAffine`: A compactification of `h_g` through a projective
  scheme.
* `exists_compactification_dplusCoh_upperShriek`: `h^!` preserves `D^+_coh` for a morphism of finite
  type between affine Noetherian schemes of the site, for …
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace RelativeFM.SpacesVerified.Duality

universe u

/-- **A morphism of finite type between affine schemes has a compactification by a projective
morphism**: `h = p ∘ j` with `j` an open immersion and `p` proper. -/
theorem exists_isOpenImmersion_isProper_of_isAffine {V U : Scheme.{u}} (h : V ⟶ U) [IsAffine V]
    [IsAffine U] [LocallyOfFiniteType h] :
    ∃ (V' : Scheme.{u}) (j : V ⟶ V') (p : V' ⟶ U), IsOpenImmersion j ∧ IsProper p ∧ j ≫ p = h := by
  have hamp : Stacks.Ample.IsAmple U (Stacks.Ample.unitModule U) :=
    (Stacks.RelativeAmple.isQuasiAffine_iff_isAmple_of_iso_unitModule U _ (Iso.refl _)).1
      inferInstance
  have hq := Stacks.SectionRatioNoAmple.isHQuasiProjective_of_isAmple_base_of_isQuasiAffineHom
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform h _ hamp
  obtain ⟨V', j, p, hj, hp, hfac⟩ :=
    exists_isOpenImmersion_isProjectiveMorphism_of_isHQuasiProjective hq
  exact ⟨V', j, p, hj, isProper_of_isProjectiveMorphism p hp, hfac⟩

section Site

open AlgebraicGeometry.Space RelativeFM.Spaces RelativeFM.Spaces.Duality

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **`CoherentPullbackInput`, discharged** (Stacks 07UB (1) ⇔ (2)): AxiomMath's
`isCoherent_modulePullback_of_hasEtaleLocalProperty`, verbatim. -/
theorem coherentPullback : Spaces.Coherence.CoherentPullbackInput B S hS :=
  fun f hLN G hG => isCoherent_modulePullback_of_hasEtaleLocalProperty B S hS f hLN G hG

/-- **A compactification of `h_g` through a projective scheme**: for `g : T_V ⟶ T_U` of the big
fppf site whose underlying morphism `g₀` is of finite type between affine schemes, there are an
object `T̄` and morphisms `g_j : T_V ⟶ T̄`, `g_p : T̄ ⟶ T_U` with `g_j ≫ g_p = g`, `g_j₀` an open
immersion and `g_p₀` proper (`exists_isOpenImmersion_isProper_of_isAffine`; `T̄₀` lies in the site
because it is of finite type over `T_U₀`, Stacks 04T7). -/
theorem exists_siteCompactification_of_isAffine {TV TU : BigFppfOver B S hS} (g : TV ⟶ TU)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TV)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TU)]
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g)] :
    ∃ (T : BigFppfOver B S hS) (gj : TV ⟶ T) (gp : T ⟶ TU),
      AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map gj) ∧
        AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map gp) ∧ gj ≫ gp = g := by
  obtain ⟨V', j, p, hj, hp, hfac⟩ :=
    exists_isOpenImmersion_isProper_of_isAffine ((BigFppfOver.toScheme B S hS).map g)
  have := hp
  have : CompactSpace V' := QuasiCompact.compactSpace_of_compactSpace p
  have hV' : B.Contains V' :=
    (Scheme.size_le_of_locallyOfFiniteType p).trans_lt TU.left.property
  let T := siteObject B S hS hV' (p ≫ TU.hom.hom)
  let gp : T ⟶ TU := Over.homMk (ObjectProperty.homMk p) rfl
  let gj : TV ⟶ T := Over.homMk (ObjectProperty.homMk j) (by
    refine ObjectProperty.hom_ext _ ?_
    change j ≫ p ≫ TU.hom.hom = TV.hom.hom
    rw [← Category.assoc, hfac]
    exact congrArg (fun φ => φ.hom) (Over.w g))
  refine ⟨T, gj, gp, hj, hp, ?_⟩
  ext
  exact hfac

/-- **`h^!` preserves `D^+_coh` for a morphism of finite type between affine Noetherian schemes of
the site, for some compactification** (a step of GL26 `lem:upper_shriek_coherent_cohomology`): for
`g : T_V ⟶ T_U` with `g₀` of finite type, `T_V₀`, `T_U₀` affine and `T_U₀` Noetherian, the
compactification `h_g = h_{g_p} ∘ h_{g_j}` of `exists_siteCompactification_of_isAffine` has
`h_g^!E = Lh_{g_j}^*h_{g_p}^×E ∈ D^+_coh` for `E ∈ D^+_coh(h_{T_U})`: `h_{g_p}^×` preserves
`D^+_coh` (`dplusCoh_representedRightAdjoint`) and so does `Lh_{g_j}^*` (Stacks 07UB,
`Spaces.Coherence.dplusCoh_pull_of_isFlat`). -/
theorem exists_compactification_dplusCoh_upperShriek (hZ : B.Contains (⊤_ Scheme.{u}))
    {TV TU : BigFppfOver B S hS} (g : TV ⟶ TU)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TV)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TU)]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj TU)]
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g)]
    (hUqc : IsQuasiCompactSpace B S hS (representedSpace TU).1)
    (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ (representedSpace TU).1)
    (E : (Spaces.Dqc (representedSpace TU)).FullSubcategory)
    (hE : Spaces.Coherence.DplusCoh (representedSpace TU) E.obj) :
    ∃ c : Compactification (representedSpaceMap B S hS g),
      Spaces.Coherence.DplusCoh (representedSpace TV) ((upperShriek c hUqc hUqs).obj E).obj := by
  obtain ⟨T, gj, gp, hj, hp, hfac⟩ := exists_siteCompactification_of_isAffine g
  have := hp
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T) :=
    LocallyOfFiniteType.isLocallyNoetherian ((BigFppfOver.toScheme B S hS).map gp)
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj T) :=
    QuasiCompact.compactSpace_of_compactSpace ((BigFppfOver.toScheme B S hS).map gp)
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) := {}
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj TV) :=
    LocallyOfFiniteType.isLocallyNoetherian ((BigFppfOver.toScheme B S hS).map g)
  have hTqc : IsQuasiCompactSpace B S hS (yoneda.obj T) :=
    isQuasiCompactSpace_yoneda_obj B S hS inferInstance
  have hTqs : IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj T) :=
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS hZ T).2 inferInstance
  let c : Compactification (representedSpaceMap B S hS g) :=
    { space := representedSpace T
      j := representedSpaceMap B S hS gj
      p := representedSpaceMap B S hS gp
      isOpenImmersion_j := isOpenImmersion_yoneda_map B S hS gj hj
      isProper_p := isProper_yoneda_map B S hS gp hp
      fac := ObjectProperty.hom_ext _
        ((yoneda.map_comp gj gp).symm.trans (congrArg yoneda.map hfac)) }
  have h1 := dplusCoh_representedRightAdjoint hZ gp hTqc hTqs hUqc hUqs E hE
  have hVLN : HasEtaleLocalProperty B S hS (representedSpace TV).1
      (fun W : Scheme.{u} => IsLocallyNoetherian W) :=
    hasEtaleLocalProperty_of_representable B S hS _ _ TV (Iso.refl _) inferInstance
  exact ⟨c, Spaces.Coherence.dplusCoh_pull_of_isFlat (flatPullbackExact B S hS)
    (coherentOfIso B S hS) (coherentPullback B S hS) c.j
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS c.isOpenImmersion_j)) hVLN h1⟩

end Site

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.exists_isOpenImmersion_isProper_of_isAffine
#print axioms RelativeFM.SpacesVerified.Duality.coherentPullback
#print axioms RelativeFM.SpacesVerified.Duality.exists_siteCompactification_of_isAffine
#print axioms RelativeFM.SpacesVerified.Duality.exists_compactification_dplusCoh_upperShriek
