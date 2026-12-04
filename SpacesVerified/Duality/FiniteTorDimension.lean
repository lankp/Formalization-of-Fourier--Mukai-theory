/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.AffineLocal
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentMorphism.Noetherian
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteType
import StacksFrontier.AlgebraicGeometry.Spaces.HasFiniteTorDimension
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.Perfect
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.SchemeTheoreticImageSiteOpen
import StacksFrontier.AlgebraicGeometry.Spaces.NoetherianSpaces
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.EtaleLocalProperty

/-!
# Morphisms of finite Tor dimension between Noetherian algebraic spaces are perfect

Stacks 068B and 069C for algebraic spaces, in the form GL26 needs: a morphism `f : X ⟶ Y` of
algebraic spaces, locally of finite type, with `Y` Noetherian, is perfect (`Space.IsPerfect`,
Stacks 06BZ) if and only if it has finite Tor dimension (`Space.HasFiniteTorDimension`, the
étale-local form of AxiomMath).

## Main results

* `isPerfect_of_hasFiniteTorDimension`: finite Tor dimension implies perfect.
* `hasFiniteTorDimension_of_isPerfect`: perfect implies finite Tor dimension.
* `isPerfect_iff_hasFiniteTorDimension`: the equivalence.

## Proof

Perfectness of a scheme morphism is the affine-local property attached to perfectness of ring
maps, which is pseudo-coherence together with finite Tor dimension (Stacks 0686, 0687;
AxiomMath's `perfect_eq_affineLocally`).  Let `φ : U ⟶ V` be the scheme morphism of a commuting
square of étale charts of `f`.  The chart `V` is locally Noetherian (Stacks 03E8,
`exists_atlas_iff_forall_etale`) and `φ` is locally of finite type, so `φ` is pseudo-coherent
(Stacks 0684).  For affine opens `W ⊆ V` and `W' ⊆ φ⁻¹W`, the open subschemes are objects of the
site (`siteOpenObject`), étale over `X` and `Y`, and the restriction `φ.resLE W W'` is a morphism
of the site between them; so the hypothesis gives that its ring map on global sections has finite
Tor dimension, and that ring map is the ring map `φ.appLE W W'` up to the isomorphisms
`Γ(W, ⊤) ≅ Γ(V, W)`.  The converse reads the same ring maps off the chart squares of affine
schemes, where perfectness is perfectness of the ring map on global sections.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The inclusion of the open subscheme `W` of a site object `V`, as a morphism of the site. -/
abbrev siteOpenι (V : BigFppfOver B S hS) (W : ((BigFppfOver.toScheme B S hS).obj V).Opens) :
    siteOpenObject B S hS V W ⟶ V :=
  Over.homMk (B.inclusion.preimage W.ι)

/-- The underlying scheme morphism of `siteOpenι V W` is the open immersion `W.ι`. -/
theorem toScheme_map_siteOpenι (V : BigFppfOver B S hS)
    (W : ((BigFppfOver.toScheme B S hS).obj V).Opens) :
    (BigFppfOver.toScheme B S hS).map (siteOpenι V W) = W.ι :=
  B.inclusion.map_preimage (X := B.obj ((Scheme.size_coe_opens_le _ W).trans_lt V.left.property))
    (Y := V.left) W.ι

/-- The inclusion of an open subscheme of a site object is étale, as a morphism of presheaves. -/
theorem presheafEtale_yoneda_map_siteOpenι (V : BigFppfOver B S hS)
    (W : ((BigFppfOver.toScheme B S hS).obj V).Opens) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (siteOpenι V W)) :=
  (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2 (by
    rw [toScheme_map_siteOpenι]
    infer_instance)

/-- **Stacks 068B / 069C for algebraic spaces**, one direction: a morphism `f : X ⟶ Y` of
algebraic spaces, locally of finite type, with `Y` Noetherian and of finite Tor dimension, is
perfect.  Proof: module docstring. -/
theorem isPerfect_of_hasFiniteTorDimension (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hY : IsNoetherian B S hS hZ Y.1)
    (hft : IsLocallyOfFiniteType B S hS f.hom) (h : HasFiniteTorDimension f) :
    Space.IsPerfect B S hS f.hom := by
  intro U V a b g ha hb hsq
  set φ := (BigFppfOver.toScheme B S hS).map g with hφ
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj V) :=
    (exists_atlas_iff_forall_etale B S hS Y.1 (fun T : Scheme.{u} => IsLocallyNoetherian T)
      Y.2).1 hY.2.2 V b hb
  have : LocallyOfFiniteType φ := hft U V a b g ha hb hsq
  have : PseudoCoherent φ := (pseudoCoherent_iff_locallyOfFiniteType φ).2 inferInstance
  rw [HasRingHomProperty.iff_appLE (P := @Perfect)]
  intro W W' e
  have hpc : (φ.appLE W W' e).hom.PseudoCoherent :=
    HasRingHomProperty.appLE (P := @PseudoCoherent) φ inferInstance W W' e
  -- the restriction `φ.resLE W W'` as a morphism of the site
  have hcomp : φ.resLE W W' e ≫ B.inclusion.map (siteOpenObject B S hS V W).hom =
      B.inclusion.map (siteOpenObject B S hS U W').hom := by
    change φ.resLE W W' e ≫ B.inclusion.map
        (B.inclusion.preimage (X := B.obj ((Scheme.size_coe_opens_le _ W.1).trans_lt
          V.left.property)) (Y := V.left) W.1.ι ≫ V.hom) =
      B.inclusion.map (B.inclusion.preimage (X := B.obj ((Scheme.size_coe_opens_le _ W'.1).trans_lt
          U.left.property)) (Y := U.left) W'.1.ι ≫ U.hom)
    simp only [Functor.map_comp, Functor.map_preimage, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι]
    exact congrArg (W'.1.ι ≫ ·)
      ((B.inclusion.map_comp g.left V.hom).symm.trans (congrArg B.inclusion.map (Over.w g)))
  obtain ⟨g₀, hg₀⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS
    (X := siteOpenObject B S hS U W') (Y := siteOpenObject B S hS V W) (φ.resLE W W' e) hcomp
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (siteOpenObject B S hS V W)) := W.2
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (siteOpenObject B S hS U W')) := W'.2
  have hsq₀ : g₀ ≫ siteOpenι V W = siteOpenι U W' ≫ g :=
    (BigFppfOver.toScheme B S hS).map_injective (by
      rw [Functor.map_comp, Functor.map_comp, hg₀, toScheme_map_siteOpenι,
        toScheme_map_siteOpenι]
      exact Scheme.Hom.resLE_comp_ι φ e)
  have hftd := h.hasFiniteTorDimensionRingHom (siteOpenObject B S hS V W)
    (siteOpenObject B S hS U W') (ObjectProperty.homMk (yoneda.map (siteOpenι V W) ≫ b))
    (ObjectProperty.homMk (yoneda.map (siteOpenι U W') ≫ a)) g₀
    (isEtale_of_presheafEtale B S hS _ (presheafEtale_comp B S hS
      (presheafEtale_yoneda_map_siteOpenι V W) hb))
    (isEtale_of_presheafEtale B S hS _ (presheafEtale_comp B S hS
      (presheafEtale_yoneda_map_siteOpenι U W') ha))
    (by
      ext1
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
      change yoneda.map g₀ ≫ yoneda.map (siteOpenι V W) ≫ b = _
      rw [← Category.assoc, ← yoneda.map_comp, hsq₀, yoneda.map_comp, Category.assoc, hsq,
        Category.assoc])
  have hring : (representedAffineRingCatHom B S hS g₀) =
      W.1.topIso.hom ≫ φ.appLE W W' e ≫ W'.1.topIso.inv := by
    simp only [representedAffineRingCatHom, Scheme.Hom.appTop]
    rw [hg₀, Scheme.Hom.resLE_app_top]
  rw [hring, CommRingCat.hom_comp,
    finiteTorDimensionRingHom_propertyIsLocal.respectsIso.cancel_left_isIso, CommRingCat.hom_comp,
    finiteTorDimensionRingHom_propertyIsLocal.respectsIso.cancel_right_isIso] at hftd
  let _ := (φ.appLE W W' e).hom.toAlgebra
  let D := StacksDraft.TorAmplitude.canonicalCertifiedDerivedTensoring
    Γ((BigFppfOver.toScheme B S hS).obj V, W)
  exact (Algebra.perfect_iff_pseudoCoherent_and_moduleHasFiniteTorDimension D.comparison
    D.isLeftDerived).mpr ⟨hpc, (hasFiniteTorDimensionRingHom_iff_forall _).mp hftd D⟩

/-- **Stacks 068B / 069C for algebraic spaces**, the other direction: a perfect morphism of
algebraic spaces has finite Tor dimension.  On a commuting square of affine étale charts the
scheme morphism is perfect, so its ring map on global sections is perfect (Stacks 0686), hence of
finite Tor dimension. -/
theorem hasFiniteTorDimension_of_isPerfect {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (h : Space.IsPerfect B S hS f.hom) : HasFiniteTorDimension f where
  hasFiniteTorDimensionRingHom V V' _ _ b c g₀ hb hc hsq := by
    have hP : Perfect ((BigFppfOver.toScheme B S hS).map g₀) :=
      h V' V c.hom b.hom g₀ ((isEtale_iff_presheaf_of_yoneda B S hS c.hom).1 hc)
        ((isEtale_iff_presheaf_of_yoneda B S hS b.hom).1 hb) (congrArg (fun k => k.hom) hsq)
    rw [HasRingHomProperty.iff_of_isAffine (P := @Perfect)] at hP
    let _ := (representedAffineRingCatHom B S hS g₀).hom.toAlgebra
    exact (hasFiniteTorDimensionRingHom_iff_forall _).mpr fun D =>
      Algebra.Perfect.moduleHasFiniteTorDimension (h := hP) D.comparison D.isLeftDerived

/-- **Stacks 068B / 069C for algebraic spaces**: a morphism `f : X ⟶ Y` of algebraic spaces,
locally of finite type, with `Y` Noetherian, is perfect if and only if it has finite Tor
dimension. -/
theorem isPerfect_iff_hasFiniteTorDimension (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hY : IsNoetherian B S hS hZ Y.1)
    (hft : IsLocallyOfFiniteType B S hS f.hom) :
    Space.IsPerfect B S hS f.hom ↔ HasFiniteTorDimension f :=
  ⟨hasFiniteTorDimension_of_isPerfect f, isPerfect_of_hasFiniteTorDimension hZ f hY hft⟩

end RelativeFM.SpacesVerified
