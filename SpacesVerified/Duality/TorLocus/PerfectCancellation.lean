/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.PerfectBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.ChartCovers
import StacksFrontier.AlgebraicGeometry.Spaces.Smooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.SmoothTarget

/-!
# Cancelling a smooth morphism from a perfect composite, for algebraic spaces

If `f : X ⟶ Y` and `g : Y ⟶ Z` are morphisms of algebraic spaces with `g` smooth and `g ∘ f`
perfect, then `f` is perfect (`isPerfect_of_comp_of_isSmooth`).  This is AxiomMath's scheme
statement `AlgebraicGeometry.perfect_of_comp_of_smooth` (Stacks 068D) transported to algebraic
spaces along étale charts, exactly as AxiomMath does for local complete intersection morphisms
(`isLocalCompleteIntersection_of_comp_of_isSmooth`, whose chart argument is repeated here because
AxiomMath keeps it private).

In Neeman, arXiv:1406.7599, proof of Lemma 6.5, this is the step "since `p` is smooth, the open
subset on which `f = p ∘ i` is of finite Tor-dimension is the one on which `i` is" ([19, p. 246,
3.6] there).  Nothing is assumed.

## Main results

* `isPerfect_of_comp_of_isSmooth`: Stacks 068D for algebraic spaces.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Stacks 068D for algebraic spaces**: if `g` is smooth and `g ∘ f` is
perfect, then `f` is perfect (for algebraic spaces; the scheme case is AxiomMath's
`perfect_of_comp_of_smooth`). -/
theorem isPerfect_of_comp_of_isSmooth {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z) (hg : IsSmooth B S hS g)
    (hfg : Space.IsPerfect B S hS (f ≫ g)) : Space.IsPerfect B S hS f := by
  have hP : IsEtaleLocalOnSourceAndTarget (@AlgebraicGeometry.Perfect.{u}) :=
    perfect_isEtaleLocalOnSourceAndTarget inferInstance
  let T := BigFppfOver.toScheme B S hS
  let QSurjective : MorphismProperty (BigFppfOver B S hS) :=
    MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u}) T
  let R := QSurjective.presheaf
  have : QSurjective.IsStableUnderComposition :=
    inverseImage_isStableUnderComposition B S hS surjective_isStableUnderComposition.{u}
  have : R.IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition QSurjective
  obtain ⟨V, b, hbSurj, hbEtale⟩ := hY.exists_atlas
  obtain ⟨W, c, hcSurj, hcEtale⟩ := hZ.exists_atlas
  obtain ⟨U, a, α, hα, haSurj, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V b hbSurj hbEtale
  obtain ⟨V', d, β, hβ, hdSurj, hdEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hY hZ g W c hcSurj hcEtale
  let aY : yoneda.obj U ⟶ Y := yoneda.map α ≫ b
  let Zp := hdEtale.rep.pullback aY
  let p : Zp ⟶ V' := hdEtale.rep.fst' aY
  let q : Zp ⟶ U := hdEtale.rep.snd aY
  let A : yoneda.obj Zp ⟶ X := yoneda.map q ≫ a
  have hsq := hdEtale.rep.isPullback' aY
  have hpb : yoneda.map p ≫ d = yoneda.map q ≫ aY := hsq.w
  have hqEtale : AlgebraicGeometry.Etale (T.map q) := hdEtale.property aY (yoneda.map p) q hsq
  have hqSurj : AlgebraicGeometry.Surjective (T.map q) := hdSurj.property aY (yoneda.map p) q hsq
  have hAEtale := etale_comp_of_scheme B S hS q a hqEtale haEtale
  have hASurj : R A :=
    MorphismProperty.comp_mem R _ _
      ((presheaf_yoneda_map_iff B S hS inferInstance q).2 hqSurj) haSurj
  have hAf : yoneda.map p ≫ d = A ≫ f := by
    rw [hpb]
    simp only [A, aY, ← hα, Category.assoc]
  have hQβ : Smooth (T.map β) := hg V' W d c β hdEtale hcEtale hβ.symm
  have hPcomp : Perfect (T.map (p ≫ β)) := by
    refine hfg Zp W A c (p ≫ β) hAEtale hcEtale ?_
    rw [Functor.map_comp, Category.assoc, ← hβ, ← Category.assoc, hAf, Category.assoc]
  have hPp : Perfect (T.map p) := by
    rw [Functor.map_comp] at hPcomp
    have := hQβ
    have := hPcomp
    exact perfect_of_comp_of_smooth (T.map p) (T.map β)
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS _ hP hX hY f).mpr
    ⟨Zp, V', A, d, p, hAEtale, hdEtale, hASurj, hAf, hPp⟩

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isPerfect_of_comp_of_isSmooth
