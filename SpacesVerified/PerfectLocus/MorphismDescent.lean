/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.PerfectCancellation
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.FppfDescent
import StacksFrontier.AlgebraicGeometry.Spaces.FlatOpenOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.PointsPullback
import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceImage

/-!
# Perfectness descends to the open image of a flat morphism of finite presentation

Let `u : X' ⟶ X` be a flat morphism of algebraic spaces, locally of finite presentation, and
`g : X ⟶ Z` a morphism with `g ∘ u` perfect.  The image of `|X'| → |X|` is open (Stacks 042S),
so it is the set of points of an open subspace `X₀ ⊆ X`, and `g` restricted to `X₀` is perfect
(`isPerfect_openSubspaceOfPoints_ι_comp`).

## Main results

* `isPerfect_openSubspaceOfPoints_ι_comp`: for `u` flat and locally of finite presentation and
  `g ∘ u` perfect, `g` is perfect on the open subspace `X₀ ⊆ X` whose points are the image of `u`.
* `perfect_of_comp_of_surjective_of_flat`: Stacks 069D for one member: for `g : X' ⟶ X`
  surjective, flat and locally of finite presentation, a morphism of schemes `f : X ⟶ Y` with
  `g ≫ f` perfect is perfect.

## Implementation notes

Perfectness of morphisms of schemes is local on the source for the fppf topology (Stacks 069D,
AxiomMath's `Perfect.isLocalAtSource_fppfPrecoverage`), and the statement for algebraic spaces
follows along étale charts.

This is the descent used for GL26 Lemma 2.23 (`lem:neeman188`), first part, case (1): in a
cartesian square of `(Sp/S)_{Noeth,sep,fp}` with `v` flat, `u` is flat and locally of finite
presentation, `g ∘ u = v ∘ f` is perfect as soon as `f` is, and `u` factors through the open
subspace of `X` on which `g` is perfect (Neeman, arXiv:1406.7599, uses the open set `U` of
Theorem 6.10 in the same way).  Nothing is assumed.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Lemma 2.23 (`lem:neeman188`).
* A. Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599,
  Theorem 6.10.
* Stacks Project, Tags 042S, 069D.

## Tags

perfect morphism, flat, finite presentation, fppf local, open image, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.PerfectLocus

universe u

attribute [local instance] pointTopology

/-- **Stacks 069D, one member**: for `g : X' ⟶ X` surjective, flat and locally of finite
presentation, a morphism of schemes `f : X ⟶ Y` with `g ≫ f` perfect is perfect (AxiomMath's
`Perfect.isLocalAtSource_fppfPrecoverage`). -/
theorem perfect_of_comp_of_surjective_of_flat {X' X Y : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y)
    [Surjective g] [Flat g] [LocallyOfFinitePresentation g] (h : Perfect (g ≫ f)) :
    Perfect f :=
  MorphismProperty.IsLocalAtSource.of_forall_comp (P := @Perfect.{u})
    g.singleton_mem_fppfPrecoverage (by rintro _ _ ⟨⟩; exact h)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The image of a flat morphism of finite presentation is an open subspace on which a perfect
composite is perfect**: for `u : X' ⟶ X` flat and locally of finite presentation and
`g : X ⟶ Z` with `g ∘ u` perfect, `g` is perfect on the open subspace `X₀ ⊆ X` whose points are
the image of `u` (Stacks 042S and 069D). -/
theorem isPerfect_openSubspaceOfPoints_ι_comp {X' X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hZ : IsAlgebraicSpace B S hS Z) (u : X' ⟶ X) (g : X ⟶ Z) (hflat : IsFlat B S hS u)
    (hlfp : IsLocallyOfFinitePresentation B S hS u) (hperf : Space.IsPerfect B S hS (u ≫ g)) :
    Space.IsPerfect B S hS
      ((openSubspaceOfPoints B S hS X (Set.range (pointsMap B S hS X' u))).ι ≫ g) := by
  have hP : IsEtaleLocalOnSourceAndTarget (@AlgebraicGeometry.Perfect.{u}) :=
    perfect_isEtaleLocalOnSourceAndTarget inferInstance
  let T := BigFppfOver.toScheme B S hS
  set Wp := Set.range (pointsMap B S hS X' u)
  have hWo : IsOpen Wp :=
    (isOpenMap_pointsMap_of_isFlat_of_isLocallyOfFinitePresentation B S hS hX' hX u hflat
      hlfp).isOpen_range
  have hsub := isOpenSubspace_openSubspaceOfPoints B S hS hX Wp hWo
  set X₀ := openSubspaceOfPoints B S hS X Wp
  have hX₀ : IsAlgebraicSpace B S hS X₀.toFunctor := hsub.1
  let QEt := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) T
  have : QEt.IsStableUnderComposition :=
    inverseImage_isStableUnderComposition B S hS inferInstance
  have : QEt.presheaf.IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition QEt
  have hιét : QEt.presheaf X₀.ι := presheaf_etale_of_isOpenImmersion B S hS hsub.2
  obtain ⟨Wz, c, hcSurj, hcEtale⟩ := hZ.exists_atlas
  obtain ⟨U, a, α, hα, haSurj, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX₀ hZ (X₀.ι ≫ g) Wz c hcSurj hcEtale
  obtain ⟨V₀, b, hbSurj, hbEtale⟩ := hX'.exists_atlas
  let e := a ≫ X₀.ι
  have heEt : QEt.presheaf e := MorphismProperty.comp_mem _ _ _ haEtale hιét
  let Zp := heEt.rep.pullback (b ≫ u)
  let p : Zp ⟶ U := heEt.rep.fst' (b ≫ u)
  let q : Zp ⟶ V₀ := heEt.rep.snd (b ≫ u)
  have hsq := heEt.rep.isPullback' (b ≫ u)
  have hqEt : Etale (T.map q) := heEt.property (b ≫ u) (yoneda.map p) q hsq
  let A : yoneda.obj Zp ⟶ X' := yoneda.map q ≫ b
  have hAEt := etale_comp_of_scheme B S hS q b hqEt hbEtale
  have hAu : A ≫ u = yoneda.map p ≫ e := by
    simp only [A, Category.assoc]
    exact hsq.w.symm
  -- the chart `p` of `u` is flat, locally of finite presentation and surjective
  have hpflat : Flat (T.map p) := hflat Zp U A e p hAEt heEt hAu.symm
  have hplfp : LocallyOfFinitePresentation (T.map p) := hlfp Zp U A e p hAEt heEt hAu.symm
  have hpsurj : Surjective (T.map p) := by
    have hpts : Function.Surjective (pointsMap B S hS (yoneda.obj Zp) (yoneda.map p)) := by
      intro x
      have hx : pointsMap B S hS _ e x ∈ Wp := by
        rw [← range_pointsMap_ι_openSubspaceOfPoints B S hS Wp]
        exact ⟨pointsMap B S hS _ a x, by rw [← pointsMap_comp_apply]⟩
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨v, rfl⟩ := isSurjective_of_presheafSurjective B S hS b hbSurj x'
      have hsqA : IsPullback
          (ObjectProperty.homMk (yoneda.map p) :
            (⟨yoneda.obj Zp, isAlgebraicSpace_yoneda B S hS Zp⟩ : AlgebraicSpaces B S hS) ⟶
              ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)
          (ObjectProperty.homMk (yoneda.map q) :
            (⟨yoneda.obj Zp, isAlgebraicSpace_yoneda B S hS Zp⟩ : AlgebraicSpaces B S hS) ⟶
              ⟨yoneda.obj V₀, isAlgebraicSpace_yoneda B S hS V₀⟩)
          (ObjectProperty.homMk e : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
            AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩)
          (ObjectProperty.homMk (b ≫ u) : (⟨yoneda.obj V₀, isAlgebraicSpace_yoneda B S hS V₀⟩ :
            AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩) :=
        IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ hsq.w) hsq
      obtain ⟨w, hw, -⟩ := exists_point_of_isPullback B S hS hsqA x v
        (by
          change pointsMap B S hS _ e x = pointsMap B S hS _ (b ≫ u) v
          simp only [e, pointsMap_comp_apply] at hx' ⊢
          exact hx'.symm)
      exact ⟨w, hw⟩
    exact (MorphismProperty.relative_map_iff (F := yoneda)
      (P := MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) T)).mp
      ((surjective_yonedaMap_iff_surjective_pointsMap B S hS p).mpr hpts)
  -- the chart `p ≫ α` of `g ∘ u` is perfect, so `α` is perfect
  have hpα : Perfect (T.map (p ≫ α)) := by
    refine hperf Zp Wz A c (p ≫ α) hAEt hcEtale ?_
    rw [Functor.map_comp, Category.assoc, ← hα, ← Category.assoc A, hAu]
    simp only [e, Category.assoc]
  have hα' : Perfect (T.map α) := by
    rw [Functor.map_comp] at hpα
    exact perfect_of_comp_of_surjective_of_flat (T.map p) (T.map α) hpα
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS _ hP hX₀ hZ _).mpr
    ⟨U, Wz, a, c, α, haEtale, hcEtale, haSurj, hα.symm, hα'⟩

end RelativeFM.SpacesVerified.PerfectLocus

#print axioms RelativeFM.SpacesVerified.PerfectLocus.perfect_of_comp_of_surjective_of_flat
#print axioms RelativeFM.SpacesVerified.PerfectLocus.isPerfect_openSubspaceOfPoints_ι_comp
