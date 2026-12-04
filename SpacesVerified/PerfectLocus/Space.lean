/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.PerfectLocus.Affine
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.Spaces.ZariskiCoveringAffineCharts
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartAtPoint
import StacksFrontier.AlgebraicGeometry.Spaces.PointsOfPullback
import StacksFrontier.AlgebraicGeometry.Spaces.PointsMono
import StacksFrontier.AlgebraicGeometry.Spaces.ChartOpensOfOpenImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ApproximationQcqsRestrict
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedModulePullback
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPullback
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackEtale
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleMorphisms
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleOpenOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionQC
import StacksFrontier.AlgebraicGeometry.Spaces.PointsBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceCorrespondence
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.EtaleLocalProperty
import StacksFrontier.AlgebraicGeometry.FormalSpace.ModificationCompletionDescent
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.Summands
import StacksFrontier.AlgebraicGeometry.Spaces.StrictTransformIsoNearClosure
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactPointSpace
import StacksFrontier.AlgebraicGeometry.Spaces.PointsTopology

/-!
# The perfect locus of a pseudo-coherent object of an algebraic space

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599,
Lemma 5.14, for algebraic spaces, in the form used for Lemma 5.20 (i) (GL26 `lem:neeman188`,
second part, case (1)).

For `C ∈ D(𝒪_Z)` on an algebraic space `Z`, the **perfect locus** `perfectLocus C ⊂ |Z|` is
the set of points lying in the image of an étale morphism `e : h_T ⟶ Z` from an object of the
site with `Le^*C` perfect.

## Main definitions

* `perfectLocus`: the perfect locus of `C`, rendered by étale neighbourhoods.
* `perfectLocusSpace`, `perfectLocusι`: the open subspace `V ⊂ Z` with `|V| = perfectLocus C`
  and its open immersion into `Z`.

## Main results

* `isOpen_perfectLocus`: it is open (the image of an étale morphism is open, Stacks 03IR);
* `isPerfect_pull_perfectLocusι`: `C` is perfect on the open subspace `V ⊂ Z` with
  `|V| = perfectLocus C`;
* `range_pointsMap_subset_perfectLocus` (**Lemma 5.14**): if `Z` is locally Noetherian and `C` is
  quasi-coherent, pseudo-coherent and bounded below, then every morphism `v : Y ⟶ Z` of algebraic
  spaces with `Lv^*C` perfect maps `|Y|` into the perfect locus;
* `exists_lift_perfectLocusι`: such a `v` factors through `V ⟶ Z`;
* `exists_isQuasiCompactSpace_lift_isPerfect`: for `Y` quasi-compact, `v` factors through a
  quasi-compact open subspace `j : V ⟶ Z` with `Lj^*C` perfect.

## Implementation notes

`C` is perfect on its locus (`isPerfect_pull_perfectLocusι`): Stacks 03BZ for the subspace;
perfectness descends along the jointly surjective étale family of the witnesses, AxiomMath's
`isPerfect_of_forall_isPerfect_etaleRestrict`.

Proof of Lemma 5.14: for `y ∈ |Y|` choose an affine étale chart `s : h_U ⟶ Z` through `v(y)`
(`U` affine Noetherian, Stacks 03FX), an affine étale chart `h_W ⟶ Y ×_Z h_U` through a point
over `(y, u)` (Stacks 03H4 for the point), and let `g : W ⟶ U` be the second projection.  Then
`Lg^*(Ls^*C)` is a pullback of `Lv^*C`, hence perfect (Stacks 08H5); `RΓ(U, Ls^*C)` is
pseudo-coherent and bounded below (Stacks 066E, `isPseudoCoherent_sections_and_isGE`); so for
the prime of `Γ(W)` at the chosen point there is a basic open `D(t) ⊂ U` through `g(w)` on which
`Ls^*C` is perfect (Stacks 0BYP, `exists_basicOpen_isPerfect`), and `D(t) ⟶ U ⟶ Z` is the
étale witness.

**Deviations from [N, Lemma 5.14].**  Neeman's locus is the union of the sets `V_n` of points
admitting a flat neighbourhood on which `C` has Tor amplitude in `[-n, ∞)`; here the locus is
defined by étale neighbourhoods on which `C` is perfect, which is what Lemma 5.20 (i) uses; the
equivalence of the two is not proved.  Neeman asks `C ∈ D^b_qc` and `v` flat; here `C` is only
bounded below (`C ∈ D^{≥ c}`, used by Stacks 0BYP) and `v` is arbitrary (the ring-level
argument, `exists_away_isPerfect_of_isPerfect_baseChange`, uses only that a field extension is
faithfully flat).  Local Noetherianity of `Z` replaces quasi-compactness and
quasi-separatedness: it gives Stacks 066E on the affine charts.

Boundedness: `C ∈ D^{≥ c}` is a hypothesis; the pullback along the étale chart `s` stays in
`D^{≥ c}` (étale pullback is exact on homology); no
boundedness is claimed for the pullback along `v`, which is assumed perfect.

## References

* [N] A. Neeman, *An improvement on the base-change theorem and the functor f^!*,
  arXiv:1406.7599, Lemma 5.14.
* GL26, Lemma 5.20 (`lem:neeman188`).
* Stacks Project, tags 03BZ, 03FX, 03H4, 03IR, 066E, 08H5, 0BYP.

## Tags

perfect locus, perfect complex, pseudo-coherent, algebraic space, étale neighbourhood
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.PerfectLocus

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For a morphism `f : X ⟶ Y` from an affine scheme, a point `x ∈ X` and `t ∈ Γ(Y)` outside
the contraction of the prime of `x`, the image `f(x)` lies in the basic open `D(t)`. -/
theorem mem_basicOpen_of_notMem_comap_primeIdealOf {X Y : Scheme.{u}} [IsAffine X] (f : X ⟶ Y)
    (x : X) (t : Γ(Y, ⊤))
    (ht : t ∉ ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.comap f.appTop.hom) :
    f x ∈ Y.basicOpen t := by
  have hx : (isAffineOpen_top X).fromSpec ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩) ∈
      X.basicOpen (f.appTop t) := by
    change _ ∈ (isAffineOpen_top X).fromSpec ⁻¹ᵁ X.basicOpen (f.appTop t)
    rw [(isAffineOpen_top X).fromSpec_preimage_basicOpen]
    exact (PrimeSpectrum.mem_basicOpen _ _).2 (by simpa [Ideal.mem_comap] using ht)
  rw [(isAffineOpen_top X).fromSpec_primeIdealOf ⟨x, trivial⟩] at hx
  rw [← Scheme.preimage_basicOpen_top] at hx
  exact hx

variable {B S hS}

section Locus

variable {Z : AlgebraicSpaces B S hS}
  (C : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.1 Z.2))

/-- **The perfect locus** of `C ∈ D(𝒪_Z)` (Neeman, arXiv:1406.7599, Lemma 5.14, rendered by
étale neighbourhoods): the points of `Z` in the image of an étale morphism `e : h_T ⟶ Z` from an
object of the site along which `C` pulls back to a perfect object. -/
def perfectLocus :
    Set (points B S hS Z.1) :=
  {z | ∃ (T : BigFppfOver B S hS) (e : yoneda.obj T ⟶ Z.1),
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf e ∧
    z ∈ Set.range (pointsMap B S hS _ e) ∧
    (smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS
        (ObjectProperty.homMk e : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ :
          AlgebraicSpaces B S hS) ⟶ Z)).obj C)}

/-- **The perfect locus is open** (Neeman, arXiv:1406.7599, Lemma 5.14): it is a union of images
of étale morphisms, which are open (Stacks 03IR). -/
theorem isOpen_perfectLocus :
    IsOpen (perfectLocus C) := by
  refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
  obtain ⟨T, e, he, hzr, hC⟩ := hz
  exact ⟨_, fun z' hz' => ⟨T, e, he, hz', hC⟩,
    isOpen_range_pointsMap_of_isEtale B S hS e (isAlgebraicSpace_yoneda B S hS T) Z.2
      (isEtale_of_presheaf_etale B S hS he), hzr⟩

/-- The open subspace of `Z` whose points are the perfect locus of `C`. -/
abbrev perfectLocusSubfunctor :
    Subfunctor Z.1 :=
  openSubspaceOfPoints B S hS Z.1 (perfectLocus C)

theorem isOpenSubspace_perfectLocus :
    IsOpenSubspace B S hS (perfectLocusSubfunctor C) :=
  isOpenSubspace_openSubspaceOfPoints B S hS Z.2 _ (isOpen_perfectLocus C)

/-- The perfect locus of `C` as an algebraic space. -/
abbrev perfectLocusSpace :
    AlgebraicSpaces B S hS :=
  ⟨(perfectLocusSubfunctor C).toFunctor, (isOpenSubspace_perfectLocus C).1⟩

/-- The open immersion of the perfect locus of `C` into `Z`. -/
abbrev perfectLocusι :
    perfectLocusSpace C ⟶ Z :=
  ObjectProperty.homMk (perfectLocusSubfunctor C).ι

theorem isOpenImmersion_perfectLocusι :
    IsOpenImmersion B S hS (perfectLocusι C).hom :=
  (isOpenSubspace_perfectLocus C).2

/-- **`C` is perfect on its perfect locus**: the witnesses `e : h_T ⟶ Z` of the definition factor
through the open subspace `V` and form a jointly surjective étale family over it, along which
the restriction of `C` is perfect; perfectness descends (AxiomMath's
`isPerfect_of_forall_isPerfect_etaleRestrict`). -/
theorem isPerfect_pull_perfectLocusι :
    (smallEtaleRingedSite B S hS (perfectLocusSpace C).1 (perfectLocusSpace C).2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS (perfectLocusι C)).obj C) := by
  let P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  let ι' := {p : Σ T : BigFppfOver B S hS, yoneda.obj T ⟶ Z.1 // P.presheaf p.2 ∧
    (smallEtaleRingedSite B S hS (yoneda.obj p.1) (isAlgebraicSpace_yoneda B S hS p.1)).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS
        (ObjectProperty.homMk p.2 : (⟨yoneda.obj p.1, isAlgebraicSpace_yoneda B S hS p.1⟩ :
          AlgebraicSpaces B S hS) ⟶ Z)).obj C)}
  have hle : ∀ i : ι', Subfunctor.range i.1.2 ≤ perfectLocusSubfunctor C := fun i =>
    range_le_openSubspaceOfPoints_of_range_subset B S hS _ _ fun z hz =>
      ⟨i.1.1, i.1.2, i.2.1, hz, i.2.2⟩
  let Y : ι' → AlgebraicSpaces B S hS := fun i =>
    ⟨yoneda.obj i.1.1, isAlgebraicSpace_yoneda B S hS i.1.1⟩
  let f : ∀ i, Y i ⟶ perfectLocusSpace C := fun i =>
    ObjectProperty.homMk (Subfunctor.lift i.1.2 (hle i))
  have hfι : ∀ i, f i ≫ perfectLocusι C = ObjectProperty.homMk i.1.2 := fun i =>
    ObjectProperty.hom_ext _ (Subfunctor.lift_ι i.1.2 (hle i))
  have hf : ∀ i, IsEtale B S hS (f i).hom := fun i =>
    isEtale_of_presheaf_etale B S hS
      (MorphismProperty.presheaf_of_comp_mono _ (m := (perfectLocusSubfunctor C).ι)
        ((Subfunctor.lift_ι i.1.2 (hle i)).symm ▸ i.2.1))
  refine isPerfect_of_forall_isPerfect_etaleRestrict B S hS Y f hf ?_ _ fun i => ?_
  · intro x
    have hx : pointsMap B S hS _ (perfectLocusSubfunctor C).ι x ∈ perfectLocus C := by
      rw [← range_pointsMap_ι_openSubspaceOfPoints B S hS (perfectLocus C)]
      exact ⟨x, rfl⟩
    obtain ⟨T, e, he, ⟨y, hy⟩, hC⟩ := hx
    refine ⟨⟨⟨T, e⟩, he, hC⟩, y, pointsMap_injective_of_mono B S hS
      (perfectLocusSubfunctor C).ι ?_⟩
    rw [← pointsMap_comp_apply]
    exact (congrArg (fun φ => pointsMap B S hS _ φ y)
      (Subfunctor.lift_ι e (hle ⟨⟨T, e⟩, he, hC⟩))).trans hy
  · refine RingedSite.IsPerfect.of_iso _ i.2.2 ?_
    exact ((smallEtaleDerivedModulePullbackCongr B S hS (hfι i)).app C).symm ≪≫
      ((smallEtaleDerivedModulePullbackCompIso B S hS (f i) (perfectLocusι C)).app C).symm ≪≫
      (smallEtaleDerivedModulePullbackIsoEtale B S hS (f i) (hf i)).app _

/-- **Neeman, arXiv:1406.7599, Lemma 5.14** (for algebraic spaces, in the form used for
Lemma 5.20 (i)): let `Z` be a locally Noetherian algebraic space and `C ∈ D_qc(Z)`
pseudo-coherent with `Hⁱ(C) = 0` for `i < c`.  If `v : Y ⟶ Z` is a morphism of algebraic spaces
with `Lv^*C` perfect, then `v` maps `|Y|` into the perfect locus of `C`.

Deviations (module docstring): the locus is defined by étale neighbourhoods; `C` is bounded below
only and `v` is arbitrary (Neeman: `C ∈ D^b_qc`, `v` flat); local Noetherianity replaces
quasi-compactness and quasi-separatedness. -/
theorem range_pointsMap_subset_perfectLocus (hZ : B.Contains (⊤_ Scheme.{u}))
    (hZN : HasEtaleLocalProperty B S hS Z.1 (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (c : ℤ) (hCc : C.IsGE c)
    {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z)
    (hv : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS v).obj C)) :
    Set.range (pointsMap B S hS Y.1 v.hom) ⊆ perfectLocus C := by
  rintro _ ⟨y, rfl⟩
  -- an affine étale chart of `Z` through `v(y)`
  obtain ⟨U, s, hUa, hs, u, hu⟩ :=
    exists_affine_etale_chart_at_point B S hS Z.1 Z.2 (pointsMap B S hS Y.1 v.hom y)
  have := hUa
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS Z.1 (fun T : Scheme.{u} => IsLocallyNoetherian T)
      Z.2).mp hZN U s hs
  have : IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  -- an affine étale chart of `Y ×_Z h_U` through a point over `(y, u)`
  have hP := isAlgebraicSpace_pullback B S hS v.hom s Y.2 (isAlgebraicSpace_yoneda B S hS U) Z.2
  obtain ⟨w, hw₁, hw₂⟩ := exists_point_of_isPullback_presheaf B S hS
    (IsPullback.of_hasPullback v.hom s) y u hu.symm
  obtain ⟨W, a, hWa, -, w', hw'⟩ := exists_affine_etale_chart_at_point B S hS _ hP w
  have := hWa
  let g : W ⟶ U := yoneda.preimage (a ≫ pullback.snd v.hom s)
  let sS : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) ⟶ Z :=
    ObjectProperty.homMk s
  let aY : (⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩ : AlgebraicSpaces B S hS) ⟶ Y :=
    ObjectProperty.homMk (a ≫ pullback.fst v.hom s)
  have hcomm : aY ≫ v = representedSpaceMap B S hS g ≫ sS := by
    refine ObjectProperty.hom_ext _ ?_
    change (a ≫ pullback.fst v.hom s) ≫ v.hom = yoneda.map g ≫ s
    rw [Functor.map_preimage, Category.assoc, Category.assoc, pullback.condition]
  set E := (smallEtaleDerivedModulePullback B S hS sS).obj C
  -- `Lg^*E` is a pullback of `Lv^*C`, hence perfect
  have hE : (smallEtaleRingedSite B S hS (yoneda.obj W)
      (isAlgebraicSpace_yoneda B S hS W)).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E) :=
    RingedSite.IsPerfect.of_iso _ (isPerfect_smallEtaleDerivedModulePullback aY _ hv)
      ((smallEtaleDerivedModulePullbackCompIso B S hS aY v).app C ≪≫
        (smallEtaleDerivedModulePullbackCongr B S hS hcomm).app C ≪≫
        ((smallEtaleDerivedModulePullbackCompIso B S hS _ sS).app C).symm)
  -- the sections of `E` are pseudo-coherent and bounded below (Stacks 066E)
  have hEq : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E :=
    derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ sS C hCq
  have hEpc := isPseudoCoherent_smallEtaleDerivedModulePullback sS C hCpc
  -- étale pullback is exact, so `E ∈ D^{≥ c}`
  have hsE : IsEtale B S hS sS.hom := isEtale_of_presheaf_etale B S hS hs
  have : (etaleModulePullback.{u, u} B S hS sS hsE).Additive :=
    etaleModulePullback_additive B S hS sS hsE
  have : PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS sS hsE) :=
    preservesFiniteLimits_etaleModulePullback B S hS sS hsE
  have : PreservesFiniteColimits (etaleModulePullback.{u, u} B S hS sS hsE) :=
    preservesFiniteColimits_etaleModulePullback B S hS sS hsE
  have hEc : ∀ i < c, IsZero ((DerivedCategory.homologyFunctor _ i).obj E) := fun i hi =>
    (((etaleModulePullback.{u, u} B S hS sS hsE).map_isZero
      ((DerivedCategory.isGE_iff C c).1 hCc i hi)).of_iso
      (((etaleModulePullback.{u, u} B S hS sS hsE).mapDerivedCategoryHomologyIso i).app C)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso
        ((smallEtaleDerivedModulePullbackIsoEtale B S hS sS hsE).app C))
  obtain ⟨hKpc, hKc⟩ := isPseudoCoherent_sections_and_isGE B S hS hZ E hEq hEpc c hEc
  -- a basic open of `U` through `g(w')` on which `E` is perfect (Stacks 0BYP)
  let x := pointsToScheme B S hS W w'
  obtain ⟨t, ht, hperf⟩ := exists_basicOpen_isPerfect B S hS g E hEq hKpc ⟨c, hKc⟩ hE
    ((isAffineOpen_top _).primeIdealOf ⟨x, trivial⟩).asIdeal
  set D := ((BigFppfOver.toScheme B S hS).obj U).basicOpen t
  have : AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (openSubHom U D)) := by
    rw [toScheme_map_openSubHom]; exact inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι _))
  have he : IsEtale B S hS (yoneda.map (openSubHom U D) ≫ s) :=
    isEtale_yoneda_map_comp_of_isOpenImmersion B S hS ⟨CostructuredArrow.mk s, hs⟩
      (openSubHom U D)
  refine ⟨openSub U D, yoneda.map (openSubHom U D) ≫ s,
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 he, ?_, ?_⟩
  · -- `v(y) = s(g(w'))` and `g(w') ∈ D(t)`
    have hgx : (BigFppfOver.toScheme B S hS).map g x ∈ D :=
      mem_basicOpen_of_notMem_comap_primeIdealOf _ x t ht
    obtain ⟨z, hz⟩ := mem_range_pointsMap_yoneda_map B S hS (openSubHom U D)
      (pointsMap B S hS _ (yoneda.map g) w') (by
        rw [pointsToScheme_pointsMap_yoneda, toScheme_map_openSubHom]
        exact (Scheme.Opens.range_ι D).symm.subset hgx)
    refine ⟨z, ?_⟩
    rw [pointsMap_comp_apply, hz, Functor.map_preimage, pointsMap_comp_apply, hw', hw₂, hu]
  · refine RingedSite.IsPerfect.of_iso _ hperf ?_
    exact (smallEtaleDerivedModulePullbackCompIso B S hS _ sS).app C ≪≫
      (smallEtaleDerivedModulePullbackCongr B S hS (ObjectProperty.hom_ext _ rfl)).app C

/-- **A morphism along which `C` becomes perfect factors through the perfect locus** (Neeman,
arXiv:1406.7599, Lemma 5.14, with Stacks 03BZ): under the hypotheses of
`range_pointsMap_subset_perfectLocus`, `v` factors through the open immersion
`perfectLocusι C`. -/
@[paper Nee23 "5.14" "algebraic spaces, the perfect locus by étale neighbourhoods"]
theorem exists_lift_perfectLocusι (hZ : B.Contains (⊤_ Scheme.{u}))
    (hZN : HasEtaleLocalProperty B S hS Z.1 (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (c : ℤ) (hCc : C.IsGE c)
    {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z)
    (hv : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS v).obj C)) :
    ∃ v' : Y ⟶ perfectLocusSpace C, v' ≫ perfectLocusι C = v :=
  have h := range_le_openSubspaceOfPoints_of_range_subset B S hS v.hom _
    (range_pointsMap_subset_perfectLocus C hZ hZN hCq hCpc c hCc v hv)
  ⟨ObjectProperty.homMk (Subfunctor.lift v.hom h),
    ObjectProperty.hom_ext _ (Subfunctor.lift_ι v.hom h)⟩

/-- **Compact open neighbourhoods inside the perfect locus**: if `v : Y ⟶ Z` maps the points of a
quasi-compact `Y` into the perfect locus of `C`, then the image of `|Y|` lies in a compact open
subset of the perfect locus: a finite union of images of étale morphisms from affine objects
along which `C` is perfect (Stacks 03FX at a point; the images are open, Stacks 03IR). -/
theorem exists_isCompact_isOpen_subset_perfectLocus {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z)
    (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hv : Set.range (pointsMap B S hS Y.1 v.hom) ⊆ perfectLocus C) :
    ∃ T : Set (points B S hS Z.1), IsOpen T ∧ IsCompact T ∧ T ⊆ perfectLocus C ∧
      Set.range (pointsMap B S hS Y.1 v.hom) ⊆ T := by
  have key : ∀ z ∈ perfectLocus C, ∃ U : Set (points B S hS Z.1),
      IsOpen U ∧ IsCompact U ∧ U ⊆ perfectLocus C ∧ z ∈ U := by
    rintro z ⟨T, e, he, ⟨t, rfl⟩, hC⟩
    obtain ⟨W, b, hWa, hb, w, hw⟩ := exists_affine_etale_chart_at_point B S hS (yoneda.obj T)
      (isAlgebraicSpace_yoneda B S hS T) t
    have := isMultiplicative_presheaf_etale B S hS
    have he' := MorphismProperty.comp_mem _ b e hb he
    let bS : (⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩ : AlgebraicSpaces B S hS) ⟶
        ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ := ObjectProperty.homMk b
    let eS : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶
        Z :=
      ObjectProperty.homMk e
    have hC' : (smallEtaleRingedSite B S hS (yoneda.obj W)
        (isAlgebraicSpace_yoneda B S hS W)).IsPerfect
        ((smallEtaleDerivedModulePullback B S hS
          (ObjectProperty.homMk (b ≫ e) : (⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩ :
            AlgebraicSpaces B S hS) ⟶ Z)).obj C) :=
      RingedSite.IsPerfect.of_iso _ (isPerfect_smallEtaleDerivedModulePullback bS _ hC)
        ((smallEtaleDerivedModulePullbackCompIso B S hS bS eS).app C ≪≫
          (smallEtaleDerivedModulePullbackCongr B S hS (ObjectProperty.hom_ext _ rfl)).app C)
    have : CompactSpace (points B S hS (yoneda.obj W)) :=
      (isQuasiCompactSpace_iff_compactSpace_points B S hS _
        (isAlgebraicSpace_yoneda B S hS W)).1
        (isQuasiCompactSpace_yoneda_of_isAffine B S hS W hWa)
    exact ⟨_, isOpen_range_pointsMap_of_isEtale B S hS (b ≫ e)
      (isAlgebraicSpace_yoneda B S hS W) Z.2 (isEtale_of_presheaf_etale B S hS he'),
      isCompact_range (continuous_pointsMap B S hS (b ≫ e)),
      fun z' hz' => ⟨W, b ≫ e, he', hz', hC'⟩, ⟨w, by rw [pointsMap_comp_apply, hw]⟩⟩
  choose U hUo hUc hUsub hzU using key
  have : CompactSpace (points B S hS Y.1) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS _ Y.2).1 hYqc
  have hK : IsCompact (Set.range (pointsMap B S hS Y.1 v.hom)) :=
    isCompact_range (continuous_pointsMap B S hS v.hom)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun y : points B S hS Y.1 => U (pointsMap B S hS Y.1 v.hom y) (hv ⟨y, rfl⟩))
    (fun y => hUo _ _) (by
      rintro _ ⟨y, rfl⟩
      exact Set.mem_iUnion.2 ⟨y, hzU _ _⟩)
  exact ⟨_, isOpen_biUnion fun y _ => hUo _ _, t.isCompact_biUnion fun y _ => hUc _ _,
    Set.iUnion₂_subset fun y _ => hUsub _ _, ht⟩

/-- **A quasi-compact open subspace on which `C` is perfect, through which `v` factors** (Neeman,
arXiv:1406.7599, Lemma 5.14, in the form used for Lemma 5.20 (i)): under the hypotheses of
`range_pointsMap_subset_perfectLocus`, with `Y` quasi-compact, `v` factors through a
quasi-compact open subspace `j : V ⟶ Z` with `Lj^*C` perfect. -/
theorem exists_isQuasiCompactSpace_lift_isPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    (hZN : HasEtaleLocalProperty B S hS Z.1 (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (c : ℤ) (hCc : C.IsGE c)
    {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hv : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS v).obj C)) :
    ∃ (V : AlgebraicSpaces B S hS) (j : V ⟶ Z) (v' : Y ⟶ V), IsOpenImmersion B S hS j.hom ∧
      IsQuasiCompactSpace B S hS V.1 ∧ v' ≫ j = v ∧
      (smallEtaleRingedSite B S hS V.1 V.2).IsPerfect
        ((smallEtaleDerivedModulePullback B S hS j).obj C) := by
  obtain ⟨T, hTo, hTc, hTsub, hvT⟩ := exists_isCompact_isOpen_subset_perfectLocus C v hYqc
    (range_pointsMap_subset_perfectLocus C hZ hZN hCq hCpc c hCc v hv)
  have hT := isOpenSubspace_openSubspaceOfPoints B S hS Z.2 T hTo
  let V : AlgebraicSpaces B S hS := ⟨(openSubspaceOfPoints B S hS Z.1 T).toFunctor, hT.1⟩
  let j : V ⟶ Z := ObjectProperty.homMk (openSubspaceOfPoints B S hS Z.1 T).ι
  have hle : openSubspaceOfPoints B S hS Z.1 T ≤ perfectLocusSubfunctor C :=
    openSubspaceOfPoints_mono B S hS hTsub
  let k : V ⟶ perfectLocusSpace C := ObjectProperty.homMk (Subfunctor.homOfLe hle)
  have hk : k ≫ perfectLocusι C = j := ObjectProperty.hom_ext _ (Subfunctor.homOfLe_ι hle)
  have hvle := range_le_openSubspaceOfPoints_of_range_subset B S hS v.hom T hvT
  refine ⟨V, j, ObjectProperty.homMk (Subfunctor.lift v.hom hvle), hT.2,
    isQuasiCompactSpace_of_isOpenImmersion_of_isCompact hT.1 _ hT.2
      (by rw [range_pointsMap_ι_openSubspaceOfPoints]; exact hTc),
    ObjectProperty.hom_ext _ (Subfunctor.lift_ι v.hom hvle), ?_⟩
  exact RingedSite.IsPerfect.of_iso _
    (isPerfect_smallEtaleDerivedModulePullback k _ (isPerfect_pull_perfectLocusι C))
    ((smallEtaleDerivedModulePullbackCompIso B S hS k (perfectLocusι C)).app C ≪≫
      (smallEtaleDerivedModulePullbackCongr B S hS hk).app C)

open ZeroObject in
/-- **Non-vacuity** of the hypotheses of `range_pointsMap_subset_perfectLocus` and
`exists_lift_perfectLocusι`: the zero object of `D(𝒪_Z)` is quasi-coherent, pseudo-coherent and
in `D^{≥ 0}`, and its pullback along every morphism `v : Y ⟶ Z` is perfect. -/
theorem range_pointsMap_subset_perfectLocus_nonVacuity {Y : AlgebraicSpaces B S hS}
    (v : Y ⟶ Z) :
    QcohDerived B S hS Z 0 ∧ (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent 0 ∧
      (0 : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.1 Z.2)).IsGE 0 ∧
      (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
        ((smallEtaleDerivedModulePullback B S hS v).obj 0) :=
  ⟨fun n => SheafOfModules.IsQuasicoherentOnSite.of_isZero
      ((DerivedCategory.homologyFunctor _ n).map_isZero (isZero_zero _)),
    RingedSite.isPseudoCoherent_of_isZero_general _ _ (isZero_zero _),
    (DerivedCategory.isGE_iff _ 0).2 fun i _ =>
      (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _),
    isPerfect_of_isZero B S hS ((smallEtaleDerivedModulePullback B S hS v).map_isZero
      (isZero_zero _))⟩

end Locus

end RelativeFM.SpacesVerified.PerfectLocus

#print axioms RelativeFM.SpacesVerified.PerfectLocus.mem_basicOpen_of_notMem_comap_primeIdealOf
#print axioms RelativeFM.SpacesVerified.PerfectLocus.isOpen_perfectLocus
#print axioms RelativeFM.SpacesVerified.PerfectLocus.isPerfect_pull_perfectLocusι
#print axioms RelativeFM.SpacesVerified.PerfectLocus.range_pointsMap_subset_perfectLocus
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_lift_perfectLocusι
#print axioms RelativeFM.SpacesVerified.PerfectLocus.range_pointsMap_subset_perfectLocus_nonVacuity
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_isCompact_isOpen_subset_perfectLocus
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_isQuasiCompactSpace_lift_isPerfect
