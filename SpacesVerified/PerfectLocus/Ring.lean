/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import StacksFrontier.Homology.Perfect.BaseChangeVanishingAbove
import StacksFrontier.Homology.Perfect.MinimalRepresentative.PrincipalNeighbourhood
import StacksFrontier.Homology.Perfect.Local
import StacksFrontier.Homology.Perfect.BaseChange
import StacksFrontier.Homology.Perfect.Saturation
import StacksFrontier.Homology.Perfect.Filtration

/-!
# Perfectness spreads out from a flat base change (ring level)

A step of Neeman, arXiv:1406.7599, Lemma 5.14 and Lemma 5.17 (the open locus where a
pseudo-coherent complex is perfect, and its behaviour under flat base change), at the level of
rings.

## Main results

* `fibreCohomologyVanishes_of_isPerfect_baseChange`: let `f : R ⟶ R'` be a ring map, `q'` a
  prime of `R'`, and `K ∈ D(R)` pseudo-coherent with `K ⊗^L_R R'` perfect.  Then the derived
  fibre `K ⊗^L_R κ(q' ∩ R)` has no cohomology below some degree: the fibre
  `(K ⊗^L R') ⊗^L κ(q')` of the perfect complex `K ⊗^L R'` is bounded below (Stacks 066W), it is
  `(K ⊗^L κ(q' ∩ R)) ⊗ κ(q')`, and the field extension `κ(q' ∩ R) ⟶ κ(q')` is faithfully flat.
* `exists_away_isPerfect_of_isPerfect_baseChange`: if moreover `K` is bounded below, there is
  `g ∈ R` outside `q' ∩ R` with `K ⊗^L_R R_g` perfect (Stacks 0BYP).

## Implementation notes

Stacks 0BYP is
`StacksDraft.Perfect.exists_away_bounded_free_complex_representing_of_fibre_vanishing_below`.
No flatness of `f` is needed.  Boundedness: `K` bounded below is a hypothesis of the second
statement (it is used by Stacks 0BYP); the fibre of a perfect complex is bounded below by
perfectness.  The three auxiliary facts `homology_isZero_below_of_isPerfect`,
`isPseudoCoherent_totalDerivedExtensionScalars`, `totalDerivedExtensionScalars_comp_obj` are
private lemmas of AxiomMath's `StacksFrontier/Homology/Perfect/Local.lean`, restated and proved
here by the same arguments.  Non-vacuity: `exists_away_isPerfect_nonVacuity`.

Nothing is assumed.

## References

* A. Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599,
  Lemmas 5.14 and 5.17.
* Stacks Project, tags 066W, 0BYP.

## Tags

perfect complex, pseudo-coherent, derived base change, derived fibre, localization
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

universe u

attribute [local instance] HasDerivedCategory.standard

namespace RelativeFM.SpacesVerified.PerfectLocus

open StacksDraft.Perfect

/-- A perfect object of `D(R)` has no cohomology in all sufficiently low degrees (the argument of
AxiomMath's private `homology_isZero_below_of_isPerfect`). -/
theorem homology_isZero_below_of_isPerfect {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : IsPerfect K) :
    ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) := by
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨e⟩⟩ := hK
  refine ⟨a, fun i hi => ?_⟩
  have hPi : IsZero (P.X i) := P.isZero_of_isStrictlyGE a i hi
  exact (((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app P).isZero_iff.mpr
    (ShortComplex.isZero_homology_of_isZero_X₂ (P.sc i) hPi)).of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso e)

/-- Derived extension of scalars preserves pseudo-coherence (the argument of AxiomMath's private
`pseudoCoherent_totalDerived`). -/
theorem isPseudoCoherent_totalDerivedExtensionScalars {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) :
    StacksDraft.PseudoCoherence.IsPseudoCoherent
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := hK
  obtain ⟨b, hb⟩ := hP.upperBound
  let _ : Algebra R A := f.toAlgebra
  let F := ModuleCat.extendScalars.{u, u, u} f
  let PA := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let D := totalDerivedExtensionScalars.{u, u, u} f
  have (i : ℤ) : Module.Free R (P.X i) := (hP.finiteFree i).2
  have (i : ℤ) : Module.Projective R (P.X i) := inferInstance
  have : ∀ i, Projective (P.X i) := fun i => ModuleCat.projective_of_categoryTheory_projective _
  have hPle : P.IsStrictlyLE b := hb
  have hc : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P b
  refine ⟨PA, ?_, ⟨(@asIso _ _ _ _ (D.comparison.app P) hc).symm ≪≫ D.functor.mapIso e⟩⟩
  refine ⟨⟨b, by dsimp only [PA]; infer_instance⟩, fun i => ⟨?_, ?_⟩⟩
  · change Module.Finite A (TensorProduct R A (P.X i))
    have : Module.Finite R (P.X i) := (hP.finiteFree i).1
    infer_instance
  · change Module.Free A (TensorProduct R A (P.X i))
    infer_instance

/-- Derived base change along a composite is the composite of the derived base changes, on a
pseudo-coherent object (the argument of AxiomMath's private
`totalDerived_comp_obj_of_pseudoCoherent`). -/
theorem totalDerivedExtensionScalars_comp_obj {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] (f : R →+* A) (g : A →+* B) (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) :
    Nonempty ((totalDerivedExtensionScalars.{u, u, u} g).functor.obj
        ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K) ≅
      (totalDerivedExtensionScalars.{u, u, u} (g.comp f)).functor.obj K) := by
  obtain ⟨P, ⟨b, hb⟩, hP, ⟨e⟩⟩ :=
    (StacksDraft.PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective
      K 0).2.1.mp hK
  let F := ModuleCat.extendScalars.{u, u, u} f
  let PA : CochainComplex (ModuleCat.{u} A) ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hPle : P.IsStrictlyLE b := hb
  have (i : ℤ) : Module.Projective R (P.X i) := (hP i).2
  have : ∀ i, Projective (P.X i) := fun i => ModuleCat.projective_of_categoryTheory_projective _
  have hPAle : PA.IsStrictlyLE b := by dsimp only [PA]; infer_instance
  let _ : Algebra R A := f.toAlgebra
  have : ∀ i, Projective (PA.X i) := fun i => by
    have hproj : Module.Projective A ((PA.X i : Type u)) := by
      change Module.Projective A (TensorProduct R A (P.X i))
      infer_instance
    exact ModuleCat.projective_of_categoryTheory_projective (PA.X i)
  let Df := totalDerivedExtensionScalars.{u, u, u} f
  let Dg := totalDerivedExtensionScalars.{u, u, u} g
  let Dgf := totalDerivedExtensionScalars.{u, u, u} (g.comp f)
  have hf : IsIso (Df.comparison.app P) := Df.comparison_isIso_of_projective P b
  have hg : IsIso (Dg.comparison.app PA) := Dg.comparison_isIso_of_projective PA b
  have hgf : IsIso (Dgf.comparison.app P) := Dgf.comparison_isIso_of_projective P b
  exact ⟨Dg.functor.mapIso
      (Df.functor.mapIso e.symm ≪≫ @asIso _ _ _ _ (Df.comparison.app P) hf) ≪≫
    @asIso _ _ _ _ (Dg.comparison.app PA) hg ≪≫
    (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g) (ComplexShape.up ℤ))
      DerivedCategory.Q).symm.app P ≪≫
    (@asIso _ _ _ _ (Dgf.comparison.app P) hgf).symm ≪≫ (Dgf.functor.mapIso e.symm).symm⟩

/-- **The derived fibre at `q' ∩ R` is bounded below when the derived base change to `R'` is
perfect** (a step of Neeman, arXiv:1406.7599, Lemma 5.17): for a ring map `f : R ⟶ R'`, a prime
`q'` of `R'` and a pseudo-coherent `K ∈ D(R)` with `K ⊗^L_R R'` perfect, there is `a` with
`Hⁱ(K ⊗^L_R κ(q' ∩ R)) = 0` for all `i < a`. -/
theorem fibreCohomologyVanishes_of_isPerfect_baseChange {R R' : Type u} [CommRing R]
    [CommRing R'] (f : R →+* R') (q' : Ideal R') [q'.IsPrime]
    (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K)
    (hperf : IsPerfect ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K)) :
    ∃ a : ℤ, ∀ i : ℤ, i < a → FibreCohomologyVanishes.{u, u} (q'.comap f) K i := by
  set p := q'.comap f
  set g' := algebraMap R' q'.ResidueField
  set e : p.ResidueField →+* q'.ResidueField := Ideal.ResidueField.map p q' f rfl
  have hcomp : g'.comp f = e.comp (algebraMap R p.ResidueField) :=
    RingHom.ext fun r => (Ideal.ResidueField.map_algebraMap p q' f rfl r).symm
  -- the fibre of the perfect complex `K ⊗^L R'` at `q'` is bounded below
  obtain ⟨a, ha⟩ := homology_isZero_below_of_isPerfect _
    (isPerfect_derivedExtensionScalars.{u, u, u} g' _ hperf)
  refine ⟨a, fun i hi => ?_⟩
  obtain ⟨e₁⟩ := totalDerivedExtensionScalars_comp_obj f g' K hK
  have h3 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} q'.ResidueField) i).obj
      ((totalDerivedExtensionScalars.{u, u, u} (g'.comp f)).functor.obj K)) :=
    (ha i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e₁.symm)
  rw [hcomp] at h3
  obtain ⟨e₂⟩ := totalDerivedExtensionScalars_comp_obj (algebraMap R p.ResidueField) e K hK
  have h4 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} q'.ResidueField) i).obj
      ((totalDerivedExtensionScalars.{u, u, u} e).functor.obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R p.ResidueField)).functor.obj
          K))) :=
    h3.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e₂)
  -- the field extension `κ(q' ∩ R) → κ(q')` is faithfully flat
  let : Algebra p.ResidueField q'.ResidueField := e.toAlgebra
  have hflat : e.Flat := by
    change Module.Flat p.ResidueField q'.ResidueField
    infer_instance
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  let F := ModuleCat.extendScalars.{u, u, u} e
  have : PreservesColimitsOfSize.{0, 0} F :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} e).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits F := PreservesColimitsOfSize.preservesFiniteColimits F
  set X := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R p.ResidueField)).functor.obj K
  have h5 : IsZero (F.obj ((DerivedCategory.homologyFunctor _ i).obj X)) :=
    (h4.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
        ((RingTheory.TorIndependence.flatDerivedExtensionScalarsIso e hflat).app X).symm)).of_iso
      ((StacksDraft.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso F i).app X).symm
  exact (fibreCohomologyVanishes_iff_isZero_homology.{u, u} p K hK i).2
    ((StacksDraft.TorAmplitude.FaithfullyFlat.isZero_extendScalars_iff _).1 h5)

/-- **Perfectness spreads out from a derived base change** (Neeman, arXiv:1406.7599,
Lemma 5.14 with Lemma 5.17; Stacks 0BYP): for a ring map `f : R ⟶ R'`, a prime `q'` of `R'` and a
pseudo-coherent, bounded below `K ∈ D(R)` with `K ⊗^L_R R'` perfect, there is `g ∈ R` outside
`q' ∩ R` such that `K ⊗^L_R R_g` is perfect. -/
theorem exists_away_isPerfect_of_isPerfect_baseChange {R R' : Type u} [CommRing R]
    [CommRing R'] (f : R →+* R') (q' : Ideal R') [q'.IsPrime]
    (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) (hbdd : ∃ c : ℤ, K.IsGE c)
    (hperf : IsPerfect ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K)) :
    ∃ g : R, g ∉ q'.comap f ∧
      IsPerfect ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap R (Localization.Away g))).functor.obj K) := by
  obtain ⟨a, ha⟩ := fibreCohomologyVanishes_of_isPerfect_baseChange f q' K hK hperf
  obtain ⟨g, hg, hgp, -⟩ :=
    exists_away_bounded_free_complex_representing_of_fibre_vanishing_below.{u, u} (q'.comap f)
      K hK hbdd a (fun i hi =>
        (fibreCohomologyVanishes_iff_isZero_homology.{u, u} (q'.comap f) K hK i).1 (ha i hi))
  exact ⟨g, hg, hgp⟩

open ZeroObject in
/-- **Non-vacuity of `exists_away_isPerfect_of_isPerfect_baseChange`**: for every commutative ring
`R` and prime `q`, the zero object of `D(R)` is pseudo-coherent, bounded below, and has perfect
derived base change along `𝟙 R`. -/
theorem exists_away_isPerfect_nonVacuity {R : Type u} [CommRing R] :
    ∃ K : DerivedCategory (ModuleCat.{u} R),
      StacksDraft.PseudoCoherence.IsPseudoCoherent K ∧ (∃ c : ℤ, K.IsGE c) ∧
        IsPerfect ((totalDerivedExtensionScalars.{u, u, u} (RingHom.id R)).functor.obj K) := by
  have h0 : IsZero (0 : DerivedCategory (ModuleCat.{u} R)) := isZero_zero _
  exact ⟨0, isPseudoCoherent_of_isPerfect.{u, u} _ (isPerfect_of_isZero _ h0),
    ⟨0, DerivedCategory.TStructure.t.isGE_of_isZero h0 0⟩,
    isPerfect_of_isZero _ ((totalDerivedExtensionScalars.{u, u, u} (RingHom.id
        R)).functor.map_isZero
      h0)⟩

end RelativeFM.SpacesVerified.PerfectLocus

#print axioms RelativeFM.SpacesVerified.PerfectLocus.homology_isZero_below_of_isPerfect
#print axioms RelativeFM.SpacesVerified.PerfectLocus.isPseudoCoherent_totalDerivedExtensionScalars
#print axioms RelativeFM.SpacesVerified.PerfectLocus.totalDerivedExtensionScalars_comp_obj
#print axioms RelativeFM.SpacesVerified.PerfectLocus.fibreCohomologyVanishes_of_isPerfect_baseChange
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_away_isPerfect_of_isPerfect_baseChange
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_away_isPerfect_nonVacuity
