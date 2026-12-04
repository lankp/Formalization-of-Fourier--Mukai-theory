/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.SingleDegreeFreeFieldPoints

/-!
# Stacks 068W on a quasi-compact algebraic space: pointwise bounds on the derived fibres

Guisado Villalgordo–Lank (GL26), §3, the step of **Proposition 3.12** (`prop:perfectness`),
(4) ⇒ (1), that AxiomMath's Stacks 068V on spaces does not give: there the derived fibres `Ly^*E`
of a pseudo-coherent `E` at the field-valued points `y` are assumed to vanish outside one window
`[a, b]` (`Space.isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology`);
GL26's (4) only bounds each `Ly^*E`, with bounds that may depend on `y`.

## Main results

* **Theorem** (`isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint`).  Let `Y` be
  a quasi-compact algebraic space and `E ∈ D(𝒪_Y)` pseudo-coherent and bounded below.  If for
  every field-valued point `y` there is `c` with `Hⁱ(Ly^*E) = 0` for `i < c`, then `E` is
  perfect.

## Implementation notes

The proof follows AxiomMath's proof of 068V on spaces, with the ring-level Stacks 068W
(`StacksDraft.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria`)
in place of the ring-level 068V: on a surjective étale chart `φ : h_{Spec A} ⟶ Y`,
`φ^*E ≅ ε^*(P~)` for a bounded above complex `P` of finite free `A`-modules; the derived fibre of
`P` at a prime `𝔮` of `A` is a derived fibre of `E` at a field-valued point, so it vanishes in
low degrees; `P` is bounded below since `E` is and `ε^*((-)~)` reflects vanishing of cohomology;
so `P` is perfect by 068W, and then perfect on the chart (Stacks 08HG) and on `Y` (perfectness
is étale local).

The boundedness of `E` from below is needed: it is part of GL26's hypothesis `E ∈ D^b_qc(X)`.

Everything used is an AxiomMath theorem (commit `f56a316`); no input.

## References

* GL26 §3, Proposition 3.12; Stacks Project, Tags 068V, 068W, 08HG.

## Tags

perfect complex, pseudo-coherent, derived fibre, field-valued point, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace RelativeFM.SpacesVerified

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

open scoped Stacks.StandardDerivedModel

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}

section Chart

variable {A : Type u} [CommRing A] (hA : B.Contains (Spec (CommRingCat.of A)))
  (g : B.obj hA ⟶ B.obj hS)
  (φ : (schemeSpace (specFppfOver B S hS hA g) : AlgebraicSpaces B S hS) ⟶ Y)
  (hφ : IsEtale B S hS φ.hom) (E : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
  (P : CochainComplex (ModuleCat.{u} A) ℤ)

/-- **The derived fibres of the chart model vanish in low degrees, prime by prime.**  Let
`φ : h_{Spec A} ⟶ Y` be étale with `φ^*E ≅ ε^*(P~)` for a bounded above complex `P` of finite
free `A`-modules.  If every derived fibre `Ly^*E` at a field-valued point vanishes below some
degree, then so does every `κ(𝔮) ⊗_A P`.  (AxiomMath's
`isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint`, degree by degree, with the
hypothesis read at the one field-valued point its proof uses.) -/
theorem exists_isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint
    (hP : StacksDraft.PseudoCoherence.IsBoundedAboveFiniteFree P)
    (eP : letI := etaleModulePullback_additive.{u, u} B S hS φ hφ
      letI := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
      letI := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
      (etaleModulePullback.{u, u} B S hS φ hφ).mapDerivedCategory.obj E ≅
        (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
          ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
            (Iso.refl ((BigFppfOver.toScheme B S hS).obj
              (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)))
    (h : ∀ p : FieldValuedPoint B S hS Y.1, ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((smallEtaleDerivedModulePullback B S hS p.toSpace).obj E)))
    (p : PrimeSpectrum A) :
    ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero (((CochainComplex.extendScalars (algebraMap A p.asIdeal.ResidueField)).obj
        P).homology i) := by
  let := etaleModulePullback_additive.{u, u} B S hS φ hφ
  let := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
  let := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
  let κ := p.asIdeal.ResidueField
  have hκ : B.Contains (Spec (CommRingCat.of κ)) :=
    BigFppfSite.contains_spec_residueField_atPrime B hA p.asIdeal
  let gκ : B.obj hκ ⟶ B.obj hS :=
    (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom (algebraMap A κ))) :
      B.obj hκ ⟶ B.obj hA) ≫ g
  let j := specFppfOverMap B S hS hA g hκ gκ rfl
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
    (schemeSpaceMap j)
  obtain ⟨e₆⟩ := nonempty_smallEtaleDerivedModulePullback_chartModel_iso B S hS hA g hκ gκ rfl
    P hP
  obtain ⟨e₅⟩ := nonempty_etaleModulePullback_mapDerivedCategory_iso φ hφ E
  let r : FieldValuedPoint B S hS (yoneda.obj (specFppfOver B S hS hA g)) :=
    ⟨κ, hκ, gκ.hom, j⟩
  have hr : FieldValuedPoint.toSpace (Y := schemeSpace (specFppfOver B S hS hA g)) r =
      schemeSpaceMap j :=
    ObjectProperty.hom_ext _ (yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_yoneda_map j).symm)
  have ht : (r.map B S hS _ φ.hom).toSpace = schemeSpaceMap j ≫ φ := by
    rw [FieldValuedPoint.toSpace_map (Y := Y) φ r, hr]
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS φ
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
    (schemeSpaceMap j ≫ φ)
  obtain ⟨c, hc⟩ := h (r.map B S hS _ φ.hom)
  rw [ht] at hc
  let e : (smallEtaleDerivedModulePullback B S hS (schemeSpaceMap j ≫ φ)).obj E ≅
      _ := ((smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS (schemeSpaceMap j)
        φ).app E).symm ≪≫
      (smallEtaleDerivedModulePullback B S hS (schemeSpaceMap j)).mapIso
        (e₅.symm ≪≫ eP) ≪≫ e₆
  exact ⟨c, fun i hi => isZero_homology_of_isZero_homology_chartModel hκ gκ _ i
    ((hc i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm))⟩

/-- **The chart model is bounded below when `E` is.**  If `φ^*E ≅ ε^*(P~)` and `E ∈ D^{≥ a}`,
then `P ∈ D^{≥ a}(A)`: `φ^*` is exact and `ε^*((-)~)` reflects vanishing of cohomology. -/
theorem isGE_Q_of_isGE_of_etaleModulePullback_iso
    (eP : letI := etaleModulePullback_additive.{u, u} B S hS φ hφ
      letI := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
      letI := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
      (etaleModulePullback.{u, u} B S hS φ hφ).mapDerivedCategory.obj E ≅
        (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
          ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
            (Iso.refl ((BigFppfOver.toScheme B S hS).obj
              (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)))
    (a : ℤ) (hE : E.IsGE a) : (DerivedCategory.Q.obj P).IsGE a := by
  let := etaleModulePullback_additive.{u, u} B S hS φ hφ
  let := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
  let := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
  refine (DerivedCategory.isGE_iff _ a).2 fun i hi => ?_
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors _ i).app P)
  refine isZero_homology_of_isZero_homology_chartModel hA g P i ?_
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso eP.symm)
  refine IsZero.of_iso ?_ ((StacksDraft.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (etaleModulePullback.{u, u} B S hS φ hφ) i).app E)
  exact (etaleModulePullback.{u, u} B S hS φ hφ).map_isZero
    ((DerivedCategory.isGE_iff E a).1 hE i hi)

end Chart

/-- **Stacks 068W on a quasi-compact algebraic space, pointwise form.**  A pseudo-coherent,
bounded below `E ∈ D(𝒪_Y)` on a quasi-compact algebraic space `Y`, whose derived fibre `Ly^*E` at
each field-valued point `y` vanishes below a degree depending on `y`, is perfect. -/
theorem isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint
    (Y : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS Y.1)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
    (hE : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherent E) (a : ℤ) (hEa : E.IsGE a)
    (h : ∀ p : FieldValuedPoint B S hS Y.1, ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((smallEtaleDerivedModulePullback B S hS p.toSpace).obj E))) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect E := by
  obtain ⟨A, _, hA, g, φ, hφ, hφs⟩ := exists_specFppfOver_surjective_etale_chart B S hS Y hqc
  let := etaleModulePullback_additive.{u, u} B S hS φ hφ
  let := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
  let := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_isBoundedAboveFiniteFree_etaleModulePullback_iso B S hS hA g φ hφ
    E hE
  have hK : StacksDraft.PseudoCoherence.IsPseudoCoherent (DerivedCategory.Q.obj P) :=
    ⟨P, hP, ⟨Iso.refl _⟩⟩
  have hge : (DerivedCategory.Q.obj P).IsGE a :=
    isGE_Q_of_isGE_of_etaleModulePullback_iso hA g φ hφ E P eP a hEa
  have hvan : ∀ q : PrimeSpectrum A, ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} q.asIdeal.ResidueField) i).obj
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap A q.asIdeal.ResidueField)).functor.obj (DerivedCategory.Q.obj P))) := by
    intro q
    obtain ⟨c, hc⟩ :=
      exists_isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint hA g φ hφ E P
        hP eP h q
    exact ⟨c, fun i hi =>
      (StacksDraft.Perfect.fibreCohomologyVanishes_iff_isZero_homology.{u, u} q.asIdeal _ hK
        i).1 ⟨P, hP, ⟨Iso.refl _⟩, hc i hi⟩⟩
  open StacksDraft.Perfect in
  have h068W := isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria.{u, u}
    (DerivedCategory.Q.obj P) hK
  have hperf : StacksDraft.Perfect.IsPerfect (DerivedCategory.Q.obj P) :=
    (h068W.2.2.2.2 ⟨a, hge⟩).2 (h068W.2.2.1.2 hvan)
  obtain ⟨C, c, d, hc, hd, hfin, hproj, ⟨eC⟩⟩ := hperf
  have hCb : {i : ℤ | ¬ IsZero (C.X i)}.Finite :=
    (Set.finite_Icc c d).subset fun i hi =>
      ⟨not_lt.1 fun hlt => hi (C.isZero_of_isStrictlyGE c i (by lia)),
        not_lt.1 fun hlt => hi (C.isZero_of_isStrictlyLE d i (by lia))⟩
  obtain ⟨K, hK', ⟨e'⟩⟩ :=
    isPerfect_representedDerivedAssociatedModule_Q_tilde B S hS hA g.hom C hCb hfin hproj
  have := AlgebraicGeometry.tilde.preservesFiniteLimits (CommRingCat.of A)
  have : PreservesFiniteColimits (tilde.functor (CommRingCat.of A)) :=
    Stacks.AffineTilde.preservesFiniteColimits_tildeFunctor (CommRingCat.of A)
  let T := tilde.functor (CommRingCat.of A)
  let eQ : DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) ≅
      DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
    (T.mapDerivedCategoryFactors.app C).symm ≪≫ T.mapDerivedCategory.mapIso eC.symm ≪≫
      T.mapDerivedCategoryFactors.app P
  let e : (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
      (DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)) ≅
      (etaleModulePullback.{u, u} B S hS φ hφ).mapDerivedCategory.obj E :=
    (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).mapIso
      (eQ ≪≫ (chartModelTildeIso B S hS hA g P).symm) ≪≫ eP.symm
  refine isPerfect_of_isPerfect_etaleModulePullback B S hS (ι := PUnit.{1}) (fun _ => φ)
    (fun _ => hφ) (fun x => ⟨⟨⟩, hφs x⟩) E fun _ => ⟨K, hK', ⟨e' ≪≫ e⟩⟩

end RelativeFM.SpacesVerified
