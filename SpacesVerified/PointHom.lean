/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.PerfectFibres
import StacksFrontier.AlgebraicGeometry.Spaces.FieldFibreDualVanishing

/-!
# Perfectness from `Hom(Ly^*E, 𝒪[m]) = 0` at field-valued points

The AxiomMath-level step of GL26 **Lemma 3.6** (`lem:61`, Proposition 3.12 (6) ⇒ (1)).

**Theorem** (`isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint_hom`).  Let `Y` be
a quasi-compact algebraic space and `E ∈ D(𝒪_Y)` pseudo-coherent and bounded below.  If for every
field-valued point `y : Spec k ⟶ Y` there is `c` with `Hom(Ly^*E, 𝒪_{Spec k}[m]) = 0` for all
`m ≥ c`, then `E` is perfect.

## Main results

* `isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint_hom`: the theorem above.
* `exists_isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint_hom`: on an
  étale chart, the derived fibres of the chart model `P` vanish in low degrees at every prime
  when `Hom(Ly^*E, 𝒪[m])` vanishes for `m ≫ 0` at every field-valued point.
* `exists_single_retract_of_not_isZero_homology_of_field`: over a field, the field in degree `n`
  is a retract of a complex with `Hⁿ ≠ 0`.

## Implementation notes

Proof: on a surjective affine étale chart `h_{Spec A} ⟶ Y`, `E` is modelled by a bounded above
complex `P` of finite free `A`-modules.  At a prime `𝔮` of `A` with residue field `κ`, the
derived fibre of `E` at the point `Spec κ ⟶ Y` is the chart model of `κ ⊗_A P`; if
`Hⁱ(κ ⊗_A P) ≠ 0` then `κ[-i]` is a retract of `κ ⊗_A P` (over a field; a cycle that is not a
boundary and a linear form splitting it, `exists_single_retract_of_not_isZero_homology_of_field`,
the version of AxiomMath's `exists_single_retract_of_not_isZero_homology` in any degree), so
`𝒪[-i]` is a retract of the derived fibre (AxiomMath's `chartModelFunctorSingleIso`), and
`Hom(Ly^*E, 𝒪[-i]) = 0` forces `𝒪 = 0` on the spectrum of a field, which is absurd
(`not_isZero_structureObject_specFppfOver`).  So the derived fibres of `P` vanish in low degrees
at every prime, and Stacks 068W (as in `SpacesVerified/PerfectFibres.lean`) concludes.

Every step is an AxiomMath theorem (commit `f56a316`); no input.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Lemma 3.6 (`lem:61`), Proposition 3.12.
* Stacks Project, Tag 068W.

## Tags

perfect complex, pseudo-coherent, field-valued point, derived fibre, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace RelativeFM.SpacesVerified

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Over a field, the field in degree `n` is a retract of a complex with `Hⁿ ≠ 0`**, in any
degree `n`: a cycle `v ∈ Kⁿ` that is not a boundary spans a copy of `k`, and a linear form killing
the boundaries with value `1` at `v` splits it.  (AxiomMath's
`exists_single_retract_of_not_isZero_homology` is the case `K^{n+1} = 0`.) -/
theorem exists_single_retract_of_not_isZero_homology_of_field {k : Type u} [Field k]
    (K : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) (hH : ¬ IsZero (K.homology n)) :
    ∃ (s : (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) n).obj
        (ModuleCat.of k k) ⟶ K)
      (r : K ⟶ (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) n).obj
        (ModuleCat.of k k)), s ≫ r = 𝟙 _ := by
  classical
  have hne : ¬ K.ExactAt n := fun h => hH ((K.exactAt_iff_isZero_homology n).1 h)
  rw [K.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    at hne
  push Not at hne
  obtain ⟨v, hdv, hv⟩ := hne
  let W := LinearMap.range (K.d (n - 1) n).hom
  have hvW : v ∉ W := fun ⟨w, hw⟩ => hv w hw
  have hv' : (Submodule.Quotient.mk v : K.X n ⧸ W) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (K.X n ⧸ W), f (Submodule.Quotient.mk v) ≠ 0 := by
    by_contra! h
    exact hv' ((Module.forall_dual_apply_eq_zero_iff k _).mp h)
  let ψ : K.X n →ₗ[k] k := (f (Submodule.Quotient.mk v))⁻¹ • (f.comp W.mkQ)
  have hψv : ψ v = 1 := by
    simp [ψ, inv_mul_cancel₀ hf]
  have hψW : ∀ w ∈ W, ψ w = 0 := fun w hw => by
    simp [ψ, (Submodule.Quotient.mk_eq_zero W).2 hw]
  refine ⟨HomologicalComplex.mkHomFromSingle
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k (K.X n) v)) (fun j hj => ?_),
    HomologicalComplex.mkHomToSingle (ModuleCat.ofHom ψ) (fun i hi => ?_), ?_⟩
  · obtain rfl : j = n + 1 := by simpa using hj.symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (K.d n (n + 1)).hom ((1 : k) • v) = 0
    rw [one_smul]
    exact hdv
  · obtain rfl : i = n - 1 := by simp at hi; omega
    ext a
    exact hψW _ ⟨a, rfl⟩
  · refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f,
      HomologicalComplex.mkHomToSingle_f, HomologicalComplex.id_f]
    have h1 : ModuleCat.ofHom (LinearMap.toSpanSingleton k (K.X n) v) ≫ ModuleCat.ofHom ψ =
        𝟙 (ModuleCat.of k k) := by
      ext
      simp [hψv]
    simp only [Category.assoc]
    rw [reassoc_of% h1]
    simp

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}

section Chart

variable {A : Type u} [CommRing A] (hA : B.Contains (Spec (CommRingCat.of A)))
  (g : B.obj hA ⟶ B.obj hS)
  (φ : (schemeSpace (specFppfOver B S hS hA g) : AlgebraicSpaces B S hS) ⟶ Y)
  (hφ : IsEtale B S hS φ.hom) (E : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
  (P : CochainComplex (ModuleCat.{u} A) ℤ)

/-- **The derived fibres of the chart model vanish in low degrees when `Hom(Ly^*E, 𝒪[m])`
does.**  Let `φ : h_{Spec A} ⟶ Y` be étale with `φ^*E ≅ ε^*(P~)` for a bounded above complex `P`
of finite free `A`-modules.  If for every field-valued point `y` of `Y` the groups
`Hom(Ly^*E, 𝒪[m])` vanish for `m ≫ 0`, then at every prime `𝔮` of `A`, `κ(𝔮) ⊗_A P` has no
cohomology in low degrees. -/
theorem exists_isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint_hom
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
    (h : ∀ p : FieldValuedPoint B S hS Y.1, ∃ c : ℤ, ∀ m : ℤ, c ≤ m →
      Subsingleton ((smallEtaleDerivedModulePullback B S hS p.toSpace).obj E ⟶
        (structureObject B S hS (schemeSpace (p.siteObject B S hS Y.1)))⟦m⟧))
    (p : PrimeSpectrum A) :
    ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero (((CochainComplex.extendScalars (algebraMap A p.asIdeal.ResidueField)).obj
        P).homology i) := by
  classical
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
  refine ⟨-c + 1, fun i hi => ?_⟩
  by_contra hne
  let K := (CochainComplex.extendScalars (algebraMap A κ)).obj P
  obtain ⟨s, r', hsr⟩ := exists_single_retract_of_not_isZero_homology_of_field K i hne
  let ι := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} κ) i).app (ModuleCat.of κ κ)
  let s' := ι.hom ≫ DerivedCategory.Q.map s
  let r'' := DerivedCategory.Q.map r' ≫ ι.inv
  have hQsr : DerivedCategory.Q.map s ≫ DerivedCategory.Q.map r' = 𝟙 _ :=
    ((Retract.mk s r' hsr).map DerivedCategory.Q).retract
  have hsr' : s' ≫ r'' = 𝟙 _ := by simp [s', r'', reassoc_of% hQsr]
  let Fk := chartModelFunctor B S hS hκ gκ
  let U := chartModelFunctorSingleIso B S hS hκ gκ i
  have hip := comp_retract_eq_id U.symm e (Fk.map s') (Fk.map r'')
    ((Retract.mk s' r'' hsr').map Fk).retract
  have hsub := hc (-i) (by omega)
  have hEnd := subsingleton_hom_of_retract _ _ hip hsub
  have hEnd' : Subsingleton (structureObject B S hS (schemeSpace (specFppfOver B S hS hκ gκ)) ⟶
      structureObject B S hS (schemeSpace (specFppfOver B S hS hκ gκ))) :=
    ⟨fun f₁ f₂ => (shiftFunctor (derivedModules B S hS (schemeSpace (specFppfOver B S hS hκ gκ)))
      (-i)).map_injective (hEnd.elim _ _)⟩
  exact not_isZero_structureObject_specFppfOver B S hS hκ gκ
    ((IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _))

end Chart

/-- **Perfectness from `Hom(Ly^*E, 𝒪[m]) = 0` at field-valued points.**  A pseudo-coherent,
bounded below `E ∈ D(𝒪_Y)` on a quasi-compact algebraic space `Y` such that, for every
field-valued point `y`, `Hom(Ly^*E, 𝒪[m]) = 0` for all `m` above a bound depending on `y`, is
perfect. -/
theorem isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint_hom
    (Y : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS Y.1)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
    (hE : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherent E) (a : ℤ) (hEa : E.IsGE a)
    (h : ∀ p : FieldValuedPoint B S hS Y.1, ∃ c : ℤ, ∀ m : ℤ, c ≤ m →
      Subsingleton ((smallEtaleDerivedModulePullback B S hS p.toSpace).obj E ⟶
        (structureObject B S hS (schemeSpace (p.siteObject B S hS Y.1)))⟦m⟧)) :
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
      exists_isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint_hom hA g φ hφ E P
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
