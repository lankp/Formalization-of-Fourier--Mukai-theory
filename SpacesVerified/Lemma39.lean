/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.PerfectLocality
import SpacesVerified.Perfectness
import SpacesVerified.Supported
import SpacesVerified.PointsSupport
import StacksFrontier.Algebra.Homology.PseudoCoherentNakayama
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.AffinePseudoCoherentSections
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
import StacksFrontier.Homology.PseudoCoherent.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.Sober
import StacksFrontier.AlgebraicGeometry.Spaces.FlatDimensionStagePresentation
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeDimensionFunction
import StacksFrontier.AlgebraicGeometry.Spaces.SpectralPoints
import StacksFrontier.Homology.Perfect.BaseChange
import StacksFrontier.Homology.Perfect.Local
import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp

/-!
# GL26 Lemma 3.9 over algebraic spaces, and the closed-point variants of Proposition 3.12

Guisado Villalgordo–Lank (GL26), §3:

* **Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`): for `X` quasi-compact
  quasi-separated, `p ∈ |X|` and `E ∈ D^b_qc(X)` pseudo-coherent, `Li^*E ∈ D^b_coh(k)` for
  some representative `i` of `p` iff `Lt^*E ∈ D^b_coh(L)` for every representative `t` of every
  generalization of `p` (`exists_dbCoh_pull_iff_forall_generalization`, by GL26's own argument,
  steps 1–7 in its
  docstring);
* **Proposition 3.12** (`prop:perfectness`), the closed-point variants ⇒ (1)
  (`prop:perfectness4_some_closed`, `prop:perfectness4_any_closed` ⇒ `prop:perfectness1`):
  `perf_of_fibreBoundedSomeClosed`, `perf_of_fibreBoundedClosed`,
  through GL26 Remark 3.11 (`rmk:topological_fact_for_stacks`, `exists_isClosedPt_mem_closure`);
* non-vacuity: `exists_dbCoh_pull_iff_forall_generalization_nonVacuity`.

The algebra of steps 4–6 (Stacks 068W at a prime, base change of perfect complexes) is in the
section `Algebra`; the comparison of derived fibres with the derived sections of an affine chart
is `PointsSupport.isZero_pull_chartRepresentative_iff`, read degree by degree
(`isZero_homology_pull_chartRepresentative_iff`).  Every input is an AxiomMath theorem or proved
in `Spaces`/`SpacesVerified`.

## Main results

* `isZero_extendScalars_iff_of_bijective`: Extension of scalars along a bijective ring map reflects
  zero modules.
* `isZero_homology_of_flat`: The cohomology of a derived extension of scalars along a flat map
  vanishes where the cohomology of the object …
* `isZero_homology_comp_ringEquiv`: Cohomology across a ring isomorphism..
* `isBounded_of_isPerfect`: A perfect object of `D(R)` is cohomologically bounded.
* `isPerfect_localization_of_fibre`: Stacks 068W at a prime (GL26 Lemma 3.9, step 4).
* `isBounded_of_iso`: `IsBounded` is invariant under isomorphism.
* `isBounded_fibre_of_isPerfect_localization`: GL26 Lemma 3.9, steps 5 and 6, on rings..
* `isZero_homology_pull_chartRepresentative_iff`: The cohomology of the derived fibre at the residue
  field point..
* `isPseudoCoherent_chartSections`: `RΓ(U, u^*E)` is pseudo-coherent when `E` is (AxiomMath's …
* `isZero_homology_chartSections`: `Hⁿ(RΓ(U, u^*E)) = 0` where `Hⁿ(E) = 0`.
* `exists_chart_generalization`: GL26 Lemma 3.9, step 2 (Stacks 03JX, 03K2).
* `exists_dbCoh_pull_iff_forall_generalization`: Lemma 3.9
  (`lem:pullback_is_perfect_iff_closed_pt`).
* `compactSpace_pts`: `|X|` is compact for `X` quasi-compact: it is the image of `|U|` for an affine
  étale presentation `U ⟶ X` …
* `exists_isClosedPt_mem_closure`: GL26 Remark 3.11 (`rmk:topological_fact_for_stacks`).
* `perf_of_fibreBoundedSomeClosed`: Proposition 3.12, closed-point variant ⇒ (1)
  (`prop:perfectness4_some_closed` ⇒ `prop:perfectness1`).
* `perf_of_fibreBoundedClosed`: Proposition 3.12, the other closed-point variant ⇒ (1)
  (`prop:perfectness4_any_closed` ⇒ `prop:perfectness1`).
* `exists_dbCoh_pull_iff_forall_generalization_nonVacuity`: Non-vacuity of Lemma 3.9
  (`lem:pullback_is_perfect_iff_closed_pt`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.Lemma39

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-! ### Algebra -/

section Algebra

open CochainComplex.DerivedExtensionScalars

variable {R : Type u} [CommRing R]

/-- Extension of scalars along a bijective ring map reflects zero modules. -/
theorem isZero_extendScalars_iff_of_bijective {T : Type u} [CommRing T] (f : R →+* T)
    (hf : Function.Bijective f) (M : ModuleCat.{u} R) :
    IsZero ((ModuleCat.extendScalars.{u, u, u} f).obj M) ↔ IsZero M := by
  let _ := f.toAlgebra
  have : Module.FaithfullyFlat R T := RingHom.FaithfullyFlat.of_bijective hf
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R T

/-- The cohomology of a derived extension of scalars along a flat map vanishes where the
cohomology of the object does. -/
theorem isZero_homology_of_flat {T : Type u} [CommRing T] (f : R →+* T) (hf : f.Flat)
    (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) n).obj
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K)) :=
  ((ModuleCat.extendScalars.{u, u, u} f).map_isZero h).of_iso
    ((RingTheory.TorIndependence.flatDerivedHomologyIso f hf n).app K)

/-- **Cohomology across a ring isomorphism.**  For `e` a ring isomorphism,
`Hⁿ(K ⊗ᴸ_R k') = 0` along `e ∘ a` iff `Hⁿ(K ⊗ᴸ_R k) = 0` along `a`. -/
theorem isZero_homology_comp_ringEquiv {k k' : Type u} [CommRing k] [CommRing k']
    (a : R →+* k) (e : k ≃+* k') (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k') n).obj
        ((totalDerivedExtensionScalars.{u, u, u} (e.toRingHom.comp a)).functor.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) n).obj
        ((totalDerivedExtensionScalars.{u, u, u} a).functor.obj K)) := by
  let N := (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K
  have e₁ := (DerivedCategory.homologyFunctor (ModuleCat.{u} k') n).mapIso
    ((totalDerivedExtensionScalarsComp.{u, u} a e.toRingHom).app K).symm
  have e₂ := (RingTheory.TorIndependence.flatDerivedHomologyIso e.toRingHom
    (RingHom.Flat.of_bijective e.bijective) n).app N
  exact e₁.isZero_iff.trans (e₂.isZero_iff.trans
    (isZero_extendScalars_iff_of_bijective _ e.bijective _))

/-- A perfect object of `D(R)` is cohomologically bounded. -/
theorem isBounded_of_isPerfect {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : StacksDraft.Perfect.IsPerfect K) : DerivedCategoryB.IsBounded K := by
  obtain ⟨P, a, b, ha, hb, -, -, ⟨e⟩⟩ := hK
  have hge : (DerivedCategory.Q.obj P).IsGE a := inferInstance
  have hle : (DerivedCategory.Q.obj P).IsLE b := inferInstance
  exact ⟨⟨a, fun n hn => (DerivedCategory.isZero_of_isGE _ a n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e)⟩,
    ⟨b, fun n hn => (DerivedCategory.isZero_of_isLE _ b n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e)⟩⟩

/-- **Stacks 068W at a prime** (GL26 Lemma 3.9, step 4): for `K ∈ D(R)` pseudo-coherent and
bounded below, if the derived fibre `K ⊗ᴸ_R κ(𝔮)` has no cohomology in low degrees, the stalk
`K ⊗ᴸ_R R_𝔮` is perfect.  This is AxiomMath's
`StacksDraft.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria`
for the local ring `R_𝔮`, whose maximal ideal is the only one; its fibre there is the fibre of
`K` at `𝔮`, along the flat map `κ(𝔮) ⟶ κ(𝔪)`. -/
theorem isPerfect_localization_of_fibre (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) (q : Ideal R) [q.IsPrime]
    (hge : ∃ b : ℤ, ∀ n : ℤ, n < b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K))
    (h : ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} q.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R q.ResidueField)).functor.obj K))) :
    StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (Localization.AtPrime q))).functor.obj K) := by
  classical
  let Rq := Localization.AtPrime q
  let Kq := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R Rq)).functor.obj K
  have hKq : StacksDraft.PseudoCoherence.IsPseudoCoherent Kq :=
    StacksDraft.PseudoCoherence.isPseudoCoherent_totalDerivedExtensionScalars_obj
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap R Rq)) hK
  have hflat : (algebraMap R Rq).Flat :=
    RingHom.flat_algebraMap_iff.2 (IsLocalization.flat Rq q.primeCompl)
  obtain ⟨b, hb⟩ := hge
  have hKqge : ∃ c : ℤ, Kq.IsGE c := ⟨b, (DerivedCategory.isGE_iff Kq b).2 fun i hi =>
    isZero_homology_of_flat _ hflat K i (hb i hi)⟩
  obtain ⟨a, ha⟩ := h
  have hmax : ∀ m : MaximalSpectrum Rq, ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} m.asIdeal.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap Rq m.asIdeal.ResidueField)).functor.obj
          Kq)) := by
    intro m
    refine ⟨a, fun i hi => ?_⟩
    have hmprime : m.asIdeal.IsPrime := m.isMaximal.isPrime
    have hpq : q = m.asIdeal.comap (algebraMap R Rq) := by
      rw [IsLocalRing.eq_maximalIdeal m.isMaximal]
      simpa [Rq] using (Localization.AtPrime.under_maximalIdeal (I := q)).symm
    let l : q.ResidueField →+* m.asIdeal.ResidueField :=
      Ideal.ResidueField.map q m.asIdeal (algebraMap R Rq) hpq
    let g : Rq →+* m.asIdeal.ResidueField := algebraMap Rq m.asIdeal.ResidueField
    have hcomp : g.comp (algebraMap R Rq) = l.comp (algebraMap R q.ResidueField) := by
      ext x
      simp [l, g, Ideal.ResidueField.map_algebraMap]
    have hl : l.Flat := by
      rw [RingHom.Flat]
      let _ := l.toAlgebra
      infer_instance
    let N := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R q.ResidueField)).functor.obj K
    let e : (totalDerivedExtensionScalars.{u, u, u} g).functor.obj Kq ≅
        (totalDerivedExtensionScalars.{u, u, u} l).functor.obj N :=
      (totalDerivedExtensionScalarsComp.{u, u} (algebraMap R Rq) g).app K ≪≫
        (eqToIso (congrArg (fun φ => (totalDerivedExtensionScalars.{u, u, u} φ).functor)
          hcomp)).app K ≪≫
        ((totalDerivedExtensionScalarsComp.{u, u} (algebraMap R q.ResidueField) l).app K).symm
    exact (isZero_homology_of_flat l hl N i (ha i hi)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e)
  obtain ⟨-, hPM, -, hMF, hbdd⟩ := open StacksDraft.Perfect in
    isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria.{u, u} Kq hKq
  exact (hbdd hKqge).2 (hPM.2 (hMF.2 hmax))

/-- `IsBounded` is invariant under isomorphism. -/
theorem isBounded_of_iso {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K L : DerivedCategory A} (e : K ≅ L) (h : DerivedCategoryB.IsBounded K) :
    DerivedCategoryB.IsBounded L :=
  ⟨⟨h.1.choose, fun n hn => (h.1.choose_spec n hn).of_iso
      ((DerivedCategory.homologyFunctor A n).mapIso e.symm)⟩,
    ⟨h.2.choose, fun n hn => (h.2.choose_spec n hn).of_iso
      ((DerivedCategory.homologyFunctor A n).mapIso e.symm)⟩⟩

/-- **GL26 Lemma 3.9, steps 5 and 6, on rings.**  If `K ⊗ᴸ_R R_𝔲` is perfect and `𝔳 ⊆ 𝔲`, then
`K ⊗ᴸ_R R_𝔳 = (K ⊗ᴸ_R R_𝔲) ⊗ᴸ_{R_𝔲} R_𝔳` is perfect (step 5, `σ : Spec R_𝔳 ⟶ Spec R_𝔲`), so is
its fibre `K ⊗ᴸ_R κ(𝔳)` (step 6), and that fibre is bounded. -/
theorem isBounded_fibre_of_isPerfect_localization (K : DerivedCategory (ModuleCat.{u} R))
    (pu pv : Ideal R) [pu.IsPrime] [pv.IsPrime] (hle : pv ≤ pu)
    (hu : StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (Localization.AtPrime pu))).functor.obj K)) :
    DerivedCategoryB.IsBounded ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R pv.ResidueField)).functor.obj K) := by
  let Ru := Localization.AtPrime pu
  let Rv := Localization.AtPrime pv
  have hc : pu.primeCompl ≤ pv.primeCompl.comap (RingHom.id R) := fun x hx hxv => hx (hle hxv)
  let σ : Ru →+* Rv := IsLocalization.map Rv (RingHom.id R) hc
  have hσ : σ.comp (algebraMap R Ru) = algebraMap R Rv := IsLocalization.map_comp hc
  let Ku := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R Ru)).functor.obj K
  -- step 5: `K ⊗ᴸ R_𝔳` is perfect
  have hv : StacksDraft.Perfect.IsPerfect
      ((totalDerivedExtensionScalars.{u, u, u} σ).functor.obj Ku) :=
    StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u, u, u} σ Ku hu
  -- step 6: its fibre at `𝔳` is perfect, hence bounded
  let τ := algebraMap Rv pv.ResidueField
  have hκ : StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u, u, u} τ).functor.obj
      ((totalDerivedExtensionScalars.{u, u, u} σ).functor.obj Ku)) :=
    StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u, u, u} τ _ hv
  have hring : τ.comp (σ.comp (algebraMap R Ru)) = algebraMap R pv.ResidueField := by
    rw [hσ]
    exact (IsScalarTower.algebraMap_eq R Rv pv.ResidueField).symm
  let e : (totalDerivedExtensionScalars.{u, u, u} τ).functor.obj
        ((totalDerivedExtensionScalars.{u, u, u} σ).functor.obj Ku) ≅
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap R pv.ResidueField)).functor.obj K :=
    (totalDerivedExtensionScalars.{u, u, u} τ).functor.mapIso
        ((totalDerivedExtensionScalarsComp.{u, u} (algebraMap R Ru) σ).app K) ≪≫
      (totalDerivedExtensionScalarsComp.{u, u} (σ.comp (algebraMap R Ru)) τ).app K ≪≫
      (eqToIso (congrArg (fun φ => (totalDerivedExtensionScalars.{u, u, u} φ).functor)
        hring)).app K
  exact isBounded_of_iso e (isBounded_of_isPerfect hκ)

end Algebra

/-! ### The derived fibre at the residue field point, degree by degree -/

section Fibre

open CochainComplex.DerivedExtensionScalars RelativeFM.SpacesVerified.PointsSupport

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]
  (z : chartScheme U)

/-- **The cohomology of the derived fibre at the residue field point.**  For `E ∈ D_qc(X)`, an
affine chart `U` and `z ∈ U` with prime `𝔮`, `Hⁿ(Lx^*E) = 0` at the residue field point
`x : Spec κ(𝔮) ⟶ U ⟶ X` iff `Hⁿ(RΓ(U, u^*E) ⊗ᴸ_R κ(𝔮)) = 0` (the chain of
`PointsSupport.isZero_pull_chartRepresentative_iff`, read in degree `n`). -/
theorem isZero_homology_pull_chartRepresentative_iff (E : Spaces.D B S hS X)
    (hE : Spaces.Dqc X E) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((Spaces.pull (chartRepresentative U z).hom).obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (chartResidueField U z)) n).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))).functor.obj
            (chartSections U E))) := by
  have hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    ‹IsAffine (chartScheme U)›
  let r := chartResiduePoint U z
  have hκ : IsAffine ((BigFppfOver.toScheme B S hS).obj (Opposite.unop (Opposite.op
      (Over.mk (⟨r.toBase⟩ : B.obj r.contained ⟶ B.obj hS))))) :=
    inferInstanceAs (IsAffine (Spec (.of (chartResidueField U z))))
  let j := representedSpaceMap B S hS r.value
  let ι := representedChartToSpace X U
  have hι := isEtale_representedChartToSpace X U
  let F := (etaleModulePullback.{u, u} B S hS ι hι).mapDerivedCategory.obj E
  let e₁ : (Spaces.pull ι).obj E ≅ F := (smallEtaleDerivedModulePullbackIsoEtale B S hS ι hι).app E
  have hF : QcohDerived B S hS _ F := (QcohDerived B S hS _).prop_of_iso e₁
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS ι E hE)
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS
    ((SmallEtale.toOver B S hS X.1).obj U) F hF
  let e₂ : F ≅ (representedAffineDerivedAssociated B S hS _).obj (chartSections U E) :=
    (asIso ((representedAffineDerivedAdjunction B S hS _).counit.app F)).symm
  let e₃ := (representedAffineDerivedBaseChangeIso B S hS r.value).app (chartSections U E)
  let e : (Spaces.pull (j ≫ ι)).obj E ≅ _ :=
    ((smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS j ι).app E).symm ≪≫
      (Spaces.pull j).mapIso (e₁ ≪≫ e₂) ≪≫ e₃
  let e' : (Spaces.pull (chartRepresentative U z).hom).obj E ≅ (Spaces.pull (j ≫ ι)).obj E :=
    eqToIso (congrArg (fun f => (Spaces.pull f).obj E) (chartRepresentative_hom U z))
  let N := (representedAffineDerivedExtension B S hS r.value).functor.obj (chartSections U E)
  have e₄ := ((representedAffineAssociated B S hS (Opposite.unop (Opposite.op
      (Over.mk (⟨r.toBase⟩ : B.obj r.contained ⟶ B.obj hS))))).mapDerivedCategoryHomologyIso
        n).app N
  refine (((DerivedCategory.homologyFunctor _ n).mapIso (e' ≪≫ e)).isZero_iff).trans
    ((e₄.isZero_iff).trans ((isZero_representedAffineAssociated_obj_iff B S hS _ _).trans ?_))
  have hψ : (representedAffineCommRingCatHom B S hS r.value).hom =
      ((Scheme.ΓSpecIso (.of (chartResidueField U
          z))).commRingCatIsoToRingEquiv.symm.toRingHom).comp
        (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z)) :=
    congrArg CommRingCat.Hom.hom (chartResidueMap_appTop U z)
  exact (congrArg (fun φ => IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj (chartSections U E))))
          hψ).to_iff.trans
    (isZero_homology_comp_ringEquiv _ _ _ n)

/-- `RΓ(U, u^*E)` is pseudo-coherent when `E` is (AxiomMath's
`isPseudoCoherentFrom_smallEtaleDerivedModulePullback_general`, Stacks 08H4, and
`isPseudoCoherentFrom_representedAffineDerivedSections_obj`). -/
theorem isPseudoCoherent_chartSections (E : Spaces.D B S hS X) (hE : Spaces.Dqc X E)
    (hpc : Spaces.IsPseudoCoherent X E) :
    StacksDraft.PseudoCoherence.IsPseudoCoherent (chartSections U E) := by
  have hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    ‹IsAffine (chartScheme U)›
  let ι := representedChartToSpace X U
  have hι := isEtale_representedChartToSpace X U
  let e₁ : (Spaces.pull ι).obj E ≅ _ := (smallEtaleDerivedModulePullbackIsoEtale B S hS ι hι).app E
  have hLq := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS ι E hE
  have h' : StacksDraft.PseudoCoherence.IsPseudoCoherent
      ((representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj U)).obj
        ((Spaces.pull ι).obj E)) := by
    rw [StacksDraft.PseudoCoherence.pseudoCoherent_iff_all]
    intro m
    obtain ⟨L, hL, eL⟩ := hpc
    exact isPseudoCoherentFrom_representedAffineDerivedSections_obj B S hS _ _ hLq m
      (isPseudoCoherentFrom_smallEtaleDerivedModulePullback_general ι E m ⟨L, hL m, eL⟩)
  obtain ⟨P, hP, ⟨eP⟩⟩ := h'
  exact ⟨P, hP, ⟨eP ≪≫ (representedAffineDerivedSections B S hS _).mapIso e₁⟩⟩

/-- `Hⁿ(RΓ(U, u^*E)) = 0` where `Hⁿ(E) = 0`. -/
theorem isZero_homology_chartSections (E : Spaces.D B S hS X) (hE : Spaces.Dqc X E) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(chartScheme U, ⊤)) n).obj
      (chartSections U E)) :=
  (sectionsHomologyIso X U ‹IsAffine (chartScheme U)› E hE n).isZero_iff.2
    ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op U)).map_isZero h)

end Fibre

/-! ### Specializations on an étale chart -/

section Specialize

open RelativeFM.SpacesVerified.PointsSupport

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]

/-- **GL26 Lemma 3.9, step 2** (Stacks 03JX, 03K2): on a quasi-separated `X`, if `q ⤳ p` and `z` is
a point of an affine étale chart `U` over `p`, there is a point `z'` of `U` over `q` whose prime
is contained in that of `z` (`z'` is a generalization of `z`).  AxiomMath's
`generalizingMap_pointsMap_of_isDecentSpace` (a quasi-separated space is decent,
`isDecentSpace_of_isAbsolutelyQuasiSeparated`, Stacks 03I7). -/
theorem exists_chart_generalization (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (z : chartScheme U)
    (q : Spaces.Statements.Pts X)
    (hq : q ⤳ pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
      ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z)) :
    ∃ z' : chartScheme U,
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
        ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z') = q ∧
      chartPrime U z' ≤ chartPrime U z := by
  let T := (SmallEtale.toOver B S hS X.1).obj U
  have hdec := isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hXqs
  have hg := generalizingMap_pointsMap_of_isDecentSpace B S hS X.1 X.2 hdec T U.obj.hom U.property
  obtain ⟨w', hw', hgw'⟩ := hg hq
  refine ⟨pointsEquivScheme B S hS T w', by rw [Equiv.symm_apply_apply]; exact hgw', ?_⟩
  have h1 : pointsEquivScheme B S hS T w' ⤳ z := by
    have := hw'.map (schemePointsHomeomorph B S hS T).continuous
    change pointsEquivScheme B S hS T w' ⤳
      pointsEquivScheme B S hS T ((pointsEquivScheme B S hS T).symm z) at this
    rwa [Equiv.apply_symm_apply] at this
  have h2 := h1.map (chartScheme U).isoSpec.hom.continuous
  exact (PrimeSpectrum.le_iff_specializes _ _).2 h2

end Specialize

/-! ### Lemma 3.9 -/

section Main

open CochainComplex.DerivedExtensionScalars RelativeFM.SpacesVerified.PointsSupport
  RelativeFM.Spaces RelativeFM.Spaces.Statements ZeroObject

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`), unconditional, as stated: let `X` be
a quasi-compact quasi-separated algebraic space, `p ∈ |X|` and `E ∈ D^b_qc(X)` pseudo-coherent.
Then the following are equivalent:
1. `Li^*E ∈ D^b_coh(k)` for some representative `i : Spec k ⟶ X` of `p`;
2. `Lt^*E ∈ D^b_coh(L)` for every representative `t : Spec L ⟶ X` of every generalization `q`
   of `p` (`p ∈ closure {q}`).

Proof (GL26's, steps 1–7):
1. an étale presentation `s : U = Spec R ⟶ X` (AxiomMath's
   `exists_specFppfOver_surjective_etale_chart`, `X` quasi-compact) and `u ∈ U` over `p`;
2. `v ∈ U` over `q` with `v` a generalization of `u` (`exists_chart_generalization`, Stacks
   03JX, 03K2, `X` decent);
3. by Lemma 3.8, `Lx_u^*E ∈ D^b_coh(κ(u))` at the residue field point `x_u` of `u` (GL26's
   `s ∘ s_u ∘ i_u`, which is the canonical `Spec κ(u) ⟶ U ⟶ X`), so the fibre
   `K ⊗ᴸ_R κ(u)` of `K = RΓ(U, s^*E)` is bounded (`isZero_homology_pull_chartRepresentative_iff`);
4. `K ⊗ᴸ_R R_u = L(s ∘ s_u)^*E` on `Spec 𝒪_{U,u}` is perfect (Stacks 068W:
   `isPerfect_localization_of_fibre`; `K` is pseudo-coherent and bounded below);
5. so is `K ⊗ᴸ_R R_v`, the pullback along `σ : Spec 𝒪_{U,v} ⟶ Spec 𝒪_{U,u}`;
6. so its fibre `K ⊗ᴸ_R κ(v)`, i.e. `Lx_v^*E` at the residue field point of `v`, is perfect,
   hence bounded (`isBounded_fibre_of_isPerfect_localization`), and `Lx_v^*E ∈ D^b_coh(κ(v))`;
7. `x_v` represents `q`, so Lemma 3.8 gives (2) for every representative of `q`.

Steps 4–6 are carried out on the rings `R → R_u → R_v → κ(v)` of the chart rather than on the
spaces `Spec 𝒪_{U,u}`, `Spec 𝒪_{U,v}`, `Spec κ(v)`; they are the same derived base changes. -/
@[paper GL26 "lem:pullback_is_perfect_iff_closed_pt"]
theorem exists_dbCoh_pull_iff_forall_generalization (hZ : B.Contains (⊤_ Scheme.{u})) {X :
    AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (p : Pts X) (E : D B S hS X) (hE : Dbqc X E)
    (hpc : IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ q : Pts X, p ∈ closure ({q} : Set (Pts X)) → ∀ t : Representative X, t.Represents q →
        DbCoh t.space ((pull t.hom).obj E) := by
  constructor
  · intro h1 q hq t ht
    have hEq : Spaces.Dqc X E := hE.2
    -- step 1: an étale presentation by an affine scheme, and `u` over `p`
    obtain ⟨A, _, hA, gA, φ, hφe, hφs⟩ :=
      exists_specFppfOver_surjective_etale_chart B S hS X hXqc
    let U : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk φ.hom, isEtaleChart_of_isEtale B S hS
        φ.hom hφe⟩
    have : IsAffine (chartScheme U) := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
    let T := (SmallEtale.toOver B S hS X.1).obj U
    obtain ⟨w, hw⟩ := hφs p
    let zu := pointsEquivScheme B S hS T w
    have hzu : pointsMap B S hS (yoneda.obj T) U.obj.hom
        ((pointsEquivScheme B S hS T).symm zu) = p := by
      rw [Equiv.symm_apply_apply]
      exact hw
    -- step 2: `v` over `q`, a generalization of `u`
    have hsp : q ⤳ pointsMap B S hS (yoneda.obj T) U.obj.hom
        ((pointsEquivScheme B S hS T).symm zu) := by
      rw [hzu]
      exact specializes_iff_mem_closure.2 hq
    obtain ⟨zv, hzv, hle⟩ := exists_chart_generalization U hZ hXqs zu q hsp
    -- step 3: Lemma 3.8 at `u`; the fibre of `K` at `u` is bounded
    have hxu : DbCoh _ ((pull (chartRepresentative U zu).hom).obj E) :=
      (exists_dbCoh_pull_iff_forall_dbCoh_pull_unconditional p E hpc).1 h1 _ (by
        rw [← hzu]
        exact chartRepresentative_represents U zu)
    let K := chartSections U E
    have hbu : ∃ a : ℤ, ∀ i : ℤ, i < a →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (chartResidueField U zu)) i).obj
          ((totalDerivedExtensionScalars.{u, u, u}
            (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U zu))).functor.obj K)) := by
      obtain ⟨a, ha⟩ := hxu.1.1.1
      exact ⟨a, fun i hi => (isZero_homology_pull_chartRepresentative_iff U zu E hEq i).1
        (ha i hi)⟩
    -- step 4: `K ⊗ᴸ R_u` is perfect (068W)
    have hKge : ∃ b : ℤ, ∀ n : ℤ, n < b →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(chartScheme U, ⊤)) n).obj K) := by
      obtain ⟨b, hb⟩ := hE.1.1
      exact ⟨b, fun n hn => isZero_homology_chartSections U E hEq n (hb n hn)⟩
    have hperf := isPerfect_localization_of_fibre K (isPseudoCoherent_chartSections U E hEq hpc)
      (chartPrime U zu) hKge hbu
    -- steps 5 and 6: the fibre of `K` at `v` is bounded
    have hbv := isBounded_fibre_of_isPerfect_localization K (chartPrime U zu) (chartPrime U zv)
      hle hperf
    have hxv : DerivedCategoryB.IsBounded ((pull (chartRepresentative U zv).hom).obj E) :=
      ⟨⟨hbv.1.choose, fun n hn => (isZero_homology_pull_chartRepresentative_iff U zv E hEq n).2
          (hbv.1.choose_spec n hn)⟩,
        ⟨hbv.2.choose, fun n hn => (isZero_homology_pull_chartRepresentative_iff U zv E hEq n).2
          (hbv.2.choose_spec n hn)⟩⟩
    have hdv : DbCoh _ ((pull (chartRepresentative U zv).hom).obj E) :=
      (PerfectLocality.dbCoh_pull_iff_isBounded (tag08F4 B S hS) (pseudoCoherentPullback B S hS)
        (tag08JL B S hS) _ E hpc).2 hxv
    -- step 7: Lemma 3.8 at `q`
    exact (exists_dbCoh_pull_iff_forall_dbCoh_pull_unconditional q E hpc).1 ⟨_, by
      rw [← hzv]
      exact chartRepresentative_represents U zv, hdv⟩ t ht
  · intro h
    obtain ⟨i, hi⟩ := Points.exists_represents p
    exact ⟨i, hi, h p (subset_closure rfl) i hi⟩

/-- `|X|` is compact for `X` quasi-compact: it is the image of `|U|` for an affine étale
presentation `U ⟶ X` (AxiomMath's `exists_specFppfOver_surjective_etale_chart`,
`continuous_pointsMap`). -/
theorem compactSpace_pts {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1) :
    CompactSpace (Pts X) := by
  obtain ⟨A, _, hA, gA, φ, -, hφs⟩ := exists_specFppfOver_surjective_etale_chart B S hS X hXqc
  let T := specFppfOver B S hS hA gA
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj T) :=
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of A)))
  have : CompactSpace (points B S hS (yoneda.obj T)) :=
    (schemePointsHomeomorph B S hS T).symm.compactSpace
  exact hφs.compactSpace (continuous_pointsMap B S hS φ.hom)

/-- **GL26 Remark 3.11** (`rmk:topological_fact_for_stacks`): on a quasi-compact quasi-separated
`X`, every point is a generalization of a closed point (Stacks 03I7, 03K3, 005E: AxiomMath's
`isDecentSpace_of_isAbsolutelyQuasiSeparated`, `t0Space_points_of_isDecentSpace`, and Mathlib's
`IsClosed.exists_closed_singleton`). -/
theorem exists_isClosedPt_mem_closure (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (q : Pts X) : ∃ p : Pts X, IsClosedPt p ∧ p ∈ closure ({q} : Set (Pts X)) := by
  have := compactSpace_pts hXqc
  have : T0Space (Pts X) := t0Space_points_of_isDecentSpace B S hS X.2
    (isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hXqs)
  obtain ⟨p, hp, hcl⟩ := isClosed_closure.exists_closed_singleton
    (⟨q, subset_closure rfl⟩ : (closure ({q} : Set (Pts X))).Nonempty)
  exact ⟨p, hcl, hp⟩

/-- **Proposition 3.12, closed-point variant ⇒ (1)** (`prop:perfectness4_some_closed` ⇒
`prop:perfectness1`), unconditional: for `X` quasi-compact quasi-separated and `E ∈ D^b_qc(X)`
pseudo-coherent, if every closed point has a representative `i` with `Li^*E ∈ D^b_qc(Spec k)`,
then `E` is perfect.  Every point `q` is a generalization of a closed point `p`
(`exists_isClosedPt_mem_closure`), so Lemma 3.9 at `p` bounds the derived fibres at `q`, and
(4) ⇒ (1) concludes (`perf_of_fibreBounded`). -/
theorem perf_of_fibreBoundedSomeClosed (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : IsPseudoCoherent X E) (h : Perfectness.FibreBoundedSomeClosed X E) : Spaces.Perf X E :=
        by
  refine perf_of_fibreBounded hXqc hE hpc fun x => ?_
  obtain ⟨p, hp, hpq⟩ := exists_isClosedPt_mem_closure hZ hXqc hXqs x.point
  obtain ⟨i, hi, hib⟩ := h p hp
  have hic : DbCoh i.space ((pull i.hom).obj E) := ⟨hib, pseudoCoherentPullback B S hS i.hom E hpc⟩
  exact ((exists_dbCoh_pull_iff_forall_generalization hZ hXqc hXqs p E hE hpc).1 ⟨i, hi, hic⟩
      x.point hpq x
    rfl).1

/-- **Proposition 3.12, the other closed-point variant ⇒ (1)** (`prop:perfectness4_any_closed` ⇒
`prop:perfectness1`), unconditional: if every representative of every closed point has a bounded
derived fibre, `E` is perfect (via `fibreBoundedSomeClosed_of_fibreBoundedClosed`). -/
theorem perf_of_fibreBoundedClosed (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : IsPseudoCoherent X E) (h : Perfectness.FibreBoundedClosed X E) : Spaces.Perf X E :=
  perf_of_fibreBoundedSomeClosed hZ hXqc hXqs hE hpc
    (Perfectness.fibreBoundedSomeClosed_of_fibreBoundedClosed h)

/-- **Non-vacuity of Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`) and of the closed-point
variants of Proposition 3.12: a represented affine space `X = h_{T₀}` with a point `z` is
quasi-compact and quasi-separated, has a closed point `p` (a specialization of `z`,
`exists_isClosedPt_mem_closure`), and `E = 0` is in `D^b_qc(X)` and pseudo-coherent.  So all
hypotheses of `exists_dbCoh_pull_iff_forall_generalization`, `perf_of_fibreBoundedSomeClosed` and
`perf_of_fibreBoundedClosed` hold (e.g. for `T₀ = Spec k`, a field in the site). -/
theorem exists_dbCoh_pull_iff_forall_generalization_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (z : (BigFppfOver.toScheme B S hS).obj T₀) :
    IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (Supported.representedSpace T₀).1 ∧
      (∃ p : Pts (Supported.representedSpace T₀), IsClosedPt p) ∧
      Dbqc (Supported.representedSpace T₀) (0 : D B S hS (Supported.representedSpace T₀)) ∧
      IsPseudoCoherent (Supported.representedSpace T₀)
        (0 : D B S hS (Supported.representedSpace T₀)) := by
  obtain ⟨hqc, hqs, -, -⟩ :=
    Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS) hZ T₀ hT₀
  obtain ⟨p, hp, -⟩ := exists_isClosedPt_mem_closure hZ hqc hqs
    ((pointsEquivScheme B S hS T₀).symm z)
  exact ⟨hqc, hqs, ⟨p, hp⟩, Dbqc_of_isZero (isZero_zero _), IsPseudoCoherent_of_isZero (isZero_zero
      _)⟩

end Main

end RelativeFM.SpacesVerified.Lemma39
