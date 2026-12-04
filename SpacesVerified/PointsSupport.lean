/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.Coherence
import SpacesVerified.Conservative
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.QuasiPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartAtPoint
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartDerivedSectionsHomology
import StacksFrontier.AlgebraicGeometry.Spaces.ChartDerivedSectionsComparison
import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestrictionSections
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentStalkLocalProperties
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentStructureSheaf
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeChartSections
import StacksFrontier.AlgebraicGeometry.Spaces.PrimeResidueFieldSite
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPullback
import StacksFrontier.AlgebraicGeometry.Spaces.SupportGeometricStalkCriterion

/-!
# GL26 Lemma 2.9 over algebraic spaces, unconditional

Guisado Villalgordo–Lank (GL26), §2.2, **Lemma 2.9**
(`lem:support_is_cohomological_for_finite_type_cohomology`): for a Noetherian algebraic space `X`
and `E ∈ D_qc(X)` with coherent cohomology sheaves, `Supp(E)` is the set of points `p ∈ |X|` with
`Li^*E ≇ 0` for a representative `i : Spec k ⟶ X` of `p` (independently of the representative).

## Main definitions

* `sectionsHomologyIso`: `Hⁱ(RΓ(U, u^*E)) ≅ Γ(U, Hⁱ(E))` for an affine étale chart `u : U ⟶ X`.
* `chartRepresentative`: the residue field point `Spec κ(𝔮) ⟶ U ⟶ X` of a point of a chart, as
  a representative of a point of `X`.

## Main results

* `supp_eq_derivedFibreSupport_unconditional`
  (`Spaces.Points.SuppEqDerivedFibreSupportStatement B S hS`): the statement as written in GL26
  (`Spaces/Points/Support.lean`);
* `isZero_pull_iff_of_point_eq_unconditional`, `derivedFibreSupport_eq_unconditional`: the
  independence of the representative (`Spaces.Points.isZero_pull_iff_of_point_eq`) with its
  inputs proved;
* `supp_eq_derivedFibreSupport_unconditional_nonVacuity`: `𝒪_X[0]` satisfies the hypotheses on
  every Noetherian `X`.

## Implementation notes

### Proof (GL26's, on an affine étale chart)

Fix `p ∈ |X|` and an affine étale chart `u : U = Spec R ⟶ X` with a point `z` over `p`, of prime
`𝔮 ⊆ R` (AxiomMath's `exists_affine_etale_chart_at_point`).  `R` is Noetherian (`X` is étale
locally Noetherian, Stacks 03E6).  Let `K = RΓ(U, u^*E) ∈ D(R)`.

1. `Hⁱ(K) ≅ Γ(U, Hⁱ(E))` (`sectionsHomologyIso`; AxiomMath's `chartDerivedSectionsComparison`
   and `chartDerivedSectionsHomologyIso`), a finite `R`-module (`fgHomology_chartSections`:
   coherent ⇒ finite type, and AxiomMath's `module_finite_sections_of_isFiniteTypeOnSite`).
2. `p ∈ Supp Hⁱ(E)` iff `𝔮 ∈ Supp_R Γ(U, Hⁱ(E))` (`mem_supportOfSheaf_iff_mem_support_sections`:
   AxiomMath's `supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent` and
   `mem_support_sections_iff_mem_supp_top`).
3. The residue field point `x : Spec κ(𝔮) ⟶ U ⟶ X` (`chartRepresentative`) represents `p`, and
   `Lx^*E ≅ 0` iff `K ⊗ᴸ_R κ(𝔮) ≅ 0` (`isZero_pull_chartRepresentative_iff`: Stacks 0D6D,
   `u^*E ≅ Φ(K)` by the affine equivalence `D_qc(U) ≃ D(R)`, and the affine base change
   `Lj^*Φ(K) ≅ Φ(K ⊗ᴸ_R Γ(Spec κ(𝔮)))`, AxiomMath's `representedAffineDerivedBaseChangeIso`).
4. The derived Nakayama lemma for complexes with finitely generated cohomology, no boundedness
   (`Spaces.Points.DerivedNakayama.isZero_extendScalars_residueField_iff`, after
   Iyengar–Lipman–Neeman, Lemma A.1, as in GL26): `K ⊗ᴸ_R κ(𝔮) ≅ 0` iff every `Hⁱ(K)` vanishes
   at `𝔮`.

So `p ∈ Supp(E)` iff `Lx^*E ≇ 0`, and the independence of the representative concludes.

GL26 cites Stacks 071Q and 07TY for the passage to the small étale site of the chart; here it is
the comparison of supports and sections above.  The statement is GL26's; the module uses only
AxiomMath theorems and results proved in `Spaces`/`SpacesVerified`.

## References

* GL26 §2.2, Lemma 2.9; Iyengar–Lipman–Neeman, Lemma A.1; Stacks Project, Tags 03E6, 0D6D,
  071Q, 07TY.

## Tags

support, derived fibre, coherent cohomology, derived Nakayama lemma, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.PointsSupport

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Support on an affine chart.**  For a quasi-coherent `𝒪_X`-module `M`, an affine étale
chart `U` of `X` and a point `z` of `U`, the image of `z` in `|X|` lies in `Supp M` iff the prime
of `z` lies in the support of the `Γ(U, 𝒪)`-module `M(U)`. -/
theorem mem_supportOfSheaf_iff_mem_support_sections (X : AlgebraicSpaces B S hS)
    (U : SmallEtale B S hS X.1) (hU : IsAffineChart B S hS X.1 U)
    (M : Space.Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite) (z : chartScheme U) :
    haveI : IsAffine (chartScheme U) := hU
    pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
        ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z) ∈
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) ↔
    (chartScheme U).isoSpec.hom z ∈ Module.support Γ(chartScheme U, ⊤) (M.val.obj (op U)) := by
  have : IsAffine (chartScheme U) := hU
  have : M.IsQuasicoherentOnSite := hM
  have h1 := congrArg (fun T => z ∈ T)
    (supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent B S hS X U M)
  simp only [Set.mem_preimage, eq_iff_iff] at h1
  rw [← h1]
  let F : (chartScheme U).Modules := @id (chartScheme U).Modules (restrictToChart B S hS X.2 M U)
  have : F.IsQuasicoherent := isQuasicoherent_restrictToChart B S hS X M hM U
  have h2 : (chartScheme U).isoSpec.hom z ∈ Module.support Γ(chartScheme U, ⊤) Γ(F, ⊤) ↔
      z ∈ SheafOfModules.supp F := mem_support_sections_iff_mem_supp_top F z
  refine h2.symm.trans ?_
  let φ : (Γ(F, ⊤) : Type u) ≃ₗ[Γ(chartScheme U, ⊤)] (M.val.obj (op U) : Type u) :=
    ((moduleGlobalSections (chartScheme U)).mapIso
        (restrictToChartIsoChartRestrictionSheaf B S hS X M U)).toLinearEquiv.trans
      (chartRestrictionSheafTopEquiv B S hS X M U).symm
  rw [φ.support_eq]

/-- **The cohomology of the derived sections over an affine chart.**  For `E ∈ D_qc(X)` and an
affine étale chart `u : U ⟶ X`, `Hⁱ(RΓ(U, u^*E)) ≅ Γ(U, Hⁱ(E))` (AxiomMath's
`chartDerivedSectionsComparison` and `chartDerivedSectionsHomologyIso`; the same composite as
AxiomMath's `homologyRepresentedAffineDerivedSectionsEtaleIso`, whose module lies outside the
modules built here). -/
def sectionsHomologyIso (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1)
    (hU : IsAffineChart B S hS X.1 U) (E : spaceDerivedCategory B S hS X)
    (hE : spaceQuasicoherentProp B S hS X E) (i : ℤ) :
    haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
      hU
    (DerivedCategory.homologyFunctor _ i).obj
        ((representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj U)).obj
          ((etaleModulePullback.{u, u} B S hS (representedChartToSpace X U)
            (isEtale_representedChartToSpace X U)).mapDerivedCategory.obj E)) ≅
      ((spaceDerivedHomology B S hS X i).obj E).val.obj (op U) :=
  haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    hU
  (DerivedCategory.homologyFunctor _ i).mapIso
      ((asIso (chartDerivedSectionsComparison X U)).app E).symm ≪≫
    (chartDerivedSectionsHomologyIso B S hS X E hE U hU i).symm

section Algebra

open CochainComplex.DerivedExtensionScalars

/-- **Derived extension of scalars along a ring map followed by a ring isomorphism** vanishes
iff the derived extension along the ring map does. -/
theorem isZero_totalDerivedExtensionScalars_comp_ringEquiv {R k k' : Type u} [CommRing R]
    [CommRing k] [CommRing k'] (a : R →+* k) (e : k ≃+* k')
    (K : DerivedCategory (ModuleCat.{u} R)) :
    IsZero ((totalDerivedExtensionScalars.{u, u, u} (e.toRingHom.comp a)).functor.obj K) ↔
      IsZero ((totalDerivedExtensionScalars.{u, u, u} a).functor.obj K) := by
  let N := (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K
  let F := (totalDerivedExtensionScalars.{u, u, u} e.toRingHom).functor
  let G := (totalDerivedExtensionScalars.{u, u, u} e.symm.toRingHom).functor
  have e₁ : (totalDerivedExtensionScalars.{u, u, u} (e.toRingHom.comp a)).functor.obj K ≅
      F.obj N := ((totalDerivedExtensionScalarsComp.{u, u} a e.toRingHom).app K).symm
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id k := by
    ext x; simp
  have e₂ : G.obj (F.obj N) ≅ N :=
    (totalDerivedExtensionScalarsComp.{u, u} e.toRingHom e.symm.toRingHom).app N ≪≫
      (eqToIso (congrArg (fun m => (totalDerivedExtensionScalars.{u, u, u} m).functor) hid)).app N
          ≪≫
      ((totalDerivedExtensionScalarsId.{u, u} k).app N).symm
  rw [e₁.isZero_iff]
  exact ⟨fun h => (G.map_isZero h).of_iso e₂.symm, fun h => F.map_isZero h⟩

end Algebra

/-! ### The residue field point of a chart -/

section ResiduePoint

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]
  (z : chartScheme U)

/-- The prime of `Γ(U, 𝒪)` of a point `z` of an affine chart `U`. -/
abbrev chartPrime : Ideal Γ(chartScheme U, ⊤) := ((chartScheme U).isoSpec.hom z).asIdeal

instance chartPrime_isPrime : (chartPrime U z).IsPrime :=
  ((chartScheme U).isoSpec.hom z).isPrime

/-- The spectrum of `Γ(U, 𝒪)` of an affine chart is an object of the site. -/
theorem contains_spec_chartRing : B.Contains (Spec (.of Γ(chartScheme U, ⊤))) :=
  (Scheme.size_le_of_locallyOfFiniteType (chartScheme U).isoSpec.inv).trans_lt
    ((SmallEtale.toOver B S hS X.1).obj U).left.2

/-- The residue field `κ(𝔮) = 𝔮.ResidueField` of the prime `𝔮` of `z`. -/
abbrev chartResidueField : Type u := (chartPrime U z).ResidueField

theorem contains_spec_chartResidueField : B.Contains (Spec (.of (chartResidueField U z))) :=
  BigFppfSite.contains_spec_residueField_atPrime B (contains_spec_chartRing U) (chartPrime U z)

/-- `Spec κ(𝔮) ⟶ Spec Γ(U, 𝒪) ≅ U`. -/
def chartResidueMap : Spec (.of (chartResidueField U z)) ⟶ chartScheme U :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))) ≫
    (chartScheme U).isoSpec.inv

/-- The residue field point `Spec κ(𝔮) ⟶ U`, a field-valued point of the chart. -/
def chartResiduePoint : FieldValuedPoint B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))
    where
  carrier := chartResidueField U z
  contained := contains_spec_chartResidueField U z
  toBase := chartResidueMap U z ≫ ((SmallEtale.toOver B S hS X.1).obj U).hom.hom
  value := Over.homMk (ObjectProperty.homMk (chartResidueMap U z)) rfl

/-- `Spec κ(𝔮) ⟶ U` sends the point of `Spec κ(𝔮)` to `z`. -/
theorem chartResidueMap_closedPoint :
    chartResidueMap U z (IsLocalRing.closedPoint (chartResidueField U z)) = z := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z)))
      (IsLocalRing.closedPoint (chartResidueField U z)) = (chartScheme U).isoSpec.hom z := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))
      (IsLocalRing.maximalIdeal (chartResidueField U z)) = _
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
      Ideal.ker_algebraMap_residueField]
  change (chartScheme U).isoSpec.inv (Spec.map (CommRingCat.ofHom (algebraMap Γ(chartScheme U, ⊤)
    (chartResidueField U z))) (IsLocalRing.closedPoint (chartResidueField U z))) = z
  rw [h, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

/-- The class of the residue field point of `z` is the point of `|U|` of `z`. -/
theorem pointsEquivScheme_class_chartResiduePoint :
    pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)
      ((chartResiduePoint U z).class B S hS _) = z :=
  chartResidueMap_closedPoint U z

/-- The ring map `Γ(U, 𝒪) ⟶ Γ(Spec κ(𝔮), 𝒪)` of the residue field point is `R → κ(𝔮)` followed by
`κ(𝔮) ≅ Γ(Spec κ(𝔮), 𝒪)`. -/
theorem chartResidueMap_appTop :
    (chartResidueMap U z).appTop =
      CommRingCat.ofHom (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z)) ≫
        (Scheme.ΓSpecIso (.of (chartResidueField U z))).inv := by
  rw [chartResidueMap, Scheme.Hom.comp_appTop, ← cancel_mono (Scheme.ΓSpecIso _).hom,
    Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  have h : (chartScheme U).isoSpec.inv.appTop ≫ (chartScheme U).isoSpec.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  have h' : (chartScheme U).isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(chartScheme U, ⊤)).hom :=
    Scheme.toSpecΓ_appTop _
  rw [h'] at h
  rw [← Category.assoc]
  erw [h]
  exact Category.id_comp _

/-- The residue field point of `z`, as a representative of a point of `X`. -/
abbrev chartRepresentative : Spaces.Statements.Representative X :=
  (chartResiduePoint U z).map B S hS _ U.obj.hom

/-- The representative of `z` factors as `Spec κ(𝔮) ⟶ U ⟶ X`. -/
theorem chartRepresentative_hom :
    (chartRepresentative U z).hom =
      representedSpaceMap B S hS (chartResiduePoint U z).value ≫ representedChartToSpace X U :=
  ObjectProperty.hom_ext _ (yonedaEquiv.injective (by
    simp only [Spaces.Statements.Representative.hom, ObjectProperty.homMk_hom,
      Equiv.apply_symm_apply]
    rfl))

end ResiduePoint

/-! ### The derived fibre at the residue field point -/

section Fibre

open CochainComplex.DerivedExtensionScalars

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]
  (z : chartScheme U)

/-- The derived sections `RΓ(U, u^*E) ∈ D(Γ(U, 𝒪))` over an affine chart `u : U ⟶ X`. -/
abbrev chartSections (E : Spaces.D B S hS X) : DerivedCategory (ModuleCat.{u} Γ(chartScheme U, ⊤))
    :=
  haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    ‹IsAffine (chartScheme U)›
  (representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj U)).obj
    ((etaleModulePullback.{u, u} B S hS (representedChartToSpace X U)
      (isEtale_representedChartToSpace X U)).mapDerivedCategory.obj E)

/-- `Φ` (the associated object on an affine represented space) reflects zero objects. -/
theorem isZero_representedAffineDerivedAssociated_iff (V : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    (N : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))) :
    IsZero ((representedAffineDerivedAssociated B S hS V).obj N) ↔ IsZero N :=
  haveI := (representedAffineDerivedAssociatedFullyFaithful B S hS V).full
  haveI := (representedAffineDerivedAssociatedFullyFaithful B S hS V).faithful
  ⟨fun h => IsZero.of_full_of_faithful_of_isZero (representedAffineDerivedAssociated B S hS V) N h,
    fun h => (representedAffineDerivedAssociated B S hS V).map_isZero h⟩

/-- **The derived fibre at the residue field point is the derived fibre of the chart sections.**
For `E ∈ D_qc(X)`, an affine chart `U` and `z ∈ U` with prime `𝔮`,
`Lx^*E ≅ 0` at the residue field point `x : Spec κ(𝔮) ⟶ U ⟶ X` iff
`RΓ(U, u^*E) ⊗ᴸ κ(𝔮) ≅ 0`. -/
theorem isZero_pull_chartRepresentative_iff (E : Spaces.D B S hS X) (hE : Spaces.Dqc X E) :
    IsZero ((Spaces.pull (chartRepresentative U z).hom).obj E) ↔
      IsZero ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))).functor.obj
          (chartSections U E)) := by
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
  refine ((e' ≪≫ e).isZero_iff).trans ((isZero_representedAffineDerivedAssociated_iff _ _).trans ?_)
  have hψ : (representedAffineCommRingCatHom B S hS r.value).hom =
      ((Scheme.ΓSpecIso (.of (chartResidueField U
          z))).commRingCatIsoToRingEquiv.symm.toRingHom).comp
        (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z)) :=
    congrArg CommRingCat.Hom.hom (chartResidueMap_appTop U z)
  exact (congrArg (fun φ => IsZero ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj
      (chartSections U E))) hψ).to_iff.trans
    (isZero_totalDerivedExtensionScalars_comp_ringEquiv _ _ _)

end Fibre

/-! ### Lemma 2.9 -/

section Lemma29

open CochainComplex.DerivedExtensionScalars RelativeFM.Spaces.Points.DerivedNakayama

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]

/-- `Hⁱ(RΓ(U, u^*E)) ≅ Γ(U, Hⁱ(E))` as `Γ(U, 𝒪)`-modules. -/
def chartSectionsHomologyEquiv (E : Spaces.D B S hS X) (hE : Spaces.Dqc X E) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(chartScheme U, ⊤)) i).obj
      (chartSections U E) : Type u) ≃ₗ[Γ(chartScheme U, ⊤)]
      (((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E).val.obj
        (op U) : Type u) :=
  (sectionsHomologyIso X U ‹IsAffine (chartScheme U)› E hE i).toLinearEquiv

/-- **Finitely generated cohomology on a Noetherian affine chart.**  If every `Hⁱ(E)` is coherent
and `Γ(U, 𝒪)` is Noetherian, every `Hⁱ(RΓ(U, u^*E))` is a finite `Γ(U, 𝒪)`-module. -/
theorem fgHomology_chartSections (E : Spaces.D B S hS X) (hE : Spaces.Dqc X E)
    (hcoh : ∀ j : ℤ,
      Spaces.coh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj
          E)) :
    FGHomology (chartSections U E) := by
  intro i
  obtain ⟨hq, hc⟩ := hcoh i
  have hft := isFiniteTypeOnSite_of_isCoherentOnSite B S hS X
    ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)
  have hfin := module_finite_sections_of_isFiniteTypeOnSite
    ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E) hq hft U
    ‹IsAffine (chartScheme U)›
  have : Module.Finite Γ(chartScheme U, ⊤)
      (((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E).val.obj
        (op U)) := hfin
  exact Module.Finite.equiv (chartSectionsHomologyEquiv U E hE i).symm

/-- Every point `p ∈ |X|` lies under a point `z` of an affine étale chart `U` (AxiomMath's
`exists_affine_etale_chart_at_point`). -/
theorem exists_chart_at (X : AlgebraicSpaces B S hS) (p : Spaces.Statements.Pts X) :
    ∃ (U : SmallEtale B S hS X.1) (_ : IsAffine (chartScheme U)) (z : chartScheme U),
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
        ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z) = p := by
  obtain ⟨W, b, hWaff, hb, w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 p
  let U : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk b, hb⟩
  refine ⟨U, hWaff, pointsEquivScheme B S hS W w, ?_⟩
  change pointsMap B S hS (yoneda.obj W) b
    ((pointsEquivScheme B S hS W).symm (pointsEquivScheme B S hS W w)) = p
  rw [Equiv.symm_apply_apply]
  exact hw

/-- The residue field point of `z` represents the image of `z` in `|X|`. -/
theorem chartRepresentative_represents (z : chartScheme U) :
    (chartRepresentative U z).Represents
      (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
        ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z)) := by
  have h : (chartResiduePoint U z).class B S hS _ =
      (pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z :=
    (Equiv.eq_symm_apply _).2 (pointsEquivScheme_class_chartResiduePoint U z)
  change ((chartResiduePoint U z).map B S hS _ U.obj.hom).class B S hS X.1 = _
  rw [← h, pointsMap_class]
  rfl

/-- **The prime of a support point.**  `𝔮 ∈ Supp_R(M)` iff some element of `M` is killed by no
element outside `𝔮`. -/
theorem mem_support_iff_exists_forall_notMem {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] (q : PrimeSpectrum R) :
    q ∈ Module.support R M ↔ ∃ m : M, ∀ s : R, s ∉ q.asIdeal → s • m ≠ 0 := by
  rw [Module.mem_support_iff_exists_annihilator]
  refine exists_congr fun m => ⟨fun h s hs hsm => hs (h ?_), fun h r hr => ?_⟩
  · rwa [Submodule.mem_annihilator_span_singleton]
  · by_contra hq
    exact h r hq ((Submodule.mem_annihilator_span_singleton _ _).1 hr)

end Lemma29

section Main

open CochainComplex.DerivedExtensionScalars RelativeFM.Spaces.Points.DerivedNakayama

/-- **Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`), unconditional, as
stated: for a Noetherian algebraic space `X` and `E ∈ D_qc(X)` with coherent cohomology sheaves,
`Supp(E)` is the set of points `p ∈ |X|` with `Li^*E ≇ 0` for a representative `i` of `p` (and,
by `Points.isZero_pull_iff_of_point_eq`, for every representative).

Proof (GL26's, on an affine étale chart): at `p`, an affine étale chart `u : U = Spec R ⟶ X`
through `p` at the prime `𝔮` (`exists_chart_at`); `R` is Noetherian, and
`K = RΓ(U, u^*E) ∈ D(R)` has `Hⁱ(K) = Γ(U, Hⁱ(E))` finitely generated
(`fgHomology_chartSections`).  Then `p ∈ Supp(E)` iff `𝔮 ∈ Supp_R Hⁱ(K)` for some `i`
(`mem_supportOfSheaf_iff_mem_support_sections`); at the residue field point `x` of `𝔮`,
`Lx^*E ≅ 0` iff `K ⊗ᴸ_R κ(𝔮) ≅ 0` (`isZero_pull_chartRepresentative_iff`); and the derived
Nakayama lemma for complexes with finitely generated cohomology
(`Points.DerivedNakayama.isZero_extendScalars_residueField_iff`, after Iyengar–Lipman–Neeman,
Lemma A.1, as in GL26) says `K ⊗ᴸ_R κ(𝔮) ≅ 0` iff every `Hⁱ(K)` vanishes at `𝔮`. -/
@[paper GL26 "lem:support_is_cohomological_for_finite_type_cohomology" "(main claim)"]
theorem supp_eq_derivedFibreSupport_unconditional : Spaces.Points.SuppEqDerivedFibreSupportStatement
    B S hS := by
  intro hZ X hN E hE hcoh
  ext p
  obtain ⟨U, hU, z, hz⟩ := exists_chart_at X p
  have hLN : IsLocallyNoetherian (chartScheme U) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun Y : Scheme.{u} => IsLocallyNoetherian Y)
      X.2).1 hN.2.2 _ U.obj.hom U.property
  have : IsNoetherianRing Γ(chartScheme U, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have hfg := fgHomology_chartSections U E hE hcoh
  have hfib : ¬ IsZero ((Spaces.pull (chartRepresentative U z).hom).obj E) ↔
      ∃ i : ℤ, (chartScheme U).isoSpec.hom z ∈ Module.support Γ(chartScheme U, ⊤)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(chartScheme U, ⊤)) i).obj
          (chartSections U E)) := by
    rw [isZero_pull_chartRepresentative_iff U z E hE,
      isZero_extendScalars_residueField_iff (R := Γ(chartScheme U, ⊤)) (chartPrime U z) hfg]
    simp only [not_forall, not_exists, not_and]
    exact exists_congr fun i => (mem_support_iff_exists_forall_notMem _).symm
  have hsupp : p ∈ Spaces.supp X E ↔
      ∃ i : ℤ, (chartScheme U).isoSpec.hom z ∈ Module.support Γ(chartScheme U, ⊤)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(chartScheme U, ⊤)) i).obj
          (chartSections U E)) := by
    simp only [Spaces.supp, Set.mem_iUnion]
    refine exists_congr fun i => ?_
    rw [← hz]
    exact (mem_supportOfSheaf_iff_mem_support_sections X U hU
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E) (hE i)
        z).trans (by rw [(chartSectionsHomologyEquiv U E hE i).support_eq])
  have hrep := chartRepresentative_represents U z
  rw [hz] at hrep
  rw [Spaces.Points.derivedFibreSupport_eq (flatPullbackExact B S hS) (flatPullbackSupport B S hS)
    (supportEmpty B S hS) (tag08F4 B S hS) E hE]
  constructor
  · intro hp x hx hzero
    exact hfib.2 (hsupp.1 hp) ((Spaces.Points.isZero_pull_iff_of_point_eq (flatPullbackExact B S hS)
      (flatPullbackSupport B S hS) (supportEmpty B S hS) (tag08F4 B S hS) E hE
      (hx.trans hrep.symm)).1 hzero)
  · intro h
    exact hsupp.2 (hfib.1 (h _ hrep))

/-- **Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`), last claim,
unconditional: for `E ∈ D_qc(X)` and two representatives `x`, `y` of the same point,
`Lx^*E ≅ 0` if and only if `Ly^*E ≅ 0` (`Spaces.Points.isZero_pull_iff_of_point_eq`, with its
inputs, flat pullback exact, flat pullback and supports, empty support, proved in
`SpacesVerified`). -/
@[paper GL26 "lem:support_is_cohomological_for_finite_type_cohomology" "(last claim)"]
theorem isZero_pull_iff_of_point_eq_unconditional {X : AlgebraicSpaces B S hS} (E : Spaces.D B S hS
    X)
    (hE : Spaces.Dqc X E) {x y : Spaces.Statements.Representative X} (hxy : x.point = y.point) :
    IsZero ((Spaces.pull x.hom).obj E) ↔ IsZero ((Spaces.pull y.hom).obj E) :=
  Spaces.Points.isZero_pull_iff_of_point_eq (flatPullbackExact B S hS) (flatPullbackSupport B S hS)
    (supportEmpty B S hS) (tag08F4 B S hS) E hE hxy

/-- `Spaces.Points.derivedFibreSupport_eq`, unconditional. -/
theorem derivedFibreSupport_eq_unconditional {X : AlgebraicSpaces B S hS} (E : Spaces.D B S hS X)
    (hE : Spaces.Dqc X E) :
    Spaces.Points.derivedFibreSupport X E =
      {p | ∀ x : Spaces.Statements.Representative X, x.Represents p →
        ¬ IsZero ((Spaces.pull x.hom).obj E)} :=
  Spaces.Points.derivedFibreSupport_eq (flatPullbackExact B S hS) (flatPullbackSupport B S hS)
    (supportEmpty B S hS) (tag08F4 B S hS) E hE

/-- **Non-vacuity of Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`): on
every Noetherian algebraic space `X`, the structure sheaf `𝒪_X[0]` satisfies the hypotheses of
`supp_eq_derivedFibreSupport_unconditional`: it lies in `D_qc(X)`, and its cohomology sheaves (`𝒪_X`
in degree `0`,
`0` elsewhere) are coherent (Stacks 07UB, AxiomMath's `isCoherent_structureSheaf`).  A Noetherian
algebraic space exists: the base space of an affine Noetherian `S`
(`isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional_nonVacuity`). -/
theorem supp_eq_derivedFibreSupport_unconditional_nonVacuity {hZ : B.Contains (⊤_ Scheme.{u})} (X :
    AlgebraicSpaces B S hS)
    (hN : Spaces.Statements.IsNoetherianSpace hZ X) :
    Spaces.Dqc X (Spaces.QuasiPerfect.structureSheafQc (structureSheafQcoh B S hS) X).obj ∧
      ∀ j : ℤ, Spaces.coh X ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS X.1 X.2) j).obj
          (Spaces.QuasiPerfect.structureSheafQc (structureSheafQcoh B S hS) X).obj) := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} => IsLocallyNoetherian V)) :=
    ⟨hN.2.2⟩
  let O := Spaces.QuasiPerfect.structureSheafQc (structureSheafQcoh B S hS) X
  refine ⟨O.property, fun n => ⟨O.property n, ?_⟩⟩
  by_cases hn : n = 0
  · subst hn
    have hU := (isCoherent_structureSheaf B S hS X.1 X.2).toIsCoherentOnSite
    exact coherentOfIso B S hS X
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm hU
  · rcases lt_or_gt_of_ne hn with h | h
    · exact coherentOfIsZero B S hS X (DerivedCategory.isZero_of_isGE _ 0 n h
        (hX := DerivedCategory.instIsGEObjSingleFunctor _ _))
    · exact coherentOfIsZero B S hS X (DerivedCategory.isZero_of_isLE _ 0 n h
        (hX := DerivedCategory.instIsLEObjSingleFunctor _ _))

end Main

end RelativeFM.SpacesVerified.PointsSupport
