/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Lemma39
import SpacesVerified.LP26Inputs
import SpacesVerified.Perfectness
import SpacesVerified.Supported
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleOpenOnPoints
import StacksFrontier.Homology.Perfect.MinimalRepresentative.PrincipalNeighbourhood

/-!
# GL26 Lemma 6.7 over algebraic spaces, unconditional

Guisado Villalgordo–Lank (GL26), **Lemma 6.7** (`lem:perfect_locus_open`): for a Noetherian
algebraic space `X` and `E ∈ D^b_coh(X)`, the set of points `p ∈ |X|` with `Ls^*E` perfect, `s` a
representative of `p`, is open (`isOpen_setOf_exists_represents_perf_pull`; independent of the
representative,
`perfectLocus_eq_forall`; non-vacuity `isOpen_setOf_exists_represents_perf_pull_nonVacuity`).

## Main results

* `isBounded_of_perf`: A perfect object on a quasi-compact algebraic space is cohomologically
  bounded (`P ≅ P ⊗^L 𝒪` and `P ⊗^L -` …
* `tautological_hom`: The tautological point `𝟙 : Spec k ⟶ Spec k` of the space of a representative
  is the identity.
* `perf_iff_dbqc_of_representative`: Over a field, perfect is bounded..
* `exists_basicOpen_isBounded`: Openness on an affine chart (Stacks 0BYP).
* `isOpen_setOf_exists_represents_perf_pull`: Lemma 6.7 (`lem:perfect_locus_open`).
* `perfectLocus_eq_forall`: In Lemma 6.7 "for a representative" may be read as "for every
  representative": for `E` pseudo-coherent …
* `isOpen_setOf_exists_represents_perf_pull_nonVacuity`: Non-vacuity of Lemma 6.7.

## Proof (GL26's)

* Over a field point, perfect is bounded (`perf_iff_dbqc_of_representative`: perfect objects are
  bounded on a quasi-compact space, `isBounded_of_perf`; conversely Proposition 3.12, (4) ⟹ (1),
  on `Spec k`, whose single point is represented by the identity, with Lemma 3.8).
* At `p`, an affine étale chart `U = Spec R` with a point `z` over `p` (GL26 takes one affine
  étale presentation, which has such a point for every `p`); `K = RΓ(U, u^*E)` is pseudo-coherent
  and bounded below, and its derived fibre at `z` is bounded (Lemma 3.8 and the fibre comparison
  `Lemma39.isZero_homology_pull_chartRepresentative_iff`).  Stacks 0BYP (AxiomMath's
  `exists_away_bounded_free_complex_representing_of_fibre_vanishing_below`) gives `f ∉ 𝔮_z` with
  `K_f` perfect, so every fibre over `D(f)` is bounded (`exists_basicOpen_isBounded`).
* The image of `D(f)` in `|X|` is open (Stacks 03IR, AxiomMath's `isOpenMap_pointsMap_of_isEtale`)
  and lies in the locus.

-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.Lemma67

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Perfect objects are bounded -/

/-- A perfect object on a quasi-compact algebraic space is cohomologically bounded
(`P ≅ P ⊗^L 𝒪` and `P ⊗^L -` moves the bounds by constants: `perfectTensorGE`,
`perfectTensorLE`). -/
theorem isBounded_of_perf {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    {P : D B S hS X} (hP : Spaces.Perf X P) : DerivedCategoryB.IsBounded P := by
  have h0ge : (BoxGeneration.unitD X).IsGE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsGE 0)
  have h0le : (BoxGeneration.unitD X).IsLE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsLE 0)
  have e := ((smallEtaleDerivedTensorProduct B S hS X).unitIso P).symm
  obtain ⟨c, hc⟩ := perfectTensorGE B S hS hXqc P hP
  obtain ⟨m, hm⟩ := perfectTensorLE B S hS hXqc P hP (BoxGeneration.unitD X) 0 h0le
  have hge := hc (BoxGeneration.unitD X) 0 h0ge
  exact ⟨⟨0 + c, fun i hi => (DerivedCategory.isZero_of_isGE _ (0 + c) i hi (hX := hge)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e)⟩,
    ⟨m, fun i hi => (DerivedCategory.isZero_of_isLE _ m i hi (hX := hm)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e)⟩⟩

/-! ### Perfectness at a field-valued point -/

/-- The tautological point `𝟙 : Spec k ⟶ Spec k` of the space of a representative is the
identity. -/
theorem tautological_hom {X : AlgebraicSpaces B S hS} (x : Representative X) :
    (Points.tautological hS x.contained x.toBase).hom = 𝟙 x.space :=
  ObjectProperty.hom_ext _ (by
    change yonedaEquiv.symm (𝟙 _) = 𝟙 _
    ext T f
    exact Category.comp_id f)

/-- **Over a field, perfect is bounded.**  For a representative `x : Spec k ⟶ X` and a
pseudo-coherent `F ∈ D(𝒪_{Spec k})`, `F` is perfect iff `F ∈ D^b_qc(Spec k)` (Proposition 3.12,
(1) ⟺ (4), on `Spec k`, whose only point is represented by the identity, Lemma 3.8). -/
theorem perf_iff_dbqc_of_representative (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (x : Representative X) {F : D B S hS x.space}
    (hpc : IsPseudoCoherent x.space F) : Spaces.Perf x.space F ↔ Dbqc x.space F := by
  obtain ⟨hqc, hqs, -, -⟩ := Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS)
    hZ (x.siteObject B S hS X.1) (inferInstanceAs (IsAffine (Spec (.of x.carrier))))
  refine ⟨fun h => ⟨isBounded_of_perf hqc h, perfectQcoh B S hS x.space F h⟩, fun hF => ?_⟩
  refine perf_of_fibreBounded hqc hF hpc fun y => ?_
  let t := Points.tautological hS x.contained x.toBase
  have ht : DbCoh t.space ((pull t.hom).obj F) := by
    let eF : (pull t.hom).obj F ≅ F :=
      eqToIso (congrArg (fun f => (pull f).obj F) (tautological_hom x)) ≪≫
        ((BaseChange.pullPushData B S hS).pullId x.space).app F
    exact ⟨⟨Lemma39.isBounded_of_iso eF.symm hF.1, tag08F4 B S hS t.hom F hF.2⟩,
      pseudoCoherentPullback B S hS t.hom F hpc⟩
  exact ((exists_dbCoh_pull_iff_forall_dbCoh_pull_unconditional t.point F hpc).1 ⟨t, rfl, ht⟩ y
    (Points.pts_fieldSpace_eq hS x.contained x.toBase y.point)).1

/-! ### The bounded locus on an affine chart is open (Stacks 0BYP) -/

section Chart

open CochainComplex.DerivedExtensionScalars RelativeFM.SpacesVerified.PointsSupport

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]

/-- **Openness on an affine chart** (Stacks 0BYP): let `E` be pseudo-coherent, quasi-coherent
and bounded below.  If the derived fibre of `E` at the residue field point of `z ∈ U` is bounded,
there is `f ∈ Γ(U, 𝒪)` not vanishing at `z` such that the derived fibre at the residue field
point of every `z'` with `f(z') ≠ 0` is bounded.  On rings:
`K = RΓ(U, u^*E)` is pseudo-coherent and bounded below, AxiomMath's
`exists_away_bounded_free_complex_representing_of_fibre_vanishing_below` gives `f` with `K_f`
perfect, and `K ⊗ᴸ κ(z') = K_f ⊗ᴸ κ(z')` is then perfect, hence bounded. -/
theorem exists_basicOpen_isBounded (E : D B S hS X) (hEq : Spaces.Dqc X E)
    (hpc : IsPseudoCoherent X E) (hb : DerivedCategoryB.IsBoundedBelow E) (z : chartScheme U)
    (hz : DerivedCategoryB.IsBounded ((pull (chartRepresentative U z).hom).obj E)) :
    ∃ f : Γ(chartScheme U, ⊤), f ∉ chartPrime U z ∧ ∀ z' : chartScheme U, f ∉ chartPrime U z' →
      DerivedCategoryB.IsBounded ((pull (chartRepresentative U z').hom).obj E) := by
  let K := chartSections U E
  have hKpc := Lemma39.isPseudoCoherent_chartSections U E hEq hpc
  obtain ⟨c, hc⟩ := hb
  have hKge : ∃ c : ℤ, K.IsGE c := ⟨c, (DerivedCategory.isGE_iff K c).2 fun i hi =>
    Lemma39.isZero_homology_chartSections U E hEq i (hc i hi)⟩
  obtain ⟨a, ha⟩ := hz.1
  have hbelow : ∀ i : ℤ, i < a → IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (chartResidueField U z)) i).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))).functor.obj K)) :=
    fun i hi => (Lemma39.isZero_homology_pull_chartRepresentative_iff U z E hEq i).1 (ha i hi)
  obtain ⟨f, hf, hperf, -⟩ :=
    StacksDraft.Perfect.exists_away_bounded_free_complex_representing_of_fibre_vanishing_below.{u,
        u}
      (chartPrime U z) K hKpc hKge a hbelow
  refine ⟨f, hf, fun z' hz' => ?_⟩
  let κ := chartResidueField U z'
  have hu : IsUnit (algebraMap Γ(chartScheme U, ⊤) κ f) :=
    isUnit_iff_ne_zero.2 fun h0 => hz' (Ideal.algebraMap_residueField_eq_zero.1 h0)
  let l : Localization.Away f →+* κ := IsLocalization.Away.lift f hu
  have hl : l.comp (algebraMap Γ(chartScheme U, ⊤) (Localization.Away f)) =
      algebraMap Γ(chartScheme U, ⊤) κ := IsLocalization.Away.lift_comp f hu
  have hperf' := StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u, u, u} l _ hperf
  let e : (totalDerivedExtensionScalars.{u, u, u} l).functor.obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap Γ(chartScheme U, ⊤) (Localization.Away f))).functor.obj K) ≅
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap Γ(chartScheme U, ⊤) κ)).functor.obj K :=
    (totalDerivedExtensionScalarsComp.{u, u} _ l).app K ≪≫
      (eqToIso (congrArg (fun φ => (totalDerivedExtensionScalars.{u, u, u} φ).functor) hl)).app K
  have hbK := Lemma39.isBounded_of_iso e (Lemma39.isBounded_of_isPerfect hperf')
  exact ⟨⟨hbK.1.choose, fun n hn =>
      (Lemma39.isZero_homology_pull_chartRepresentative_iff U z' E hEq n).2
        (hbK.1.choose_spec n hn)⟩,
    ⟨hbK.2.choose, fun n hn =>
      (Lemma39.isZero_homology_pull_chartRepresentative_iff U z' E hEq n).2
        (hbK.2.choose_spec n hn)⟩⟩

end Chart

/-! ### Lemma 6.7 -/

section Main

open RelativeFM.SpacesVerified.PointsSupport ZeroObject

attribute [local instance] pointTopology

/-- **Lemma 6.7** (`lem:perfect_locus_open`), unconditional, as stated: for a Noetherian algebraic
space `X` and `E ∈ D^b_coh(X)`, the set of points `p ∈ |X|` such that `Ls^*E` is perfect for a
representative `s : Spec k ⟶ X` of `p` is open in `|X|` (by `perfectLocus_eq_forall`, "a" may be
read as "every").

Proof (GL26's): at `p`, an affine étale chart `U` with a point `z` over `p`
(`PointsSupport.exists_chart_at`); the derived fibre at the residue field point of `z` is perfect
(Lemma 3.8), and Stacks 0BYP on the chart (`exists_basicOpen_isBounded`) gives an open
`D(f) ∋ z` of `U` on which every derived fibre is perfect; its image in `|X|` is open (étale
morphisms are open on points, AxiomMath's `isOpenMap_pointsMap_of_isEtale`, Stacks 03IR).  Over
a field, perfect is bounded (`perf_iff_dbqc_of_representative`).

The Noetherian hypothesis is the manuscript's; GL26's proof uses it only to say that
`Lπ^*E ∈ D^b_coh(U)`, and the proof here uses of that only that `Lπ^*E` is pseudo-coherent, which
holds for every pullback of a pseudo-coherent object, so `_hN` is not needed. -/
@[paper GL26 "lem:perfect_locus_open"]
theorem isOpen_setOf_exists_represents_perf_pull (hZ : B.Contains (⊤_ Scheme.{u})) {X :
    AlgebraicSpaces B S hS}
    (_hN : IsNoetherianSpace hZ X) {E : D B S hS X} (hE : DbCoh X E) :
    IsOpen {p : Pts X | ∃ s : Representative X, s.Represents p ∧
      Spaces.Perf s.space ((pull s.hom).obj E)} := by
  obtain ⟨hEb, hpc⟩ := hE
  have hEq : Spaces.Dqc X E := hEb.2
  have hDb : ∀ s : Representative X, Spaces.Perf s.space ((pull s.hom).obj E) ↔
      DerivedCategoryB.IsBounded ((pull s.hom).obj E) := fun s =>
    (perf_iff_dbqc_of_representative hZ s (pseudoCoherentPullback B S hS s.hom E hpc)).trans
      ⟨fun h => h.1, fun h => ⟨h, tag08F4 B S hS s.hom E hEq⟩⟩
  have hdb := fun s : Representative X => PerfectLocality.dbCoh_pull_iff_isBounded
    (tag08F4 B S hS) (pseudoCoherentPullback B S hS) (tag08JL B S hS) s E hpc
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨s, hsp, hs⟩
  obtain ⟨U, hU, z, hz⟩ := exists_chart_at X p
  let T := (SmallEtale.toOver B S hS X.1).obj U
  have hxz : DerivedCategoryB.IsBounded ((pull (chartRepresentative U z).hom).obj E) :=
    (hdb _).1 ((exists_dbCoh_pull_iff_forall_dbCoh_pull_unconditional p E hpc).1 ⟨s, hsp, (hdb s).2
        ((hDb s).1 hs)⟩ _ (by
      rw [← hz]
      exact chartRepresentative_represents U z))
  obtain ⟨f, hf, hfz⟩ := exists_basicOpen_isBounded U E hEq hpc hEb.1.1 z hxz
  let V : Set (chartScheme U) := {w | f ∉ chartPrime U w}
  have hV : IsOpen V := by
    have := (PrimeSpectrum.isOpen_basicOpen (a := f)).preimage
      (chartScheme U).isoSpec.hom.continuous
    exact this
  refine ⟨pointsMap B S hS (yoneda.obj T) U.obj.hom '' ((pointsEquivScheme B S hS T).symm '' V),
    ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨z', hz', rfl⟩, rfl⟩
    exact ⟨chartRepresentative U z', chartRepresentative_represents U z', (hDb _).2 (hfz z' hz')⟩
  · refine isOpenMap_pointsMap_of_isEtale B S hS U.obj.hom (isAlgebraicSpace_yoneda B S hS T) X.2
      (isEtale_representedChartToSpace X U) _ ?_
    exact (schemePointsHomeomorph B S hS T).symm.isOpenMap _ hV
  · exact ⟨_, ⟨z, hf, rfl⟩, hz⟩

/-- In Lemma 6.7 "for a representative" may be read as "for every representative": for `E`
pseudo-coherent, `Ls^*E` is perfect for some representative `s` of `p` iff for every one
(Lemma 3.8 and `perf_iff_dbqc_of_representative`). -/
theorem perfectLocus_eq_forall (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}
    {E : D B S hS X} (hpc : IsPseudoCoherent X E) :
    {p : Pts X | ∃ s : Representative X, s.Represents p ∧
      Spaces.Perf s.space ((pull s.hom).obj E)} =
    {p : Pts X | ∀ s : Representative X, s.Represents p →
      Spaces.Perf s.space ((pull s.hom).obj E)} := by
  have hD : ∀ s : Representative X, Spaces.Perf s.space ((pull s.hom).obj E) ↔
      DbCoh s.space ((pull s.hom).obj E) := fun s =>
    (perf_iff_dbqc_of_representative hZ s (pseudoCoherentPullback B S hS s.hom E hpc)).trans
      ⟨fun h => ⟨h, pseudoCoherentPullback B S hS s.hom E hpc⟩, fun h => h.1⟩
  ext p
  simp only [Set.mem_ofPred_eq, hD]
  exact exists_dbCoh_pull_iff_forall_dbCoh_pull_unconditional p E hpc

/-- **Non-vacuity of Lemma 6.7**: on every Noetherian algebraic space `X`, `E = 0` lies in
`D^b_coh(X)`; a Noetherian algebraic space exists (the base space of an affine Noetherian `S`,
`isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional_nonVacuity`). -/
theorem isOpen_setOf_exists_represents_perf_pull_nonVacuity (X : AlgebraicSpaces B S hS) : DbCoh X
    (0 : D B S hS X) :=
  ⟨Dbqc_of_isZero (isZero_zero _), IsPseudoCoherent_of_isZero (isZero_zero _)⟩

end Main

end RelativeFM.SpacesVerified.Lemma67
