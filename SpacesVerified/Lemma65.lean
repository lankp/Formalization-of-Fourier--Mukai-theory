/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Lemma67
import SpacesVerified.Perfectness
import SpacesVerified.Properness
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedModulePushforwardSingle
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedChow.StructureSheafPushforwardSingle
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ConditionComparisons
import StacksFrontier.AlgebraicGeometry.Spaces.RelationFibers

/-!
# GL26 Lemma 6.5 (Noetherian schemes), unconditional

Guisado Villalgordo–Lank (GL26), **Lemma 6.5** (`lem:perfectness_via_coherence`): let `X` be a
Noetherian scheme.  Then `E ∈ D^b_coh(X)` is perfect iff `E ⊗^L Ri_*𝒪_{Spec κ(p)} ∈ D^b_coh(X)`
for every closed point `p ∈ X`, `i : Spec κ(p) ⟶ X` the canonical morphism
(`perf_iff_forall_dbCoh_tensorObj_push_residueRep`; non-vacuity
`perf_iff_forall_dbCoh_tensorObj_push_residueRep_nonVacuity`).

The scheme `X` is an object `T₀` of the site with `X = toScheme T₀` Noetherian, seen as the
algebraic space `h_{T₀}` it represents (on which `D(𝒪)` is the derived category of the small étale
site).  `i` is AxiomMath's `schemePointRepresentative T₀ p` (`Spec κ(p) ⟶ X`,
`X.fromSpecResidueField p`).

## Main results

* `isNoetherianSpace_representedSpace`: A Noetherian scheme of the site represents a Noetherian
  algebraic space (quasi-compact; quasi-separated …
* `residueRep`: The canonical morphism `i : Spec κ(p) ⟶ X` at a point `p` of the scheme
  `X = toScheme T₀`, as a …
* `residueRep_hom`: `i` is the Yoneda image of the morphism of the site underlying `Spec κ(p) ⟶ X`.
* `isClosedImmersion_residueRep`: At a closed point, `i : Spec κ(p) ⟶ X` is a closed immersion
  (Mathlib's …
* `schemePointsHomeomorph_residueRep`: The class of `i : Spec κ(p) ⟶ X` in `|X|` corresponds to `p`
  under `|h_{T₀}| ≅ X`.
* `isPseudoCoherent_push_unit`: `Ri_*𝒪_{Spec κ(p)}` is pseudo-coherent at a closed point `p` of a
  Noetherian scheme: it is `i_*𝒪[0]` (`i` …
* `perf_iff_forall_dbCoh_tensorObj_push_residueRep`: Lemma 6.5 (`lem:perfectness_via_coherence`).
* `perf_iff_forall_dbCoh_tensorObj_push_residueRep_nonVacuity`: Non-vacuity of Lemma 6.5.

## Proof

GL26's:

* (⟹) by Proposition 3.12 (`prop:perfectness`), (1) ⟹ (2) ⟹ (3): `E` perfect has finite flat
  dimension, so `E ⊗^L Ri_*𝒪 ∈ D^b_qc(X)`.  It is pseudo-coherent (so in `D^b_coh(X)`, the step
  GL26 leaves to the reader) as the tensor product of a perfect and a pseudo-coherent object
  (AxiomMath's `isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect`), `Ri_*𝒪 ≅ i_*𝒪[0]` being
  pseudo-coherent (`i` affine, AxiomMath's `derivedModulePushforwardStructureModuleIso`; `i` a
  closed immersion into a Noetherian space, Stacks 0CTR (5),
  `isPseudoCoherent_single_structureSheafPushforward`).
* (⟸) at each closed point `p`, Lemma 3.3 (`lem:34`) gives `Li^*E ∈ D^b_qc(Spec κ(p))`; `E` is
  pseudo-coherent and `i` represents the closed point `p ∈ |X|` (`|X| ≅ X`); Proposition 3.12,
  (7) ⟹ (1) (`prop:perfectness4_some_closed` ⟹ `prop:perfectness1`), gives `E` perfect.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Lemma65

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- A Noetherian scheme of the site represents a Noetherian algebraic space (quasi-compact;
quasi-separated, AxiomMath's `isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme`; locally
Noetherian, `hasEtaleLocalProperty_of_representable`). -/
theorem isNoetherianSpace_representedSpace (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T₀)] :
    IsNoetherianSpace hZ (Supported.representedSpace T₀) :=
  ⟨isQuasiCompactSpace_yoneda B S hS T₀ inferInstance,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS _ hZ
      ⟨T₀, inferInstance, ⟨Functor.RepresentableBy.yoneda T₀⟩⟩,
    hasEtaleLocalProperty_of_representable B S hS _ _ T₀ (Iso.refl _) inferInstance⟩

/-- The canonical morphism `i : Spec κ(p) ⟶ X` at a point `p` of the scheme `X = toScheme T₀`, as
a representative of a point of the algebraic space `h_{T₀}` (AxiomMath's
`schemePointRepresentative`). -/
abbrev residueRep (T₀ : BigFppfOver B S hS) (p : (BigFppfOver.toScheme B S hS).obj T₀) :
    Representative (Supported.representedSpace T₀) :=
  schemePointRepresentative B S hS T₀ p

/-- `i` is the Yoneda image of the morphism of the site underlying `Spec κ(p) ⟶ X`. -/
theorem residueRep_hom (T₀ : BigFppfOver B S hS) (p : (BigFppfOver.toScheme B S hS).obj T₀) :
    (residueRep T₀ p).hom.hom = yoneda.map (residueRep T₀ p).value := by
  ext T f
  rfl

/-- At a closed point, `i : Spec κ(p) ⟶ X` is a closed immersion (Mathlib's
`isClosed_singleton_iff_isClosedImmersion`; AxiomMath's
`BigFppfOver.presheaf_inverseImage_yoneda_map_iff`). -/
theorem isClosedImmersion_residueRep (T₀ : BigFppfOver B S hS)
    (p : (BigFppfOver.toScheme B S hS).obj T₀) (hp : IsClosed ({p} : Set _)) :
    IsClosedImmersion B S hS (residueRep T₀ p).hom.hom := by
  rw [residueRep_hom]
  refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@AlgebraicGeometry.IsClosedImmersion.{u}) _).2 ?_
  change AlgebraicGeometry.IsClosedImmersion
    ((BigFppfOver.toScheme B S hS).map (schemePointRepresentative B S hS T₀ p).siteHom)
  rw [toScheme_map_siteHom_schemePointRepresentative]
  exact isClosed_singleton_iff_isClosedImmersion.1 hp

/-- The class of `i : Spec κ(p) ⟶ X` in `|X|` corresponds to `p` under `|h_{T₀}| ≅ X`. -/
theorem schemePointsHomeomorph_residueRep (T₀ : BigFppfOver B S hS)
    (p : (BigFppfOver.toScheme B S hS).obj T₀) :
    schemePointsHomeomorph B S hS T₀ (residueRep T₀ p).point = p :=
  schemePointRepresentative_point B S hS T₀ p

/-- `Ri_*𝒪_{Spec κ(p)}` is pseudo-coherent at a closed point `p` of a Noetherian scheme: it is
`i_*𝒪[0]` (`i` affine), pseudo-coherent by Stacks 0CTR (5) (`i` a closed immersion). -/
theorem isPseudoCoherent_push_unit (hZ : B.Contains (⊤_ Scheme.{u})) (T₀ : BigFppfOver B S hS)
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T₀)]
    (p : (BigFppfOver.toScheme B S hS).obj T₀) (hp : IsClosed ({p} : Set _)) :
    IsPseudoCoherent (Supported.representedSpace T₀)
      ((push (residueRep T₀ p).hom).obj (BoxGeneration.unitD (residueRep T₀ p).space)) := by
  have hN := isNoetherianSpace_representedSpace hZ T₀
  have hi := Perfectness.isAffineHom_representative hZ hN.2.1 (residueRep T₀ p)
  exact Properness.isPseudoCoherent_of_iso
    (derivedModulePushforwardStructureModuleIso B S hS _ hi).symm
    (isPseudoCoherent_single_structureSheafPushforward B S hS hZ hN _
      (isClosedImmersion_residueRep T₀ p hp))

/-- **Lemma 6.5** (`lem:perfectness_via_coherence`), unconditional: let `X` be a Noetherian
scheme (an object `T₀` of the site, seen as the algebraic space `h_{T₀}`).  Then
`E ∈ D^b_coh(X)` is perfect iff `E ⊗^L Ri_*𝒪_{Spec κ(p)} ∈ D^b_coh(X)` for every closed point
`p ∈ X`, where `i : Spec κ(p) ⟶ X` is the canonical morphism (module docstring). -/
@[paper GL26 "lem:perfectness_via_coherence"]
theorem perf_iff_forall_dbCoh_tensorObj_push_residueRep (hZ : B.Contains (⊤_ Scheme.{u})) (T₀ :
    BigFppfOver B S hS)
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T₀)]
    {E : D B S hS (Supported.representedSpace T₀)}
    (hE : DbCoh (Supported.representedSpace T₀) E) :
    Spaces.Perf (Supported.representedSpace T₀) E ↔
      ∀ p : (BigFppfOver.toScheme B S hS).obj T₀, IsClosed ({p} : Set _) →
        DbCoh (Supported.representedSpace T₀)
          (tensorObj E ((push (residueRep T₀ p).hom).obj
            (BoxGeneration.unitD (residueRep T₀ p).space))) := by
  have hN := isNoetherianSpace_representedSpace hZ T₀
  constructor
  · intro hP p hp
    refine ⟨tensorPointBounded_of_hasFiniteFlatDimension_unconditional hZ hN.2.1
      (hasFiniteFlatDimension_of_perf_unconditional hN.1 hP) (residueRep T₀ p), ?_⟩
    exact perfectTensorPseudoCoherent B S hS _ _ hP
      (isPseudoCoherent_push_unit hZ T₀ p hp)
  · intro h
    refine Lemma39.perf_of_fibreBoundedSomeClosed hZ hN.1 hN.2.1 hE.1 hE.2
      fun q hq => ?_
    let p := schemePointsHomeomorph B S hS T₀ q
    have hp : IsClosed ({p} : Set _) := by
      have := (schemePointsHomeomorph B S hS T₀).isClosedMap _ hq
      rwa [Set.image_singleton] at this
    have hrep : (residueRep T₀ p).Represents q :=
      (schemePointsHomeomorph B S hS T₀).injective (schemePointsHomeomorph_residueRep T₀ p)
    exact ⟨residueRep T₀ p, hrep,
      dbqc_pull_representative_of_dbqc_tensorObj_push_unconditional hZ hN.2.1 (residueRep T₀ p)
          hE.1.2 (h p hp).1⟩

/-- **Non-vacuity of Lemma 6.5**: for a Noetherian base scheme `S`, the object `S` of the site
(`Over.mk (𝟙 S)`, the base space) is a Noetherian scheme and `E = 0` lies in `D^b_coh` there, so
the hypotheses of `perf_iff_forall_dbCoh_tensorObj_push_residueRep` are satisfiable. -/
theorem perf_iff_forall_dbCoh_tensorObj_push_residueRep_nonVacuity [IsNoetherian S] :
    ∃ T₀ : BigFppfOver B S hS, IsNoetherian ((BigFppfOver.toScheme B S hS).obj T₀) ∧
      DbCoh (Supported.representedSpace T₀) (0 : D B S hS (Supported.representedSpace T₀)) :=
  ⟨Over.mk (𝟙 (B.obj hS)), inferInstanceAs (IsNoetherian S),
      Lemma67.isOpen_setOf_exists_represents_perf_pull_nonVacuity _⟩

end RelativeFM.SpacesVerified.Lemma65
