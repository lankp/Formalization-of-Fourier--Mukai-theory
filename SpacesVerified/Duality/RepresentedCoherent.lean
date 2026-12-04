/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.EtaleShriek
import StacksFrontier.AlgebraicGeometry.Duality.CompactlySupportedCohomology.LowerShriekAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedRightAdjointDuality
import StacksFrontier.AlgebraicGeometry.Spaces.C1764Prereq.RepresentedRightAdjointHomology
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedCoherentEquivalence

/-!
# `p^×` preserves `D^+_coh` for a proper morphism of represented spaces (a step of GL26 Lemma 5.15)

A step of GL26 **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`).

* `derivedCategoryBPlus_twistedInverseImage_of_isProper`: for a proper morphism `f` of Noetherian
  schemes, the twisted inverse image `f^×` (the right adjoint of `Rf_*` on `D_QCoh`, Stacks 0A9E)
  preserves `D^+_Coh` (Stacks 0AU1 for `f` compactified by itself: AxiomMath's
  `derivedCategoryBPlus_upperShriek` and `upperShriekProperIso`);
* `isZero_representedZariskiPullback_iff`, `coh_representedZariskiPullback_iff`: on quasi-coherent
  modules, the comparison `ε^*` of the Zariski topos of `T₀` with the small étale topos of `h_T`
  reflects zero (the unit of `ε^* ⊣ ε_*` is invertible, Stacks 03DX) and coherence (`ε^*` is the
  associated module; AxiomMath's `isCoherent_representedQuasicoherentSchemeEquivalence_iff`);
* `dplusCoh_representedDuality_iff`: `D^+_coh(h_T)` corresponds to `D^+_Coh(𝒪_{T₀})` under the
  equivalence of Stacks 071Q (cohomology sheaves correspond through `ε^*`,
  `representedDualityHomologyIso`);
* `dplusCoh_representedRightAdjoint`: **for `g : T' ⟶ T` with `g₀` proper between Noetherian
  schemes, the right adjoint of `R(h_g)_*` on `D_qc` (Stacks 0E55) preserves `D^+_coh`**: it is
  `g₀^×` under 071Q (Stacks 0E6E, `representedRightAdjointIso`).

Nothing is assumed: every input is an AxiomMath theorem.

## Main results

* `derivedCategoryBPlus_twistedInverseImage_of_isProper`: Stacks 0AU1 for a proper morphism.
* `dplusCoh_of_iso`: `D^+_coh` is closed under isomorphisms.
* `isZero_representedZariskiPullback_iff`: `ε^*` (the comparison of the Zariski topos of the scheme
  `T₀` with the small étale topos of `h_T`) kills a …
* `coh_iff_isCoherent`: `coh X` (quasi-coherent and coherent on the small étale site) is AxiomMath's
  `IsCoherent`.
* `coh_representedZariskiPullback_iff`: Coherence under `ε^*`.
* `coh_of_iso`: `coh X` is closed under isomorphisms.
* `dplusCoh_representedDuality_iff`: `D^+_coh` across Stacks 071Q.
* `dplusCoh_representedRightAdjoint`: `p^×` preserves `D^+_coh` for a proper morphism of represented
  spaces (a step of GL26 …
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace RelativeFM.SpacesVerified.Duality

universe u

section Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open Stacks.Duality

/-- **Stacks 0AU1 for a proper morphism**, at the model of `D_QCoh` on which Stacks 0A9E is stated:
for `f : X ⟶ Y` proper between Noetherian schemes, `f^×` maps `D^+_Coh(𝒪_Y)` into `D^+_Coh(𝒪_X)`. -/
theorem derivedCategoryBPlus_twistedInverseImage_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsNoetherian X] [IsNoetherian Y] [IsProper f] (E : quasiCoherentDerivedCategory Y)
    (hE : DerivedCategoryB.derivedCategoryBPlus
      (fun M : Y.Modules ↦ _root_.SheafOfModules.IsCoherent M) E.obj) :
    DerivedCategoryB.derivedCategoryBPlus (fun M : X.Modules ↦ _root_.SheafOfModules.IsCoherent M)
      ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj
        E).obj := by
  let f' : FTS.mk f ⟶ FTS.mk (𝟙 Y) :=
    MorphismProperty.Over.homMk f (Category.comp_id f) trivial
  have : IsProper f'.left := ‹IsProper f›
  have h := derivedCategoryBPlus_upperShriek f' (properCompactification f') E hE
  exact (DerivedCategoryB.derivedCategoryBPlus_isClosedUnderIsomorphisms _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass _)).of_iso
      ((ObjectProperty.ι _).mapIso ((upperShriekProperIso f').app _)) h

end Scheme

section SpacesIso

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D^+_coh` is closed under isomorphisms. -/
theorem dplusCoh_of_iso {X : AlgebraicSpaces B S hS} {K K' : Spaces.D B S hS X} (e : K ≅ K')
    (h : Spaces.Coherence.DplusCoh X K) : Spaces.Coherence.DplusCoh X K' := by
  refine ⟨⟨h.1.choose, fun n hn => ?_⟩, fun n => ?_⟩
  · exact (h.1.choose_spec n hn).of_iso ((DerivedCategory.homologyFunctor
      (AlgebraicGeometry.Space.Modules.{u, u} B S hS X.1 X.2) n).mapIso e).symm
  · let e' := (DerivedCategory.homologyFunctor
      (AlgebraicGeometry.Space.Modules.{u, u} B S hS X.1 X.2) n).mapIso e
    exact ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso e' (h.2 n).1,
      Stacks.SheafOfModules.isCoherentOnSite_of_iso e' (h.2 n).2⟩

end SpacesIso

section Transfer

attribute [local instance 20000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance 100] HasDerivedCategory.standard
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat
  RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
  SheafOfModules.instAbelian

open AlgebraicGeometry.Space AlgebraicGeometry.C1764Prereq

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- `ε^*` (the comparison of the Zariski topos of the scheme `T₀` with the small étale topos of
`h_T`) kills a quasi-coherent module only if it is zero: the unit `F ⟶ ε_*ε^*F` is an isomorphism
on quasi-coherent modules (Stacks 03DX). -/
theorem isZero_representedZariskiPullback_iff
    (N : ((BigFppfOver.toScheme B S hS).obj T).Modules) (hN : N.IsQuasicoherent) :
    IsZero ((representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS T).obj N) ↔
      IsZero N := by
  let adj := representedZariskiModuleAdjunctionRepresentedZariskiModuleAdjunction B S hS T
  constructor
  · intro h
    have : IsIso (adj.unit.app N) :=
      isIso_representedZariskiModuleAdjunction_unit_app_representedZariskiModuleAdjunction
        B S hS T N hN
    have :
        (representedZariskiModulePushforwardRepresentedZariskiPullbackExact B S hS
          T).IsRightAdjoint :=
      adj.isRightAdjoint
    have h2 := IsZero.of_iso (Functor.map_isZero
      (representedZariskiModulePushforwardRepresentedZariskiPullbackExact B S hS T) h)
      (asIso (adj.unit.app N))
    exact h2
  · intro h
    have :
        (representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS T).IsLeftAdjoint :=
      adj.isLeftAdjoint
    exact Functor.map_isZero _ h

/-- `coh X` (quasi-coherent and coherent on the small étale site) is AxiomMath's `IsCoherent`. -/
theorem coh_iff_isCoherent (X : AlgebraicSpaces B S hS)
    (M : AlgebraicGeometry.Space.Modules.{u, u} B S hS X.1 X.2) :
    Spaces.coh X M ↔ IsCoherent B S hS X.1 X.2 M :=
  ⟨fun h => { toIsQuasicoherentOnSite := h.1, toIsCoherentOnSite := h.2 },
    fun h => ⟨h.toIsQuasicoherentOnSite, h.toIsCoherentOnSite⟩⟩

/-- **Coherence under `ε^*`**: for `T₀` locally Noetherian, a quasi-coherent `𝒪_{T₀}`-module `N`
is coherent if and only if `ε^*N` is coherent on `h_T` (`ε^*` is the associated module transported
to `h_T`; AxiomMath's `isCoherent_representedQuasicoherentSchemeEquivalence_iff`, Stacks 07UA,
01BV). -/
theorem coh_representedZariskiPullback_iff
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (N : ((BigFppfOver.toScheme B S hS).obj T).Modules) (hN : N.IsQuasicoherent) :
    Spaces.coh (representedSpace T)
        ((representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS T).obj N) ↔
      _root_.SheafOfModules.IsCoherent N := by
  let e := (representedZariskiModulePullbackAssociatedModuleIsoRepresentedZariskiModuleAdjunction
    B S hS T).app N
  have key := isCoherent_representedQuasicoherentSchemeEquivalence_iff B S hS T ⟨N, hN⟩
  refine (coh_iff_isCoherent (representedSpace T) _).trans (Iff.trans ?_ key)
  constructor
  · intro h
    exact { toIsQuasicoherentOnSite := SheafOfModules.IsQuasicoherentOnSite.of_iso e
              h.toIsQuasicoherentOnSite
            toIsCoherentOnSite := Stacks.SheafOfModules.isCoherentOnSite_of_iso e
              h.toIsCoherentOnSite }
  · intro h
    exact { toIsQuasicoherentOnSite := SheafOfModules.IsQuasicoherentOnSite.of_iso e.symm
              h.toIsQuasicoherentOnSite
            toIsCoherentOnSite := Stacks.SheafOfModules.isCoherentOnSite_of_iso e.symm
              h.toIsCoherentOnSite }

/-- `coh X` is closed under isomorphisms. -/
theorem coh_of_iso {X : AlgebraicSpaces B S hS}
    {M M' : AlgebraicGeometry.Space.Modules.{u, u} B S hS X.1 X.2}
    (e : M ≅ M') (h : Spaces.coh X M) : Spaces.coh X M' :=
  ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso e h.1,
    Stacks.SheafOfModules.isCoherentOnSite_of_iso e h.2⟩

/-- **`D^+_coh` across Stacks 071Q**: for `T₀` locally Noetherian and `M ∈ D_QCoh(𝒪_{T₀})`, the
image of `M` in `D_qc(h_T)` under the equivalence of Stacks 071Q
(`representedDualityQuasicoherentDerivedEquivalence`) lies in `D^+_coh(h_T)` if and only if `M`
lies in `D^+_Coh(𝒪_{T₀})`: in each degree the cohomology sheaf of the image is `ε^*` of that of
`M` (`representedDualityHomologyIso`), and `ε^*` reflects zero and coherence on quasi-coherent
modules. -/
theorem dplusCoh_representedDuality_iff
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (M : Stacks.Duality.quasiCoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj T)) :
    Spaces.Coherence.DplusCoh (representedSpace T)
        ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj ↔
      DerivedCategoryB.derivedCategoryBPlus
        (fun N : ((BigFppfOver.toScheme B S hS).obj T).Modules ↦ _root_.SheafOfModules.IsCoherent N)
        M.obj := by
  have hz : ∀ n : ℤ, IsZero ((@DerivedCategory.homologyFunctor _ _ _
      (HasDerivedCategory.standard _) n).obj
        ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj) ↔
      IsZero ((DerivedCategory.homologyFunctor ((BigFppfOver.toScheme B S hS).obj T).Modules n).obj
        M.obj) := fun n =>
    ⟨fun h => (isZero_representedZariskiPullback_iff T _ (M.property n)).1
        (h.of_iso (representedDualityHomologyIso T M n).symm),
      fun h => ((isZero_representedZariskiPullback_iff T _ (M.property n)).2 h).of_iso
        (representedDualityHomologyIso T M n)⟩
  have hc : ∀ n : ℤ, Spaces.coh (representedSpace T) ((@DerivedCategory.homologyFunctor _ _ _
      (HasDerivedCategory.standard _) n).obj
        ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj) ↔
      _root_.SheafOfModules.IsCoherent
        ((DerivedCategory.homologyFunctor ((BigFppfOver.toScheme B S hS).obj T).Modules n).obj
          M.obj) := fun n =>
    ⟨fun h => (coh_representedZariskiPullback_iff T _ (M.property n)).1
        (coh_of_iso (representedDualityHomologyIso T M n) h),
      fun h => coh_of_iso (representedDualityHomologyIso T M n).symm
        ((coh_representedZariskiPullback_iff T _ (M.property n)).2 h)⟩
  exact and_congr (exists_congr fun n₀ => forall_congr' fun n => forall_congr' fun _ => hz n)
    (forall_congr' hc)

/-- **`p^×` preserves `D^+_coh` for a proper morphism of represented spaces** (a step of GL26
`lem:upper_shriek_coherent_cohomology`): for `g : T' ⟶ T` whose underlying morphism of schemes
`g₀` is proper between Noetherian schemes, the right adjoint of `R(h_g)_*` on `D_qc` (Stacks 0E55)
maps `D^+_coh(h_T)` into `D^+_coh(h_{T'})`.  It corresponds to the scheme-level `g₀^×` under the
equivalences of Stacks 071Q (Stacks 0E6E), which preserves `D^+_Coh` (Stacks 0AU1), and `D^+_coh`
corresponds to `D^+_Coh` (`dplusCoh_representedDuality_iff`). -/
theorem dplusCoh_representedRightAdjoint (hZ : B.Contains (⊤_ Scheme.{u}))
    {T' T : BigFppfOver B S hS}
    (g : T' ⟶ T) [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T')]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [IsProper ((BigFppfOver.toScheme B S hS).map g)]
    (hXqc : IsQuasiCompactSpace B S hS (yoneda.obj T'))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj T'))
    (hYqc : IsQuasiCompactSpace B S hS (yoneda.obj T))
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj T))
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS (representedSpace T).1
      (representedSpace T).2)
    (hE : Spaces.Coherence.DplusCoh (representedSpace T) E.obj) :
    haveI := isLeftAdjoint_quasicoherentDerivedPushforward hZ (representedSpaceMap B S hS g)
      hXqc hXqs hYqs
    Spaces.Coherence.DplusCoh (representedSpace T')
      ((quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g)
          (representedSpaceMap_isQuasiCompact hZ g hXqc hYqs)
          (representedSpaceMap_isQuasiSeparated hZ g hXqs)).rightAdjoint.obj E).obj := by
  let eqT := representedDualityQuasicoherentDerivedEquivalence B S hS T
  let eqT' := representedDualityQuasicoherentDerivedEquivalence B S hS T'
  let M := eqT.inverse.obj E
  have hM : DerivedCategoryB.derivedCategoryBPlus
      (fun N : ((BigFppfOver.toScheme B S hS).obj T).Modules ↦ _root_.SheafOfModules.IsCoherent N)
      M.obj :=
    (dplusCoh_representedDuality_iff T M).1 (dplusCoh_of_iso
      ((ObjectProperty.ι _).mapIso (eqT.counitIso.app E)).symm hE)
  have ha := derivedCategoryBPlus_twistedInverseImage_of_isProper
    ((BigFppfOver.toScheme B S hS).map g) M hM
  have h1 := (dplusCoh_representedDuality_iff T' _).2 ha
  have := isLeftAdjoint_quasicoherentDerivedPushforward hZ (representedSpaceMap B S hS g)
    hXqc hXqs hYqs
  let R := (quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g)
    (representedSpaceMap_isQuasiCompact hZ g hXqc hYqs)
    (representedSpaceMap_isQuasiSeparated hZ g hXqs)).rightAdjoint
  let e :=
    (representedRightAdjointIso hZ g hXqc hXqs hYqc hYqs).app M ≪≫ R.mapIso (eqT.counitIso.app E)
  exact dplusCoh_of_iso ((ObjectProperty.ι _).mapIso e) h1

end Transfer

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.derivedCategoryBPlus_twistedInverseImage_of_isProper
#print axioms RelativeFM.SpacesVerified.Duality.isZero_representedZariskiPullback_iff
#print axioms RelativeFM.SpacesVerified.Duality.coh_iff_isCoherent
#print axioms RelativeFM.SpacesVerified.Duality.coh_representedZariskiPullback_iff
#print axioms RelativeFM.SpacesVerified.Duality.coh_of_iso
#print axioms RelativeFM.SpacesVerified.Duality.dplusCoh_of_iso
#print axioms RelativeFM.SpacesVerified.Duality.dplusCoh_representedDuality_iff
#print axioms RelativeFM.SpacesVerified.Duality.dplusCoh_representedRightAdjoint
