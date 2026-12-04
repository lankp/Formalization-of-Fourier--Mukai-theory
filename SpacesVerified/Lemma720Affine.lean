/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Lemma102
import SpacesVerified.Mates
import SpacesVerified.Perfectness
import SpacesVerified.Supported
import SpacesVerified.Discharge
import StacksFrontier.AlgebraicGeometry.Perfect.TorIndependence
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedModulePushforwardLeftTExact
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAffineDerivedPushforward
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAffineTorAmplitude
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackLocallyFree
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTorObj

/-!
# GL26 Lemma 7.20, (1) ⟹ (3), the affine case, unconditional

Guisado Villalgordo–Lank (GL26), **Lemma 7.20** (`lem:characterize_tor-independence`),
(1) ⟹ (3), affine case (Lipman, Lemma 3.10.3.1): `affineLipman_unconditional` proves
`Spaces.Mates.AffineLipmanStatement hZ h08F4 h08FA` (`Spaces/Mates/TorConverse.lean`) with 08F4
and 08FA discharged.  For affine `U₀ ⟶ W₀ ⟵ V₀` with rings `A ⟵ R ⟶ C` and a fibered square
`X' ⟶ U, X' ⟶ V` over `W` of represented spaces, if `θ` is invertible at `𝒪_U` then
`Tor_i^R(A, C) = 0` for `i > 0`.

## Main results

* `torIndependent_of_isZero_homology`: Tor independence from the cohomology of a derived base
  change..
* `torIndependent_congr`: `Algebra.TorIndependent` along equal structure maps.
* `pushedRing`: `Γ(U₀, 𝒪)` as a `Γ(W₀, 𝒪)`-module, placed in degree `0`.
* `pushStructureIso`: `R(uw)_*𝒪_U ≅ Φ_R(A[0])`.
* `appLE_top_top`: The ring map `Γ(W₀) ⟶ Γ(U₀)` of the statement (`appLE ⊤ ⊤`) is `appTop`.
* `theta_source_eq`: The source of `θ` at `𝒪_U`, as an object of `D(𝒪_V)`.
* `theta_target_eq`: The target of `θ` at `𝒪_U`, as an object of `D(𝒪_V)`.
* `isZero_homology_of_iso`: The geometric step of the affine case (Lipman, Lemma 3.10.3.1).
* `affineLipman_unconditional`: The affine case of Lemma 7.20, (1) ⟹ (3)
  (`lem:characterize_tor-independence`; Lipman, Lemma 3.10.3.1).
* `affineLipman_nonVacuity`: Non-vacuity of the affine case of Lemma 7.20, (1) ⟹ (3).

## Proof (Lipman's)

1. The source: `R(uw)_*𝒪_U ≅ Φ_R(A[0])` (`pushStructureIso`: the affine pushforward, AxiomMath's
   `isIso_representedAffineTransportUnit`, `representedAffineDerivedAssociatedSingleUnitIso`), and
   `L(vw)^*Φ_R(A[0]) ≅ Φ_C(A[0] ⊗ᴸ_R C)` (AxiomMath's `representedAffineDerivedBaseChangeIso`).
2. The target: `Rp'_* L(q')^*𝒪_U ≅ Rp'_*𝒪_{X'}` lies in `D^{≥ 0}` (`Rp'_*` is left t-exact,
   AxiomMath's `isGE_derivedModulePushforward_obj_of_isGE`).  This replaces the brief's step 3
   (`X'` affine, `Rp'_*𝒪_{X'}` concentrated in degree 0): only the vanishing in negative degrees
   is used.
3. So `Φ_C(A[0] ⊗ᴸ_R C)` has no cohomology in negative degrees, hence neither has `A[0] ⊗ᴸ_R C`
   (`isZero_representedAffineAssociated_obj_iff`), i.e. `Tor_i^R(C, A) = 0` for `i > 0`
   (AxiomMath's `RingTheory.TorIndependence.derivedExtensionSingleIsoTor`), and Tor is symmetric
   (`Algebra.TorIndependent.symm`, Stacks 00M3): `torIndependent_of_isZero_homology`.

The algebras of the statement are given by `appLE ⊤ ⊤`, which is `appTop` (`appLE_top_top`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Lemma720Affine

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Algebra

open CochainComplex.DerivedExtensionScalars

/-- **Tor independence from the cohomology of a derived base change.**  For ring maps
`a : R → A`, `c : R → C`, if `Hⁱ(A[0] ⊗ᴸ_R C) = 0` for `i < 0`, then `Tor_i^R(A, C) = 0` for
`i > 0` (AxiomMath's `RingTheory.TorIndependence.derivedExtensionSingleIsoTor`:
`H^{-i}(A[0] ⊗ᴸ_R C) ≅ Tor_i^R(C, A)`, and the symmetry of Tor, Stacks 00M3). -/
theorem torIndependent_of_isZero_homology {R A C : Type u} [CommRing R] [CommRing A]
    [CommRing C] (a : R →+* A) (c : R →+* C)
    (h : ∀ i : ℕ, 0 < i → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (-(i : ℤ))).obj
      ((totalDerivedExtensionScalars.{u, u, u} c).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          ((ModuleCat.restrictScalars.{u, u, u} a).obj (ModuleCat.of A A)))))) :
    letI := a.toAlgebra
    letI := c.toAlgebra
    Algebra.TorIndependent R A C := by
  let _ := a.toAlgebra
  let _ := c.toAlgebra
  refine Algebra.TorIndependent.symm fun p hp => ?_
  have e := (RingTheory.TorIndependence.derivedExtensionSingleIsoTor (R := R) (R' := C) p).app
    (ModuleCat.of R A)
  exact ((ModuleCat.restrictScalars.{u, u, u} (algebraMap R C)).map_isZero (h p hp)).of_iso e.symm

/-- `Algebra.TorIndependent` along equal structure maps. -/
theorem torIndependent_congr {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
    {a a' : R →+* A} {c c' : R →+* C} (ha : a = a') (hc : c = c')
    (h : letI := a.toAlgebra
      letI := c.toAlgebra
      Algebra.TorIndependent R A C) :
    letI := a'.toAlgebra
    letI := c'.toAlgebra
    Algebra.TorIndependent R A C := by
  subst ha hc
  exact h

end Algebra

/-! ### The affine pushforward of the structure sheaf -/

section Push

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U₀ W₀ : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)] [IsAffine ((BigFppfOver.toScheme B S hS).obj
      U₀)]

/-- `Γ(U₀, 𝒪)` as a `Γ(W₀, 𝒪)`-module, placed in degree `0`. -/
abbrev pushedRing (uw : U₀ ⟶ W₀) : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S
    hS).obj W₀, ⊤)) :=
  (DerivedCategory.singleFunctor _ 0).obj ((ModuleCat.restrictScalars.{u, u, u}
    (representedAffineCommRingCatHom B S hS uw).hom).obj
      (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) Γ((BigFppfOver.toScheme B S hS).obj
          U₀, ⊤)))

/-- **`R(uw)_*𝒪_U ≅ Φ_R(A[0])`** for a morphism `uw : U₀ ⟶ W₀` of affine objects, `A = Γ(U₀, 𝒪)`
read over `R = Γ(W₀, 𝒪)` (the affine pushforward: AxiomMath's `isIso_representedAffineTransportUnit`
and `representedAffineDerivedAssociatedSingleUnitIso`, as in the proof of AxiomMath's
`hasFiniteTorDimension_derivedPushforward_structureDerived_representedSpaceMap`). -/
def pushStructureIso (uw : U₀ ⟶ W₀) :
    (representedAffineDerivedAssociated B S hS W₀).obj (pushedRing uw) ≅
      (smallEtaleDerivedModulePushforward B S hS (representedSpaceMap B S hS uw)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (structureModule ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩)) :=
  have hg : IsAffineHom B S hS (representedSpaceMap B S hS uw).hom :=
    isAffineHom_of_isAffineSpace B S hS _ (isAffineSpace_yoneda B S hS U₀ inferInstance)
      (isAffineSpace_yoneda B S hS W₀ inferInstance)
  have hT := isIso_representedAffineTransportUnit B S hS uw hg
    ((DerivedCategory.singleFunctor
        (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)) 0).obj
      (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)))
  (representedAffineDerivedAssociated B S hS W₀).mapIso
      (((ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS
          uw).hom).mapDerivedCategorySingleFunctor 0).app
          _).symm ≪≫
    @asIso _ _ _ _ (representedAffineTransportUnit B S hS uw _) hT ≪≫
    (smallEtaleDerivedModulePushforward B S hS (representedSpaceMap B S hS uw)).mapIso
      (representedAffineDerivedAssociatedSingleUnitIso B S hS U₀ 0)

end Push

/-! ### The affine case of Lemma 7.20, (1) ⟹ (3) -/

section Main

open CochainComplex.DerivedExtensionScalars RelativeFM.Spaces RelativeFM.Spaces.Mates

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The ring map `Γ(W₀) ⟶ Γ(U₀)` of the statement (`appLE ⊤ ⊤`) is `appTop`. -/
theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_top = f.appTop := by
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

/-- The source of `θ` at `𝒪_U`, as an object of `D(𝒪_V)`. -/
theorem theta_source_eq (hZ : B.Contains (⊤_ Scheme.{u})) {U₀ V₀ W₀ : BigFppfOver B S hS}
    (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    (hU : IsQcqs hZ (Supported.representedSpace U₀))
    (hV : IsQcqs hZ (Supported.representedSpace V₀))
    (hW : IsQcqs hZ (Supported.representedSpace W₀)) :
    (ObjectProperty.ι _).obj
      (((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).push
        (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map uw)) :
          (⟨Supported.representedSpace U₀, hU⟩ : Sp B S hS hZ) ⟶ ⟨Supported.representedSpace W₀,
              hW⟩) ⋙
        (dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull
        (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map vw)) :
          (⟨Supported.representedSpace V₀, hV⟩ : Sp B S hS hZ) ⟶ ⟨Supported.representedSpace W₀,
              hW⟩)).obj
        (structureQc hZ (tag08F4 B S hS) (tag08FA B S hS) _)) =
    (Spaces.pull (representedSpaceMap B S hS vw)).obj
      ((Spaces.push (representedSpaceMap B S hS uw)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (structureModule ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩))) := rfl

/-- The target of `θ` at `𝒪_U`, as an object of `D(𝒪_V)`. -/
theorem theta_target_eq (hZ : B.Contains (⊤_ Scheme.{u})) {U₀ V₀ : BigFppfOver B S hS}
    (hU : IsQcqs hZ (Supported.representedSpace U₀))
    (hV : IsQcqs hZ (Supported.representedSpace V₀)) {X' : Sp B S hS hZ}
    (p' : X' ⟶ ⟨Supported.representedSpace V₀, hV⟩)
    (q' : X' ⟶ ⟨Supported.representedSpace U₀, hU⟩) :
    (ObjectProperty.ι _).obj
        (((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).pull q' ⋙
          (dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).push p').obj
            (structureQc hZ (tag08F4 B S hS) (tag08FA B S hS) _)) =
      (Spaces.push p'.hom).obj ((Spaces.pull q'.hom).obj (Kernels.structureObj _)) := rfl

/-- **The geometric step of the affine case** (Lipman, Lemma 3.10.3.1): if the source and the
target of `θ` at `𝒪_U` are isomorphic, then `Hⁱ(A[0] ⊗ᴸ_R C) = 0` for `i < 0`.  The target
`Rp'_* L(q')^*𝒪_U ≅ Rp'_*𝒪_{X'}` has no
cohomology in negative degrees (`Rp'_*` is left t-exact, AxiomMath's
`isGE_derivedModulePushforward_obj_of_isGE`), and the source is
`L(vw)^* R(uw)_*𝒪_U ≅ L(vw)^* Φ_R(A[0]) ≅ Φ_C(A[0] ⊗ᴸ_R C)` (`pushStructureIso`, AxiomMath's
`representedAffineDerivedBaseChangeIso`); `Φ_C` reflects the vanishing of cohomology. -/
theorem isZero_homology_of_iso {U₀ V₀ W₀ : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)]
    (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀) {X' : AlgebraicSpaces B S hS}
    (p' : X' ⟶ Supported.representedSpace V₀) (q' : X' ⟶ Supported.representedSpace U₀)
    (e : (Spaces.pull (representedSpaceMap B S hS vw)).obj
        ((Spaces.push (representedSpaceMap B S hS uw)).obj
          ((DerivedCategory.singleFunctor _ 0).obj
            (structureModule ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩))) ≅
      (Spaces.push p').obj ((Spaces.pull q').obj (Kernels.structureObj _)))
    (i : ℕ) (hi : 0 < i) :
    IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤)) (-(i : ℤ))).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (representedAffineCommRingCatHom B S hS vw).hom).functor.obj (pushedRing uw))) := by
  have hq : ((Spaces.pull q').obj (Kernels.structureObj _)).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso (smallEtaleDerivedModulePullbackUnitIso q').symm 0
  have ht : ((Spaces.push p').obj ((Spaces.pull q').obj (Kernels.structureObj _))).IsGE 0 :=
    isGE_derivedModulePushforward_obj_of_isGE B S hS p' _ 0 hq
  let e₂ : (representedAffineDerivedAssociated B S hS V₀).obj
      ((totalDerivedExtensionScalars.{u, u, u}
        (representedAffineCommRingCatHom B S hS vw).hom).functor.obj (pushedRing uw)) ≅
      (Spaces.pull (representedSpaceMap B S hS vw)).obj
        ((Spaces.push (representedSpaceMap B S hS uw)).obj
          ((DerivedCategory.singleFunctor _ 0).obj
            (structureModule ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩))) :=
    ((representedAffineDerivedBaseChangeIso B S hS vw).app (pushedRing uw)).symm ≪≫
      (Spaces.pull (representedSpaceMap B S hS vw)).mapIso (pushStructureIso uw)
  have hge := DerivedCategory.TStructure.t.isGE_of_iso (e₂ ≪≫ e).symm 0
  have hz := DerivedCategory.isZero_of_isGE _ 0 (-(i : ℤ)) (by omega) (hX := hge)
  have e₄ := ((representedAffineAssociated B S hS V₀).mapDerivedCategoryHomologyIso
    (-(i : ℤ))).app ((totalDerivedExtensionScalars.{u, u, u}
        (representedAffineCommRingCatHom B S hS vw).hom).functor.obj (pushedRing uw))
  exact (isZero_representedAffineAssociated_obj_iff B S hS _ _).1 (e₄.isZero_iff.1 hz)

/-- **The affine case of Lemma 7.20, (1) ⟹ (3)** (`lem:characterize_tor-independence`; Lipman,
Lemma 3.10.3.1), unconditional: `Spaces.Mates.AffineLipmanStatement` with 08F4, 08FA proved.
If `θ` is invertible at `𝒪_U`, then `Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for `i > 0`
(`isZero_homology_of_iso`, `torIndependent_of_isZero_homology`). -/
theorem affineLipman_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) :
    AffineLipmanStatement hZ (tag08F4 B S hS) (tag08FA B S hS) := by
  intro U₀ V₀ W₀ _ _ _ uw vw hU hV hW pu qv hpu hqv X' p' q' sq hθ
  obtain rfl : pu = ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map uw)) :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hpu)
  obtain rfl : qv = ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map vw)) :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hqv)
  have e := eqToIso (theta_source_eq hZ uw vw hU hV hW).symm ≪≫
    (ObjectProperty.ι _).mapIso (@asIso _ _ _ _ _ hθ) ≪≫ eqToIso (theta_target_eq hZ hU hV p' q')
  have h := torIndependent_of_isZero_homology (representedAffineCommRingCatHom B S hS uw).hom
    (representedAffineCommRingCatHom B S hS vw).hom
    (isZero_homology_of_iso uw vw p'.hom q'.hom e)
  exact torIndependent_congr (congrArg CommRingCat.Hom.hom (appLE_top_top _).symm)
    (congrArg CommRingCat.Hom.hom (appLE_top_top _).symm) h

/-- **Non-vacuity of the affine case of Lemma 7.20, (1) ⟹ (3)**: for every affine object `T₀` of
the site, the identity square on `h_{T₀}` satisfies all hypotheses of
`AffineLipmanStatement` (`h_{T₀}` is quasi-compact and quasi-separated, the square is fibered, and
`θ` is invertible there by Lemma 7.20, (3) ⟹ (1), the identity being flat). -/
theorem affineLipman_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) (T₀ : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)] :
    ∃ (hT : IsQcqs hZ (Supported.representedSpace T₀))
      (sq : IsPullback ((𝟙 _ : (⟨Supported.representedSpace T₀, hT⟩ : Sp B S hS hZ) ⟶
          ⟨Supported.representedSpace T₀, hT⟩)).hom
        ((𝟙 _ : (⟨Supported.representedSpace T₀, hT⟩ : Sp B S hS hZ) ⟶ ⟨Supported.representedSpace
            T₀, hT⟩)).hom
        (ObjectProperty.homMk (yoneda.map (𝟙 T₀)) :
          Supported.representedSpace T₀ ⟶ Supported.representedSpace T₀)
        (ObjectProperty.homMk (yoneda.map (𝟙 T₀)) :
          Supported.representedSpace T₀ ⟶ Supported.representedSpace T₀)),
      IsIso (((dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
        (p := (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map (𝟙 T₀))) :
          (⟨Supported.representedSpace T₀, hT⟩ : Sp B S hS hZ) ⟶ ⟨Supported.representedSpace T₀,
              hT⟩))
        (q := (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map (𝟙 T₀))) :
          (⟨Supported.representedSpace T₀, hT⟩ : Sp B S hS hZ) ⟶ ⟨Supported.representedSpace T₀,
              hT⟩))
        (commSq_of_isPullback sq)).app (structureQc hZ (tag08F4 B S hS) (tag08FA B S hS) _)) := by
  obtain ⟨hqc, hqs, -, -⟩ := Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS)
    hZ T₀ inferInstance
  have hp : (ObjectProperty.homMk (yoneda.map (𝟙 T₀)) :
      Supported.representedSpace T₀ ⟶ Supported.representedSpace T₀) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (yoneda.map_id T₀)
  have sq : IsPullback ((𝟙 _ : (⟨Supported.representedSpace T₀, ⟨hqc, hqs⟩⟩ : Sp B S hS hZ) ⟶
      ⟨Supported.representedSpace T₀, ⟨hqc, hqs⟩⟩)).hom
      ((𝟙 _ : (⟨Supported.representedSpace T₀, ⟨hqc, hqs⟩⟩ : Sp B S hS hZ) ⟶
          ⟨Supported.representedSpace T₀, ⟨hqc, hqs⟩⟩)).hom
      (ObjectProperty.homMk (yoneda.map (𝟙 T₀)) :
        Supported.representedSpace T₀ ⟶ Supported.representedSpace T₀)
      (ObjectProperty.homMk (yoneda.map (𝟙 T₀)) :
        Supported.representedSpace T₀ ⟶ Supported.representedSpace T₀) := by
    rw [hp]
    exact IsPullback.id_vert _
  have hTor : TorIndep
      (ObjectProperty.homMk (yoneda.map (𝟙 T₀)) :
        Supported.representedSpace T₀ ⟶ Supported.representedSpace T₀)
      (ObjectProperty.homMk (yoneda.map (𝟙 T₀)) :
        Supported.representedSpace T₀ ⟶ Supported.representedSpace T₀) := by
    rw [hp]
    exact torIndependentOfFlat B S hS _ _
      (isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS (𝟙 (Supported.representedSpace T₀).1)))
  have hθ := isIso_theta_of_torIndep_unconditional (hZ := hZ)
    (p := (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map (𝟙 T₀))) :
      (⟨Supported.representedSpace T₀, ⟨hqc, hqs⟩⟩ : Sp B S hS hZ) ⟶
        ⟨Supported.representedSpace T₀, ⟨hqc, hqs⟩⟩))
    (q := (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map (𝟙 T₀))) :
      (⟨Supported.representedSpace T₀, ⟨hqc, hqs⟩⟩ : Sp B S hS hZ) ⟶
        ⟨Supported.representedSpace T₀, ⟨hqc, hqs⟩⟩))
    (p' := 𝟙 _) (q' := 𝟙 _) sq hTor
  exact ⟨⟨hqc, hqs⟩, sq, NatIso.isIso_app_of_isIso _ _⟩

end Main

end RelativeFM.SpacesVerified.Lemma720Affine
