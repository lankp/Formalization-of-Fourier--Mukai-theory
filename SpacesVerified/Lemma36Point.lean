/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.InternalHom
import SpacesVerified.LP26Inputs
import SpacesVerified.PerfectLocality
import SpacesVerified.Perfectness
import SpacesVerified.QuasiPerfect
import SpacesVerified.Supported
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHomPushforward

/-!
# GL26 Lemma 3.6, the step at a point: `Hom(Li^*E, 𝒪[m]) = 0` for `m ≫ 0`

Guisado Villalgordo–Lank (GL26), **Lemma 3.6** (`lem:61`), steps 1 and 2 of the proof in
`SpacesVerified/Lemma36.lean`: at a representative `i : Spec k ⟶ X` of a point of a
quasi-separated `X`, if `E` is pseudo-coherent and `ℝ𝓗om(E, Ri_*𝒪) ∈ D^b_qc(X)`, then
`Hom(Li^*E, 𝒪[m]) = 0` for all `m ≫ 0` (`exists_subsingleton_hom_pull_shift_unitD`).  Every input
used is proved in `SpacesVerified`.

## Main results

* `exists_subsingleton_hom_pull_shift_unitD`: The `Hom`s from the derived fibre into shifts of `𝒪`
  vanish in high degrees.
-/
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The `Hom`s from the derived fibre into shifts of `𝒪` vanish in high degrees**, at a
representative `x` of a point of a quasi-separated `X`, when `ℝ𝓗om(E, Rx_*𝒪) ∈ D^b_qc(X)` and
`E` is pseudo-coherent (steps 1 and 2 of the module docstring). -/
theorem exists_subsingleton_hom_pull_shift_unitD (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (x : Representative X) {E : D B S hS X} (hpc : IsPseudoCoherent X E)
    (hG : Dbqc X (sheafHomObj E ((push x.hom).obj (BoxGeneration.unitD x.space)))) :
    ∃ c : ℤ, ∀ m : ℤ, c ≤ m →
      Subsingleton ((pull x.hom).obj E ⟶
        (shiftFunctor (D B S hS x.space) m).obj (BoxGeneration.unitD x.space)) := by
  let K := (pull x.hom).obj E
  let O := BoxGeneration.unitD x.space
  let M := sheafHomObj K O
  have hKpc : IsPseudoCoherent x.space K := pseudoCoherentPullback B S hS x.hom E hpc
  have hOq : Spaces.Dqc x.space O :=
    (QuasiPerfect.structureSheafQc (structureSheafQcoh B S hS) x.space).property
  have hMq : Spaces.Dqc x.space M := tag0A8A B S hS x.space K O
    (Or.inl ⟨hKpc, ⟨⟨0, fun i hi => DerivedCategory.isZero_of_isGE _ 0 i hi
      (hX := DerivedCategory.instIsGEObjSingleFunctor _ _)⟩, hOq⟩⟩)
  let eP := (derivedModulePushforwardSheafHomIso x.hom E).app O
  have hpM : Dbqc X ((push x.hom).obj M) := Perfectness.dbqc_of_iso eP.symm hG
  have hMb : Dbqc x.space M :=
    Perfectness.dbqc_of_dbqc_push (affinePushforwardConservative B S hS)
      (affinePushforwardLE B S hS) (pushforwardGE B S hS) x.hom
      (isAffineHom_representative hZ hXqs x) hMq hpM
  obtain ⟨⟨-, b, -, hb⟩, -⟩ := (Perfectness.dbqc_iff M).1 hMb
  obtain ⟨hsqc, hsqs, -, -⟩ := Supported.nonVacuity_affine_univ
    (affineQuasiSeparatedYoneda B S hS) hZ (x.siteObject B S hS X.1)
    (inferInstanceAs (IsAffine (Spec (.of x.carrier))))
  have hOc : IsCompactObject.{u} (⟨O, hOq⟩ : (Spaces.Dqc x.space).FullSubcategory) :=
    (tag09M8 B S hS hZ x.space hsqc hsqs ⟨O, hOq⟩).2 (isPerfect_unit x.space)
  obtain ⟨N, hN⟩ := tag09MB B S hS hZ x.space hsqc hsqs ⟨O, hOq⟩ hOc
  refine ⟨b + N, fun m hm => ?_⟩
  -- `Hom(𝒪, M[m]) = 0`
  have := hb
  have hMm : (M⟦m⟧).IsLE (b - m) := DerivedCategory.TStructure.t.isLE_shift M b m (b - m)
    (by omega)
  have hMN : (M⟦m⟧).IsLE (-N) := DerivedCategory.TStructure.t.isLE_of_le _ (b - m) (-N)
    (by omega)
  have h0 : ∀ g : O ⟶ M⟦m⟧, g = 0 := fun g =>
    hN _ (LP26.qcohDerived_shift x.space hMq m) hMN g
  -- `Hom(𝒪[-m], M) = 0`
  have h1 : Subsingleton (O⟦-m⟧ ⟶ M) := ⟨fun g₁ g₂ => by
    have hinj := (shiftFunctor (D B S hS x.space) m).map_injective (a₁ := g₁) (a₂ := g₂)
    apply hinj
    let e : O⟦-m⟧⟦m⟧ ≅ O := (shiftFunctorCompIsoId _ (-m) m (by omega)).app O
    rw [← cancel_epi e.inv]
    rw [h0 (e.inv ≫ g₁⟦m⟧'), h0 (e.inv ≫ g₂⟦m⟧')]⟩
  let T := shiftFunctor (D B S hS x.space) (-m)
  have hT : ∀ f₁ f₂ : K ⟶ (shiftFunctor (D B S hS x.space) m).obj O,
      T.map f₁ = T.map f₂ → f₁ = f₂ := fun _ _ h => T.map_injective h
  -- `Hom(K[-m], 𝒪) ≅ Hom(𝒪[-m], M)` by tensor/hom
  let _ : ((tensor x.space).flip.obj K).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS x.space).commShift_left K
  let e₁ : tensorObj (O⟦-m⟧) K ≅ K⟦-m⟧ :=
    (((tensor x.space).flip.obj K).commShiftIso (-m)).app O ≪≫
      (shiftFunctor _ (-m)).mapIso (BoxGeneration.leftUnitIso K)
  let eq : (K⟦-m⟧ ⟶ O) ≃ (O⟦-m⟧ ⟶ M) :=
    (e₁.homCongr (Iso.refl O)).symm.trans ((tensorSheafHomAdj K).homEquiv _ _)
  have h2 : Subsingleton (K⟦-m⟧ ⟶ O) := eq.subsingleton
  -- `Hom(K, 𝒪[m]) ↪ Hom(K[-m], 𝒪)`
  refine ⟨fun f₁ f₂ => ?_⟩
  let e' : T.obj (O⟦m⟧) ≅ O := (shiftFunctorCompIsoId (D B S hS x.space) m (-m) (by omega)).app O
  have h3 : T.map f₁ ≫ e'.hom = T.map f₂ ≫ e'.hom := h2.elim _ _
  have h4 : T.map f₁ = T.map f₂ := (Iso.cancel_iso_hom_right _ _ e').1 h3
  exact hT f₁ f₂ h4

end RelativeFM.SpacesVerified
