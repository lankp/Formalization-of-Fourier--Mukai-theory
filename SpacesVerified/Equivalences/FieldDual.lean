/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedSectionsHomology
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RepresentedAffinePushforwardPerfect
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.IntoField

/-!
# Duality over a field

The premise `Spaces.Equivalences.FieldDualStatement` of GL26 Remark 2.6
(`rmk:equivalences_induced`), (3) ⇒ (4) (`Spaces/Equivalences/Perfect.lean`), proved: for a
representative `x : Spec k ⟶ X` of a point, `N ∈ D_qc(Spec k)` and `n ∈ ℤ`, if every morphism
`N ⟶ 𝒪_{Spec k}[n]` is zero then `H^{-n}(N) = 0`.

## Main results

* `fieldDual`: `Equivalences.FieldDualStatement` holds.

## Implementation notes

The proof uses AxiomMath's derived equivalence for the affine object `Spec k` of the site
(Stacks 06Z0), which lies outside the import closure of `Spaces`; hence this file is in
`SpacesVerified`.  With `R = Γ(Spec k)`, a field:

* `N` is the image of `M = RΓ(N) ∈ D(R)` under the fully faithful functor
  `representedAffineDerivedAssociated`, which sends `R[0]` to `𝒪_{Spec k}`; so every morphism
  `M ⟶ R[n]` is zero;
* over the field `R`, `R` is an injective module, so `Hom(M, R[n])` is the dual of `H^{-n}(M)`
  (`DerivedCategory.homologyMapToInjectiveEquiv`), and a vector space with zero dual is zero:
  `H^{-n}(M) = 0`;
* `Γ(H^{-n}(N)) ≅ H^{-n}(M) = 0` (`t`-exactness of `RΓ` on `D_qc`,
  `representedAffineDerivedSectionsHomologyIso`), and `H^{-n}(N)` is quasi-coherent on the
  affine `Spec k`, so it is the associated module of its sections, hence zero.

No boundedness of `N` is assumed.

## References

* GL26, Remark 2.6 (`rmk:equivalences_induced`).
* Stacks Project, tag 06Z0.

## Tags

duality, vector space, derived category, field, affine algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

theorem fieldDual : Equivalences.FieldDualStatement B S hS := by
  intro X x N hN n h
  let U : BigFppfOver B S hS := x.siteObject B S hS X.1
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) :=
    inferInstanceAs (IsAffine (Spec (.of x.carrier)))
  let Φ := representedAffineDerivedAssociated B S hS U
  let adj := representedAffineDerivedAdjunction B S hS U
  let M := (representedAffineDerivedSections B S hS U).obj N
  have hε : IsIso (adj.counit.app N) :=
    isIso_representedAffineDerivedAdjunction_counit_app B S hS U N hN
  let R := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  let i := representedAffineDerivedAssociatedSingleUnitIso B S hS U 0
  have h1 : ∀ f : M ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R))⟦n⟧, f = 0 := by
    intro f
    let Φ' : DerivedCategory (ModuleCat.{u} R) ⥤ D B S hS x.space := Φ
    let ε : Φ'.obj M ≅ N := @asIso _ _ _ _ (adj.counit.app N) hε
    let c : Φ'.obj (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R R))⟦n⟧) ≅ (unitD x.space)⟦n⟧ :=
      (Φ.commShiftIso n).app _ ≪≫ (shiftFunctor (D B S hS x.space) n).mapIso i
    let φ : Φ'.obj M ⟶ Φ'.obj (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R R))⟦n⟧) := Φ.map f
    have hg := h (ε.inv ≫ φ ≫ c.hom)
    have h3 : φ ≫ c.hom = 0 :=
      calc φ ≫ c.hom = ε.hom ≫ (ε.inv ≫ φ ≫ c.hom) := (ε.hom_inv_id_assoc _).symm
        _ = ε.hom ≫ 0 := congrArg _ hg
        _ = 0 := comp_zero
    have hΦ : φ = 0 :=
      calc φ = (φ ≫ c.hom) ≫ c.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = 0 ≫ c.inv := congrArg (· ≫ c.inv) h3
        _ = 0 := zero_comp
    have : Φ'.IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
    have : Φ'.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint Φ'
    have hΦ0 : Φ'.map (0 : M ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R R))⟦n⟧) = 0 := Φ'.map_zero _ _
    exact (representedAffineDerivedAssociatedFullyFaithful B S hS U).map_injective
      (hΦ.trans hΦ0.symm)
  -- Step 2: over the field `R = Γ(Spec k)`, `Hom(H^{-n}(M), R) = 0`, hence `H^{-n}(M) = 0`
  have hR : IsField R := MulEquiv.isField (Field.toIsField x.carrier)
    (Scheme.ΓSpecIso (CommRingCat.of x.carrier)).commRingCatIsoToRingEquiv.toMulEquiv
  let _ : Field R := hR.toField
  let _ : Module.Injective R R := Module.injective_of_isSemisimpleRing R R
  let _ : CategoryTheory.Injective (ModuleCat.of R R) :=
    Module.injective_object_of_injective_module R R
  let e := DerivedCategory.homologyMapToInjectiveEquiv M (ModuleCat.of R R) n
  have h2 : ∀ φ : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-n)).obj M ⟶
      ModuleCat.of R R, φ = 0 := fun φ => by
    have h0 : e.symm φ = 0 := h1 (e.symm φ)
    rw [← e.apply_symm_apply φ, h0, map_zero]
  have hM : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-n)).obj M) := by
    refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun v w => ?_⟩
    have hv : ∀ v : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-n)).obj M, v = 0 :=
      fun v => (Module.forall_dual_apply_eq_zero_iff R v).1 fun ψ =>
        congrArg (fun g => g.hom v) (h2 (ModuleCat.ofHom ψ))
    rw [hv v, hv w]
  -- Step 3: `Γ(H^{-n}(N)) ≅ H^{-n}(M) = 0` (t-exactness of `RΓ` on `D_qc`), and `H^{-n}(N)` is
  -- quasi-coherent on the affine `Spec k`, so it is the associated module of its sections
  let Hn := (DerivedCategory.homologyFunctor
    (Space.Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) (-n)).obj N
  have hΓ : IsZero ((representedAffineSections B S hS U).obj Hn) :=
    hM.of_iso (representedAffineDerivedSectionsHomologyIso B S hS U N hN (-n)).symm
  have hc := isIso_representedAffineAssociatedAdjunction_counit_app B S hS (U := U) Hn (hN (-n))
  have : (representedAffineAssociated B S hS U).IsLeftAdjoint :=
    ⟨_, ⟨representedAffineAssociatedAdjunction B S hS U⟩⟩
  have : (representedAffineAssociated B S hS U).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  exact ((representedAffineAssociated B S hS U).map_isZero hΓ).of_iso
    (@asIso _ _ _ _ ((representedAffineAssociatedAdjunction B S hS U).counit.app Hn) hc).symm

end RelativeFM.SpacesVerified
