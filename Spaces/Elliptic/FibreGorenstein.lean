/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.FibreScheme
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Gorenstein.Locus
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Gorenstein.EtaleCharts
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Gorenstein.Invariance
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinMorphisms.OverAField
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Fibre

/-!
# The fibre scheme of a Gorenstein morphism is Gorenstein

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the fibre statement is applied to the
fibre of an elliptic fibration `f : Y ⟶ X` (Reminder 11.2, `rem:elliptic_fibration`), which must be
a Gorenstein curve.  For `f` proper and Gorenstein (Stacks 0E14) with Noetherian target, and a
representative `x : Spec k ⟶ X` whose fibre `Y ×_X Spec k` is a scheme `W` over `k`, the scheme
`W` is Gorenstein (Stacks 0AWW): every local ring of `W` is Gorenstein (`isGorenstein_of_fibre`).

## Proof

`f` is flat (every point is a flat point, Stacks 0E14) and locally of finite presentation (Stacks
06G4: proper, hence of finite type and quasi-separated, into a locally Noetherian space).  For
such a morphism the Gorenstein locus commutes with arbitrary base change (Stacks 0E19, AxiomMath's
`Space.isGorensteinAt_pullback_locus`); `Spec k ⟶ X` is not locally of finite type, which is why
the base change of Gorenstein morphisms along morphisms locally of finite type does not suffice.
So the base change `Y ×_X Spec k ⟶ Spec k` is Gorenstein at every point, hence so is the morphism
`W ⟶ Spec k` of represented presheaves (`Space.isGorensteinAt_iso_iff`), hence so is the morphism
of schemes (`Space.isGorensteinAt_yoneda_iff`; every point of `W` comes from a field-valued point,
`Space.schemePointRepresentative_point`), and a scheme over a field is Gorenstein exactly when its
structure morphism is (`Scheme.Hom.isGorenstein_iff_isGorenstein_of_field`, Stacks 0C04, 0C05).
All AxiomMath results used are in the `Spaces` import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}

-- the pullbacks of presheaves are those of AxiomMath's statement of Stacks 0E19
attribute [local instance high] hasPullback_presheaf_GorensteinLocus

/-- **The fibre scheme of a proper Gorenstein morphism is Gorenstein**: for `f : Y ⟶ X` proper and
Gorenstein with `X` Noetherian, a representative `x : Spec k ⟶ X` and an identification
`e : W ≅ Y ×_X Spec k` of the projection to `Spec k` with `π : W ⟶ Spec k`, the scheme `W` is
Gorenstein (Stacks 0AWW, 0E19). -/
theorem isGorenstein_of_fibre {hZ : B.Contains (⊤_ Scheme.{u})} (hX : IsNoetherianSpace hZ X)
    (hf : IsProperHom f) (hG : IsGorensteinHom f) (x : Representative X)
    {W : BigFppfOver B S hS} (π : W ⟶ x.siteObject B S hS X.1)
    (e : yoneda.obj W ≅ (pullback f x.hom).1)
    (he : e.hom ≫ (pullback.snd f x.hom).hom = yoneda.map π) :
    AlgebraicGeometry.IsGorenstein ((BigFppfOver.toScheme B S hS).obj W) := by
  have hflat : IsFlat B S hS f.hom := (isFlat_iff_forall_isFlatAt B S hS f.hom).2 fun y => (hG y).1
  have hlfp : IsLocallyOfFinitePresentation B S hS f.hom :=
    (isFinitePresentation_of_isFiniteType B S hS Y.2 X.2 f.hom hX.2.2 hf.2.1
      (isQuasiSeparated_of_isSeparated B S hS hf.1)).1
  -- the base change `Y ×_X Spec k ⟶ Spec k` is Gorenstein at every point (Stacks 0E19)
  have hbc : ∀ p, IsGorensteinAt B S hS (pullback.snd f.hom x.hom.hom) p := fun p => by
    have h := Set.ext_iff.1 (isGorensteinAt_pullback_locus B S hS f x.hom hflat hlfp) p
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq] at h
    exact h.2 (hG _)
  -- transport to `π : W ⟶ Spec k` along `e`
  let sq := AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f x.hom)
  let e' : yoneda.obj W ≅ pullback f.hom x.hom.hom := e ≪≫ sq.isoPullback
  have hcomm : e'.hom ≫ pullback.snd f.hom x.hom.hom = yoneda.map π ≫ (Iso.refl _).hom := by
    rw [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_snd, he, Iso.refl_hom,
      Category.comp_id]
  have hπ : ∀ p, IsGorensteinAt B S hS (yoneda.map π) p := fun p =>
    (isGorensteinAt_iso_iff B S hS e' (Iso.refl _) (yoneda.map π) _ hcomm p).2 (hbc _)
  -- to the morphism of schemes, and to the scheme
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map π) := by
    have := isProper_of_fibre hf x π e he
    infer_instance
  have hfib : ∀ y, IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map π).fiber y) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType _
  have hsch : ((BigFppfOver.toScheme B S hS).map π).IsGorenstein hfib := fun w => by
    have h := (isGorensteinAt_yoneda_iff B S hS W _ π hfib
      (schemePointRepresentative B S hS W w)).1 (hπ _)
    rwa [schemePointRepresentative_point] at h
  have : Flat ((BigFppfOver.toScheme B S hS).map π) :=
    (flat_iff_forall_isFlatAt _).2 fun w => (hsch w).1
  exact (Scheme.Hom.isGorenstein_iff_isGorenstein_of_field x.carrier _ hfib).1 hsch

end RelativeFM.Spaces.Elliptic
