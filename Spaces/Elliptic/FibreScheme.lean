/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.Fibration
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
import StacksFrontier.AlgebraicGeometry.Spaces.ProperBaseChange

/-!
# The fibre scheme of a proper morphism is proper

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`).  Reminder 11.2
(`rem:elliptic_fibration`) presents the fibre `Y ×_X Spec k` of an elliptic fibration
`f : Y ⟶ X` as a scheme `W ⟶ Spec k` (`FibreIsScheme`).  This file shows that `W ⟶ Spec k` is a
proper morphism of schemes when `f` is proper.

## Main results

* `isProper_yoneda_map_iff`: a morphism `φ : U ⟶ V` of the site is proper as a morphism of
  algebraic spaces iff the morphism of schemes is proper.  AxiomMath proves this as
  `AlgebraicGeometry.Space.isProper_yoneda_map_iff` (`Spaces/ClopenLiftOverHenselianPair.lean`),
  in a module whose import closure contains `MilnorPatching.Relative`; the proof here is the same,
  from `presheaf_isProper_iff` and `presheaf_yoneda_map_iff`, which are in the `Spaces` closure.
* `isProper_of_fibre`: for `f` proper and a fibre `W ≅ Y ×_X Spec k` over `Spec k`, the morphism
  of schemes `W ⟶ Spec k` is proper (Stacks 04WP, properness is stable under base change).
* `IsEllipticFibration.exists_fibre`: every point of the base of an elliptic fibration has a
  representative `Spec k ⟶ X` whose fibre is a proper `k`-scheme `π : W ⟶ Spec k` with
  `IsGenusOneCurve π`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A morphism of the site is proper iff the morphism of schemes is** (AxiomMath's
`isProper_yoneda_map_iff`, reproved from in-closure results, see the module docstring). -/
theorem isProper_yoneda_map_iff {U V : BigFppfOver B S hS} (φ : U ⟶ V) :
    Space.IsProper B S hS (yoneda.map φ) ↔
      _root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map φ) :=
  (presheaf_isProper_iff B S hS (yoneda.map φ) (isAlgebraicSpace_yoneda B S hS U)
    (isAlgebraicSpace_yoneda B S hS V) (Functor.relativelyRepresentable.map yoneda φ)).trans
    (presheaf_yoneda_map_iff B S hS inferInstance φ)

variable {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}

/-- **The fibre scheme of a proper morphism is proper**: if `f : Y ⟶ X` is proper,
`x : Spec k ⟶ X` is a representative of a point and `e : W ≅ Y ×_X Spec k` identifies the
projection to `Spec k` with `π : W ⟶ Spec k`, then the morphism of schemes `π` is proper
(Stacks 04WP). -/
theorem isProper_of_fibre (hf : IsProperHom f) (x : Representative X) {W : BigFppfOver B S hS}
    (π : W ⟶ x.siteObject B S hS X.1) (e : yoneda.obj W ≅ (pullback f x.hom).1)
    (he : e.hom ≫ (pullback.snd f x.hom).hom = yoneda.map π) :
    _root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map π) := by
  let e' : schemeSpace W ≅ pullback f x.hom := (ObjectProperty.fullyFaithfulι _).preimageIso e
  have he' : e'.hom ≫ pullback.snd f x.hom = schemeSpaceMap π := InducedCategory.hom_ext he
  have hsnd : pullback.snd f x.hom ≫ (Iso.refl x.space).hom = e'.symm.hom ≫ schemeSpaceMap π := by
    rw [Iso.refl_hom, Iso.symm_hom, ← he']
    erw [Category.comp_id, Iso.inv_hom_id_assoc]
  have sq : IsPullback (e'.hom ≫ pullback.fst f x.hom) (schemeSpaceMap π) f x.hom :=
    IsPullback.of_iso (IsPullback.of_hasPullback f x.hom) e'.symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc])
      hsnd (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by rw [Iso.refl_hom, Iso.refl_hom]; erw [Category.comp_id])
  exact (isProper_yoneda_map_iff π).1
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq hf)

/-- **The fibres of an elliptic fibration** (GL26 Reminder 11.2): every point `p ∈ |X|` has a
representative `x : Spec k ⟶ X` and a `k`-scheme `π : W ⟶ Spec k`, identified with
`Y ×_X Spec k`, that is proper with `IsGenusOneCurve π`. -/
theorem IsEllipticFibration.exists_fibre {hZ : B.Contains (⊤_ Scheme.{u})}
    (hf : IsEllipticFibration hZ f) (p : Pts X) :
    ∃ x : Representative X, x.Represents p ∧
      ∃ (W : BigFppfOver B S hS) (π : W ⟶ x.siteObject B S hS X.1)
        (e : yoneda.obj W ≅ (pullback f x.hom).1),
        e.hom ≫ (pullback.snd f x.hom).hom = yoneda.map π ∧
          _root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map π) ∧
            IsGenusOneCurve ((BigFppfOver.toScheme B S hS).map π) := by
  obtain ⟨x, hx, W, π, e, he, hπ⟩ := hf.fibre p
  exact ⟨x, hx, W, π, e, he, isProper_of_fibre hf.isProper x π e he, hπ⟩

end RelativeFM.Spaces.Elliptic
