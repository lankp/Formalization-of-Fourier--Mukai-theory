/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Conservative.QuasiAffine
import Spaces.Conservative.QuasiAffineComposition
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactDiagonalQuasiAffine
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.ChangeOfBaseScheme
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineRepresentable
import StacksFrontier.CategoryTheory.Sites.Localization.RelocalizeRepresentable
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineStability
import FourierMukai.Tags.Attribute

/-!
# GL26 Lemma 2.19: morphisms from quasi-affine schemes are quasi-affine

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.2
(`sec:preliminaries_quasi-affine_diagonal`):

* **Lemma 2.19** (`lem:quasi_affine_diagonal`): let `X` be a quasi-separated algebraic space.  Every
  morphism `U ⟶ X` from a quasi-affine scheme is quasi-affine (`isQuasiAffineHom_of_isQuasiAffine`).
  Proved, as stated.

## Proof

GL26: quasi-separated algebraic spaces have quasi-affine diagonal (Stacks 03HK, 05W7, 082J), so
the claim follows from Lemma 2.18 (`lem:quasi-affine_via_diagonal`) applied to `U ⟶ X ⟶ Spec ℤ`.

Here, as in GL26, "quasi-separated" and "quasi-affine scheme" are absolute (Stacks 03BS (3)):
over `Spec ℤ`.  So the argument runs over the base `Spec ℤ` (the terminal scheme, which every big
fppf site contains), along AxiomMath's lower-shriek extension `Λ` from spaces over `S` to spaces
over `Spec ℤ` (Stacks 03I5; `viewOverIntegers` is `Λ` on objects):

1. `ΛX` is an algebraic space over `Spec ℤ` (Stacks 03I4 (3), AxiomMath's
   `isAlgebraicSpace_relocalize`), and so is `ΛU ≅ h_U` (03I4 (2), `relocalizeYonedaIso`).
2. `X` absolutely quasi-separated means that the diagonal of `ΛX` over `Spec ℤ` is quasi-compact;
   it is then quasi-affine (Stacks 02X3, AxiomMath's
   `presheaf_isQuasiAffineHom_diag_of_isQuasiSeparatedOver`: the diagonal is representable,
   separated, locally quasi-finite (02X4), and a separated quasi-finite morphism of schemes is
   quasi-affine (02LR)).  This is the input GL26 takes from 03HK, 05W7 and 082J.
3. `U ⟶ Spec ℤ` is quasi-affine, `U` being a quasi-affine scheme (AxiomMath's
   `isQuasiAffineHom_of_isQuasiAffine`).
4. **Lemma 2.18** over `Spec ℤ` (`Conservative.isQuasiAffineHom_of_comp_of_diagonal`, already proved
   over algebraic spaces) gives that `Λf : ΛU ⟶ ΛX` is quasi-affine.
5. `Λ` reflects the property for the representable morphism `f` (AxiomMath's
   `OverShriek.presheaf_of_presheaf_map_relocalize`; Stacks 03WM (1) ⟺ (2),
   `presheaf_isQuasiAffineHom_iff`), since it does not change underlying morphisms of schemes.

## Rendering

* `X` quasi-separated is AxiomMath's `IsAbsolutelyQuasiSeparated` (Stacks 03BS (3)), at the
  terminal scheme `hZ : B.Contains (⊤_ Scheme)` (always available:
  `BigFppfSite.contains_terminal`).
* A quasi-affine scheme mapping to `X` is an object `U` of the big fppf site over the base
  with `U` quasi-affine (Mathlib's `Scheme.IsQuasiAffine`) and a morphism `f : h_U ⟶ X` of
  algebraic spaces.  Every morphism of schemes to `X` is of this form (its structure morphism to
  `S` is the composite with `X ⟶ S`).
* Quasi-affine morphisms are `Statements.IsQuasiAffineHom` (AxiomMath's `IsQuasiAffineHom`,
  Stacks 03WL).

## Assumptions

None: Stacks 03WN (`Conservative.QuasiAffineCompInput`), used through Lemma 2.18, is discharged in
`Spaces` (`Conservative.quasiAffineComp`, AxiomMath's `IsQuasiAffineHom.comp`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  CategoryTheory.OverShriek

namespace RelativeFM.Spaces.Points

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] isQuasiAffineHom_respectsIso

section Lemma219

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- The morphism `S ⟶ Spec ℤ` of the big fppf site. -/
abbrev toIntegers (hZ : B.Contains (⊤_ Scheme.{u})) : B.obj hS ⟶ B.obj hZ :=
  ⟨terminal.from S⟩

/-- `ΛF`, an algebraic space over `S` viewed over `Spec ℤ` (Stacks 03I4 (3), 03I5). -/
abbrev overIntegers (X : AlgebraicSpaces B S hS) : AlgebraicSpaces B (⊤_ Scheme.{u}) hZ :=
  ⟨(relocalizePresheafFunctor (toIntegers hZ)).obj X.1,
    isAlgebraicSpace_relocalize B (B.obj hS) (B.obj hZ) (toIntegers hZ) X.1 X.2⟩

/-- `Λf` for a morphism `f` of algebraic spaces over `S`. -/
abbrev overIntegersMap {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    overIntegers hZ X ⟶ overIntegers hZ Y :=
  ObjectProperty.homMk ((relocalizePresheafFunctor (toIntegers hZ)).map f.hom)

/-- `Spec ℤ`, the terminal algebraic space over `Spec ℤ`. -/
abbrev integersSpace : AlgebraicSpaces B (⊤_ Scheme.{u}) hZ :=
  yonedaSpace B (⊤_ Scheme.{u}) hZ (Over.mk (𝟙 (B.obj hZ)))

/-- `Spec ℤ` is terminal among algebraic spaces over `Spec ℤ`. -/
theorem isTerminal_integersSpace_hom {F : (BigFppfOver B (⊤_ Scheme.{u}) hZ)ᵒᵖ ⥤ Type u}
    (a b : F ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hZ)))) : a = b :=
  (IsTerminal.isTerminalObj yoneda _ Over.mkIdTerminal).hom_ext a b

/-- The structure morphism `X ⟶ Spec ℤ`. -/
abbrev toIntegersSpace (X : AlgebraicSpaces B (⊤_ Scheme.{u}) hZ) : X ⟶ integersSpace hZ :=
  ObjectProperty.homMk (Space.toYonedaId B (⊤_ Scheme.{u}) hZ X.1)

/-- The quasi-affine property of morphisms of the site over a base `W`, read on underlying
schemes. -/
abbrev qaProp (W : Scheme.{u}) (hW : B.Contains W) : MorphismProperty (BigFppfOver B W hW) :=
  MorphismProperty.inverseImage (@AlgebraicGeometry.IsQuasiAffineHom.{u})
    (BigFppfOver.toScheme B W hW)

/-- Step 2: the diagonal `X ⟶ X ×_{Spec ℤ} X` of an absolutely quasi-separated space is
quasi-affine (Stacks 02X3, from AxiomMath's
`presheaf_isQuasiAffineHom_diag_of_isQuasiSeparatedOver`). -/
theorem isQuasiAffineHom_diagonal_overIntegers {X : AlgebraicSpaces B S hS}
    (hX : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    Statements.IsQuasiAffineHom (pullback.diagonal (toIntegersSpace hZ (overIntegers hZ X))) := by
  set X' := overIntegers hZ X
  set τ := toIntegersSpace hZ X'
  have hdiag : Space.IsQuasiAffineHom B (⊤_ Scheme.{u}) hZ (diag X'.1) :=
    isQuasiAffineHom_of_presheaf
      (presheaf_isQuasiAffineHom_diag_of_isQuasiSeparatedOver B (⊤_ Scheme.{u}) hZ X'.1 X'.2 hX)
  -- the fibre product `X' ×_{Spec ℤ} X'` is the product `X' ⨯ X'`
  have hpb := AlgebraicSpaces.isPullback_hom B (⊤_ Scheme.{u}) hZ
    (IsPullback.of_hasPullback τ τ)
  have hprod : IsPullback (prod.fst : X'.1 ⨯ X'.1 ⟶ X'.1) prod.snd τ.hom τ.hom := by
    have h := IsPullback.of_is_product (prodIsProd X'.1 X'.1)
      (IsTerminal.isTerminalObj yoneda _ Over.mkIdTerminal)
    rw [isTerminal_integersSpace_hom hZ (IsTerminal.from _ X'.1) τ.hom] at h
    exact h
  let e := hpb.isoIsPullback _ _ hprod
  have he : (pullback.diagonal τ).hom ≫ e.hom = diag X'.1 := by
    apply prod.hom_ext
    · rw [Category.assoc, hpb.isoIsPullback_hom_fst]
      simp [diag, ← ObjectProperty.FullSubcategory.comp_hom]
    · rw [Category.assoc, hpb.isoIsPullback_hom_snd]
      simp [diag, ← ObjectProperty.FullSubcategory.comp_hom]
  exact IsQuasiAffineHom.of_isPullback
    (IsPullback.of_horiz_isIso (fst := 𝟙 X'.1) (g := e.hom) ⟨by simp [he]⟩) hdiag

/-- Step 3: for a quasi-affine scheme `U` over `S`, the structure morphism `ΛU ⟶ Spec ℤ` is
quasi-affine. -/
theorem isQuasiAffineHom_toIntegersSpace_of_isQuasiAffine (U : BigFppfOver B S hS)
    (hU : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj U)) :
    Statements.IsQuasiAffineHom (toIntegersSpace hZ (overIntegers hZ (yonedaSpace B S hS U))) := by
  set k := toIntegers (hS := hS) hZ
  let m : (Over.map k).obj U ⟶ Over.mk (𝟙 (B.obj hZ)) := Over.mkIdTerminal.from _
  have hm : AlgebraicGeometry.IsQuasiAffineHom
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).map m) :=
    isQuasiAffineHom_of_isQuasiAffine _ hU
      (inferInstanceAs (IsAffine (⊤_ Scheme.{u})))
  have hpre : (qaProp (⊤_ Scheme.{u}) hZ).presheaf
      ((relocalizeYonedaIso k).hom.app U ≫ yoneda.map m) :=
    (MorphismProperty.cancel_left_of_respectsIso _ _ _).2
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B (⊤_ Scheme.{u}) hZ _ m).2 hm)
  have heq : (toIntegersSpace hZ (overIntegers hZ (yonedaSpace B S hS U))).hom =
      (relocalizeYonedaIso k).hom.app U ≫ yoneda.map m :=
    isTerminal_integersSpace_hom hZ _ _
  change Space.IsQuasiAffineHom B (⊤_ Scheme.{u}) hZ _
  rw [heq]
  exact isQuasiAffineHom_of_presheaf hpre

/-- **Lemma 2.19** (`lem:quasi_affine_diagonal`): let `X` be a quasi-separated algebraic space.
Then every morphism `f : U ⟶ X` from a quasi-affine scheme `U` is quasi-affine.  Proof: Lemma 2.18
over `Spec ℤ`, the diagonal of `X` being quasi-affine (module docstring). -/
@[paper GL26 "lem:quasi_affine_diagonal"]
theorem isQuasiAffineHom_of_isQuasiAffine {X : AlgebraicSpaces B S hS} (hX :
    IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (U : BigFppfOver B S hS) (hU : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj U))
    (f : yonedaSpace B S hS U ⟶ X) : Statements.IsQuasiAffineHom f := by
  set k := toIntegers (hS := hS) hZ
  -- Step 4: `Λf` is quasi-affine, by Lemma 2.18 over `Spec ℤ`.
  have h4 : Statements.IsQuasiAffineHom (overIntegersMap hZ f) :=
    Conservative.isQuasiAffineHom_of_comp_of_diagonal Conservative.quasiAffineComp (overIntegersMap
        hZ f)
      (toIntegersSpace hZ (overIntegers hZ (yonedaSpace B S hS U)))
      (toIntegersSpace hZ (overIntegers hZ X))
      (ObjectProperty.hom_ext _ (isTerminal_integersSpace_hom hZ _ _))
      (isQuasiAffineHom_toIntegersSpace_of_isQuasiAffine hZ U hU)
      (isQuasiAffineHom_diagonal_overIntegers hZ hX)
  -- Step 5: `Λ` reflects quasi-affineness of the representable morphism `f`.
  have _ : HasBinaryProducts (BigFppfOver B S hS) :=
    Over.ConstructProducts.over_binaryProduct_of_pullback
  have hrep : yoneda.relativelyRepresentable f.hom :=
    Functor.relativelyRepresentable.of_diag X.2.diagonal_representable f.hom
  have htop : (MorphismProperty.inverseImage (⊤ : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f.hom :=
    ⟨hrep, fun _ _ _ _ _ _ => trivial⟩
  have hrep' : yoneda.relativelyRepresentable ((relocalizePresheafFunctor k).map f.hom) :=
    (presheaf_map_relocalize k
      (P₁ := MorphismProperty.inverseImage (⊤ : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))
      (P₂ := MorphismProperty.inverseImage (⊤ : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ))
      (fun _ _ => trivial) htop).rep
  have _ : (qaProp (⊤_ Scheme.{u}) hZ).RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  have h5 : (qaProp S hS).presheaf f.hom :=
    presheaf_of_presheaf_map_relocalize k (P₁ := qaProp S hS) (P₂ := qaProp (⊤_ Scheme.{u}) hZ)
      (fun _ hk => hk) hrep (presheaf_isQuasiAffineHom_iff.2 ⟨hrep', h4⟩)
  exact isQuasiAffineHom_of_presheaf h5

end Lemma219

end RelativeFM.Spaces.Points
