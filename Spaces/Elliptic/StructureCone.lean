/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Kernels.Basic
import Spaces.Mates.Inputs
import Spaces.Elliptic.Inputs

/-!
# The cone of `𝒪 ⟶ Rg_*𝒪` and its base change along a Tor independent square

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11
(`sec:autoequivalence`).  GL26 works with the cone `C_f` of the unit
`𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y` (Lemma 11.1, `lem:ideal_sheaf_relatively_perfect`) and with the ideal
sheaf `𝓘_{Δ_f} = C_f[-1]` of the diagonal (proof of Theorem 1.7,
`thm:elliptic_fibration_autoequivalence`: "`𝓘_{Δ_f}` is the negative shift of the cone of the unit
`𝒪_{Y ×_X Y} → R(Δ_f)_*𝒪_Y`"), and with its base change (Proposition 11.4,
`prop:derived_pullback_ideal_sheaf`).  This file sets up these objects for an arbitrary morphism
`g : X ⟶ Y` of algebraic spaces and proves the base-change statement in that generality.

## Main definitions

* `structureUnit g : 𝒪_Y ⟶ Rg_*𝒪_X`: the unit of `Lg^* ⊣ Rg_*` at `𝒪_Y`, followed by
  `Rg_*(Lg^*𝒪_Y ≅ 𝒪_X)`;
* `structureCone g`: a cone of `structureUnit g`, with its distinguished triangle
  `𝒪_Y ⟶ Rg_*𝒪_X ⟶ structureCone g ⟶ 𝒪_Y[1]` (`structureConeTriangle_distinguished`).

## Main result

* `nonempty_pull_structureCone_iso`: for a cartesian square `g' ≫ f = f' ≫ g` of algebraic spaces
  with `f` quasi-compact and quasi-separated and `X`, `Y'` Tor independent over `Y`,
  `Lg^* C_f ≅ C_{f'}`.

## Proof

`Lg^*` is exact, so it maps the triangle of `C_f` to a distinguished triangle
`Lg^*𝒪_Y ⟶ Lg^*Rf_*𝒪_X ⟶ Lg^*C_f ⟶`.  Its first two terms are identified with those of the
triangle of `C_{f'}` by `Lg^*𝒪_Y ≅ 𝒪_{Y'}` and by the base change map
`Lg^*Rf_*𝒪_X ⟶ Rf'_*L(g')^*𝒪_X ≅ Rf'_*𝒪_{X'}`, an isomorphism by Stacks 08IR (Tor independent base
change, `Mates.Tag08IRInput`; `𝒪_X ∈ D_qc`).  The square of these identifications with the two
units commutes (`structureUnit_baseChange`): the base change map is the mate of the composition
isomorphisms of `L(-)^*` (Mathlib's `unit_mateEquiv`), and the identifications `L(-)^*𝒪 ≅ 𝒪` are
compatible with composition (`PullUnitCompInput`, Stacks 0D6D at `𝒪`).  A morphism of
distinguished triangles that is invertible on two terms is invertible on the third (Mathlib's
`Pretriangulated.exists_iso_of_arrow_iso`).

## Inputs

`Mates.Tag08IRInput` (Stacks 08IR) and `Elliptic.PullUnitCompInput` (Stacks 0D6D at `𝒪`).

## Remark on the cone

A cone of a morphism in a triangulated category is unique up to a non-unique isomorphism;
`structureCone g` is the one chosen by `Classical.choose`, and every statement about it here is
invariant under isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The unit `𝒪_Y ⟶ Rg_*𝒪_X` and its cone -/

section Cone

variable {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)

/-- `Lg^*𝒪_Y ≅ 𝒪_X`: AxiomMath's `smallEtaleDerivedModulePullbackUnitIso`. -/
abbrev pullStructureIso : (pull g).obj (structureObj Y) ≅ structureObj X :=
  smallEtaleDerivedModulePullbackUnitIso g

/-- **The unit `𝒪_Y ⟶ Rg_*𝒪_X`**: the unit of `Lg^* ⊣ Rg_*` at `𝒪_Y`, followed by `Rg_*` of
`Lg^*𝒪_Y ≅ 𝒪_X`.  For `g` the diagonal of `f`, this is GL26's unit
`𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y` (Lemma 11.1). -/
def structureUnit : structureObj Y ⟶ (push g).obj (structureObj X) :=
  (pullPushAdj g).unit.app (structureObj Y) ≫ (push g).map (pullStructureIso g).hom

/-- The existence of a distinguished triangle on `structureUnit g` (axiom TR1). -/
theorem exists_structureCone :
    ∃ (C : D B S hS Y) (v : (push g).obj (structureObj X) ⟶ C) (w : C ⟶ (structureObj Y)⟦(1 : ℤ)⟧),
      Triangle.mk (structureUnit g) v w ∈ distTriang (D B S hS Y) :=
  distinguished_cocone_triangle _

/-- **The cone `C_g` of `𝒪_Y ⟶ Rg_*𝒪_X`** (chosen; unique up to isomorphism). -/
def structureCone : D B S hS Y :=
  (exists_structureCone g).choose

/-- The second morphism `Rg_*𝒪_X ⟶ C_g` of the triangle of `C_g`. -/
def structureConeMor₂ : (push g).obj (structureObj X) ⟶ structureCone g :=
  (exists_structureCone g).choose_spec.choose

/-- The third morphism `C_g ⟶ 𝒪_Y[1]` of the triangle of `C_g`. -/
def structureConeMor₃ : structureCone g ⟶ (structureObj Y)⟦(1 : ℤ)⟧ :=
  (exists_structureCone g).choose_spec.choose_spec.choose

/-- The triangle `𝒪_Y ⟶ Rg_*𝒪_X ⟶ C_g ⟶ 𝒪_Y[1]`. -/
def structureConeTriangle : Triangle (D B S hS Y) :=
  Triangle.mk (structureUnit g) (structureConeMor₂ g) (structureConeMor₃ g)

theorem structureConeTriangle_distinguished :
    structureConeTriangle g ∈ distTriang (D B S hS Y) :=
  (exists_structureCone g).choose_spec.choose_spec.choose_spec

end Cone

/-! ### Base change of the unit -/

section Abstract

variable {A : Type*} {B' : Type*} {A' : Type*} {B'' : Type*} [Category* A] [Category* B']
  [Category* A'] [Category* B''] {Lf : A ⥤ B'} {Rf : B' ⥤ A} {Lf' : A' ⥤ B''} {Rf' : B'' ⥤ A'}
  {Lg : A ⥤ A'} {Lg' : B' ⥤ B''} {Lc : A ⥤ B''}

/-- **The unit followed by the base change map** (for abstract adjunctions; Mathlib's
`unit_mateEquiv` for AxiomMath's `BaseChange.map`, the mate of `eg.hom ≫ ef.inv`): for `M`,
`Lg(η_M) ≫ BaseChange.map (Lf M) = η'_{Lg M} ≫ Rf'((eg.hom ≫ ef.inv)_M)`.  Proved here for
abstract categories, so that the kernel never unfolds the derived categories of the instance. -/
theorem unit_baseChangeMap (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc)
    (ef : Lf ⋙ Lg' ≅ Lc) (M : A) :
    Lg.map (adjf.unit.app M) ≫ Stacks.CategoryTheory.BaseChange.map adjf adjf' eg ef (Lf.obj M) =
      adjf'.unit.app (Lg.obj M) ≫ Rf'.map ((eg.hom ≫ ef.inv).app M) :=
  unit_mateEquiv adjf adjf' (Stacks.CategoryTheory.BaseChange.pullbackComparison eg ef) M

end Abstract

section BaseChange

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X}

/-- Transport of `L(-)^*𝒪 ≅ 𝒪` along an equality of morphisms. -/
theorem eqToHom_app_pullStructureIso {h h' : X' ⟶ Y} (e : h = h') :
    (eqToHom (congrArg (fun f ↦ pull f) e)).app (structureObj Y) ≫ (pullStructureIso h').hom =
      (pullStructureIso h).hom := by
  subst e
  simp

variable (hU : PullUnitCompInput B S hS)
include hU

/-- **The units commute with base change**: for a commutative square `g' ≫ f = f' ≫ g`, the
square formed by `Lg^*` of the unit `𝒪_Y ⟶ Rf_*𝒪_X`, the unit `𝒪_{Y'} ⟶ Rf'_*𝒪_{X'}`,
`Lg^*𝒪_Y ≅ 𝒪_{Y'}` and the base change map followed by `Rf'_*(L(g')^*𝒪_X ≅ 𝒪_{X'})` commutes.
From Mathlib's `unit_mateEquiv` and `PullUnitCompInput` (Stacks 0D6D at `𝒪`). -/
theorem structureUnit_baseChange (w : g' ≫ f = f' ≫ g) :
    (pull g).map (structureUnit f) ≫
        Stacks.CategoryTheory.BaseChange.map (pullPushAdj f) (pullPushAdj f')
          (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) w))
          (structureObj X) ≫ (push f').map (pullStructureIso g').hom =
      (pullStructureIso g).hom ≫ structureUnit f' := by
  -- the unit compatibilities of `L(-)^*𝒪 ≅ 𝒪` with the two composition isomorphisms
  have h₁ : (moduleCompIso f' g).hom.app (structureObj Y) ≫ (pullStructureIso (f' ≫ g)).hom =
      (pull f').map (pullStructureIso g).hom ≫ (pullStructureIso f').hom := hU f' g
  have h₂ : (moduleCompIso g' f).hom.app (structureObj Y) ≫ (pullStructureIso (g' ≫ f)).hom =
      (pull g').map (pullStructureIso f).hom ≫ (pullStructureIso g').hom := hU g' f
  -- the comparison of the two composites, at `𝒪_Y`
  have hc : ((moduleCompIso f' g).hom ≫
        (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)).inv).app (structureObj Y) ≫
        (pull g').map (pullStructureIso f).hom ≫ (pullStructureIso g').hom =
      (pull f').map (pullStructureIso g).hom ≫ (pullStructureIso f').hom := by
    rw [← h₂, ← h₁, NatTrans.comp_app, Category.assoc, Iso.trans_inv, NatTrans.comp_app,
      Category.assoc, Iso.inv_hom_id_app_assoc, ← eqToHom_app_pullStructureIso w, eqToIso.inv,
      eqToHom_app, eqToHom_app, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- the unit followed by the base change map (Mathlib's `unit_mateEquiv`)
  have hmate := unit_baseChangeMap (pullPushAdj f) (pullPushAdj f') (moduleCompIso f' g)
    (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)) (structureObj Y)
  -- naturality of the base change map
  have hnat := Stacks.CategoryTheory.BaseChange.map_naturality (pullPushAdj f) (pullPushAdj f')
    (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) w))
    (pullStructureIso f).hom
  have hunit := (pullPushAdj f').unit.naturality (pullStructureIso g).hom
  simp only [Functor.id_map, Functor.comp_map] at hunit
  simp only [structureUnit, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hnat, reassoc_of% hmate, reassoc_of% hunit]
  congr 1
  simp only [← Functor.map_comp]
  exact congrArg (push f').map hc

omit hU in
/-- `Lg^*` maps the triangle of `C_f` to a distinguished triangle (`Lg^*` is exact, AxiomMath's
instance `isTriangulated_smallEtaleDerivedModulePullback`). -/
theorem pull_structureConeTriangle_distinguished (f : X ⟶ Y) (g : Y' ⟶ Y) :
    (pull g).mapTriangle.obj (structureConeTriangle f) ∈ distTriang (D B S hS Y') :=
  (pull g).map_distinguished _ (structureConeTriangle_distinguished f)

/-- **Base change of the cone of `𝒪 ⟶ Rf_*𝒪` along a Tor independent square**: for a cartesian
square `g' ≫ f = f' ≫ g` of algebraic spaces with `f` quasi-compact and quasi-separated and `X`,
`Y'` Tor independent over `Y` (Stacks 08IP), `Lg^* C_f ≅ C_{f'}`.  Inputs: Stacks 08IR
(`Mates.Tag08IRInput`) and `PullUnitCompInput`.  (Module docstring, "Proof".) -/
theorem nonempty_pull_structureCone_iso (hIR : Mates.Tag08IRInput B S hS)
    (sq : IsPullback g' f' f g) (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom) :
    Nonempty ((pull g).obj (structureCone f) ≅ structureCone f') := by
  have hθ := hIR sq hqc hqs hTor _ (Dqc_structureObj X)
  let e₂ : (pull g).obj ((push f).obj (structureObj X)) ≅ (push f').obj (structureObj X') :=
    asIso (Stacks.CategoryTheory.BaseChange.map (pullPushAdj f) (pullPushAdj f')
      (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w))
      (structureObj X)) ≪≫ (push f').mapIso (pullStructureIso g')
  let e : Arrow.mk ((pull g).mapTriangle.obj (structureConeTriangle f)).mor₁ ≅
      Arrow.mk (structureConeTriangle f').mor₁ :=
    Arrow.isoMk (pullStructureIso g) e₂ (by
      exact (structureUnit_baseChange hU sq.w).symm)
  obtain ⟨e', -, -⟩ := exists_iso_of_arrow_iso _ _
    (pull_structureConeTriangle_distinguished f g) (structureConeTriangle_distinguished f') e
  exact ⟨Triangle.π₃.mapIso e'⟩

end BaseChange

end RelativeFM.Spaces.Elliptic
