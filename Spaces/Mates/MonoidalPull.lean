/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.Monoidal
import Spaces.Mates.Inputs
import Spaces.Mates.MonoidalRestrict
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackLocallyFree
import StacksFrontier.CategoryTheory.Monoidal.OplaxOfAssociativity

/-!
# Lemma 2.13, monoidal: `Lf^*` is a monoidal functor

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the monoidal part for `(-)^*`: for a morphism
`g : X' ⟶ X` of algebraic spaces, `Lg^*` is a (strong) monoidal functor for the monoidal
structures of `Spaces/Mates/Monoidal.lean` (Stacks 0FPT), with the isomorphisms
`Lg^*(K ⊗^L L) ≅ Lg^*K ⊗^L Lg^*L` of Stacks 07A4 as its tensor structure.

## What is built

* `pullMonoidal hassoc g : (Lg^* : D(𝒪_X) ⥤ D(𝒪_{X'})).Monoidal`, with
  `pullMonoidal_δ`: its cotensorator is AxiomMath's `smallEtaleDerivedPullbackTensorIso g`
  (Stacks 07A4), by definition;
* `pullQcMonoidal hassoc h08F4 h08F5 g : (Lg^* : D_qc(X) ⥤ D_qc(X')).Monoidal`, the restriction
  (`Spaces/Mates/MonoidalRestrict.lean`), with `pullQcMonoidal_δ_hom`.

The construction is AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedPullbackMonoidal`
(`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackMonoidal.lean`, outside the
import closure of `Spaces`), repeated here from its ingredients inside the closure: the
isomorphism of 07A4 is natural in each variable, `Lg^*𝒪_X ≅ 𝒪_{X'}`
(`smallEtaleDerivedModulePullbackUnitIso`), and an associative cotensorator with `F 𝟙 ≅ 𝟙`
determines a counit satisfying both unit laws (AxiomMath's `CategoryTheory.OplaxOfAssoc`).  The
associativity of 07A4 is the tagged input.

## Assumptions

* `Mates.PullTensorAssocInput` (`Spaces/Mates/Inputs.lean`): the isomorphism of Stacks 07A4 is
  compatible with the associators of `⊗^L`; AxiomMath's
  `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`.
* For `D_qc`: `Spaces.Tag08F4Input`, `Spaces.Tag08F5Input`.

## What is not rendered here

That `Lg^*` is *symmetric* monoidal is `Spaces/Mates/BraidedPull.lean`.  That `d_{f,g}` is a
monoidal natural isomorphism (from `Mates.PullTensorCompInput`, AxiomMath's
`smallEtaleDerivedPullbackTensorIso_comp`) is `BaseChangeAdjoints.isMonoidal_moduleCompIso_hom`,
with `isMonoidal_pullComp_hom` (on `D(𝒪)`) and `isMonoidal_pullComp_qc` (on `D_qc`) in
`Spaces/BaseChangeAdjoints/MonoidalBaseChange.lean`; `L(𝟙)^* ≅ 𝟭`, `R(𝟙)_* ≅ 𝟭` and `c_{f,g}` are
monoidal in `Spaces/Mates/MonoidalPseudofunctor.lean` (`dqcPullPushData_isMonoidal`); "closed" is
`Spaces/Mates/MonoidalClosed.lean`; the lax monoidal structure of `Rf_*` is Mathlib's
`Adjunction.rightAdjointLaxMonoidal`, whose tensorator is the relative cup product
(`BaseChangeAdjoints.pushPairing_eq_μ`), and the base change maps are monoidal for it
(`BaseChangeAdjoints.isMonoidal_theta_qc`, doctrinal adjunction `isMonoidal_mateEquiv`).  The
projection formula is `Spaces/QuasiPerfectRest/`.

## Non-vacuity

The hypotheses are statements of AxiomMath theorems; the structures are data for every morphism
of algebraic spaces.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' : AlgebraicSpaces B S hS}

/-- Naturality of Stacks 07A4 in the first variable. -/
theorem pullTensorIso_naturality_left (g : X' ⟶ X) {K K' : D B S hS X} (f : K ⟶ K')
    (L : D B S hS X) :
    (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) ≫
        ((tensor X').map ((pull g).map f)).app ((pull g).obj L) =
      (pull g).map (((tensor X).map f).app L) ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (K', L) := by
  have h := (smallEtaleDerivedPullbackTensorIso g).hom.naturality
    ((f, 𝟙 L) : ((K, L) : _ × _) ⟶ (K', L))
  simp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map,
    CategoryTheory.Functor.map_id, Category.comp_id] at h
  refine Eq.trans (congrArg _ ?_) h.symm
  exact (Category.comp_id _).symm.trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _).symm)

/-- Naturality of Stacks 07A4 in the second variable. -/
theorem pullTensorIso_naturality_right (g : X' ⟶ X) (K : D B S hS X) {L L' : D B S hS X}
    (f : L ⟶ L') :
    (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) ≫
        ((tensor X').obj ((pull g).obj K)).map ((pull g).map f) =
      (pull g).map (((tensor X).obj K).map f) ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L') := by
  have h := (smallEtaleDerivedPullbackTensorIso g).hom.naturality
    ((𝟙 K, f) : ((K, L) : _ × _) ⟶ (K, L'))
  simp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  refine Eq.trans (congrArg _ ?_) h.symm
  refine (Category.id_comp _).symm.trans (congrArg (fun t => t ≫ _) ?_)
  exact ((congrArg (fun t => NatTrans.app t _)
    (CategoryTheory.Functor.map_id (tensor X') _)).trans rfl).symm

variable (hassoc : PullTensorAssocInput B S hS)

/-- The oplax monoidal structure of `Lg^*` on `D(𝒪)`: cotensorator Stacks 07A4, and the counit
that the cotensorator and `Lg^*𝒪_X ≅ 𝒪_{X'}` determine (AxiomMath's `OplaxOfAssoc`). -/
@[instance_reducible]
def pullOplaxMonoidal (g : X' ⟶ X) :
    @Functor.OplaxMonoidal (D B S hS X) _ (monoidalD X) (D B S hS X') _ (monoidalD X')
      (pull g) :=
  letI := monoidalD X
  letI := monoidalD X'
  OplaxOfAssoc.oplaxMonoidal (pull g)
    (fun K L => (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L))
    (fun f L => pullTensorIso_naturality_left g f L)
    (fun K f => pullTensorIso_naturality_right g K f)
    (fun A A' A'' => (hassoc g A A' A'').symm)
    (smallEtaleDerivedModulePullbackUnitIso g)

/-- The counit `Lg^*𝒪_X ⟶ 𝒪_{X'}` of `pullOplaxMonoidal` is invertible. -/
theorem isIso_pullOplaxMonoidal_η (g : X' ⟶ X) :
    @IsIso _ _ _ _ (@Functor.OplaxMonoidal.η (D B S hS X) _ (monoidalD X) (D B S hS X') _
      (monoidalD X') _ (pullOplaxMonoidal hassoc g)) :=
  letI := monoidalD X
  letI := monoidalD X'
  OplaxOfAssoc.isIso_counit (pull g)
    (fun K L => (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L))
    (smallEtaleDerivedModulePullbackUnitIso g)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `Lg^* : D(𝒪_X) ⥤ D(𝒪_{X'})` is
a monoidal functor for the monoidal structures of Stacks 0FPT (`monoidalD`), with the isomorphisms
of Stacks 07A4 as its tensor structure.  Input: `PullTensorAssocInput`. -/
@[instance_reducible]
def pullMonoidal (g : X' ⟶ X) :
    @Functor.Monoidal (D B S hS X) _ (monoidalD X) (D B S hS X') _ (monoidalD X') (pull g) :=
  @Functor.Monoidal.ofOplaxMonoidal _ _ (monoidalD X) _ _ (monoidalD X') (pull g)
    (pullOplaxMonoidal hassoc g) (isIso_pullOplaxMonoidal_η hassoc g)
    (fun K L => inferInstanceAs (IsIso ((smallEtaleDerivedPullbackTensorIso g).hom.app (K, L))))

/-- The tensor structure map of `pullMonoidal` is the isomorphism of Stacks 07A4. -/
theorem pullMonoidal_δ (g : X' ⟶ X) (K L : D B S hS X) :
    @Functor.OplaxMonoidal.δ (D B S hS X) _ (monoidalD X) (D B S hS X') _ (monoidalD X') _
        (pullMonoidal hassoc g).toOplaxMonoidal K L =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) :=
  rfl

/-! ### On `D_qc` -/

variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `Lg^* : D_qc(X) ⥤ D_qc(X')` is a
monoidal functor (`monoidalDqc`).  Inputs: `PullTensorAssocInput`, Stacks 08F4, 08F5. -/
@[instance_reducible]
def pullQcMonoidal (g : X' ⟶ X) :
    @Functor.Monoidal _ _ (monoidalDqc X h08F5) _ _ (monoidalDqc X' h08F5) (pullQc h08F4 g) :=
  letI := monoidalD X
  letI := monoidalD X'
  haveI := Dqc_isMonoidal X h08F5
  haveI := Dqc_isMonoidal X' h08F5
  letI := pullMonoidal hassoc g
  liftMonoidal (Dqc X) (Dqc X') (pull g) fun E => h08F4 g E.obj E.property

/-- The tensor structure map of `pullQcMonoidal` is the isomorphism of Stacks 07A4. -/
theorem pullQcMonoidal_δ_hom (g : X' ⟶ X) (K L : (Dqc X).FullSubcategory) :
    (@Functor.OplaxMonoidal.δ _ _ (monoidalDqc X h08F5) _ _ (monoidalDqc X' h08F5) _
        (pullQcMonoidal hassoc h08F4 h08F5 g).toOplaxMonoidal K L).hom =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (K.obj, L.obj) :=
  rfl

end RelativeFM.Spaces.Mates
