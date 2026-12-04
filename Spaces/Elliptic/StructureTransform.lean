/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Kernels.Diagonal
import Spaces.Kernels.Induced
import Spaces.BaseChange.Cube
import Spaces.InternalHom.TensorHom
import Spaces.Elliptic.StructureCone
import Spaces.Elliptic.CounitComparison

/-!
# The transform with kernel `𝒪` and the counit of `Lπ^* ⊣ Rπ_*`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), for the
proof of **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`) by the twist theorem.  For
`π : C ⟶ P` with projections `p₁, p₂ : C ×_P C ⟶ C` and diagonal `Δ`:

* `structureEval π : Φ_𝒪 ⟶ 𝟭`: the map induced by the morphism of kernels `𝒪 ⟶ RΔ_*𝒪`
  (`structureUnit Δ`) followed by `Φ_{RΔ_*𝒪} ⟶ 𝟭` of GL26 Lemma 2.25 (`Kernels.diagTrans`);
* `structureEval_eq`: it is the evaluation along the diagonal (`diagEval`): `Rp₂_*` of the unit
  of `LΔ^* ⊣ RΔ_*` at `Lp₁^*F ⊗^L 𝒪`, followed by pseudofunctoriality isomorphisms;
* `exists_structureCounitLift`: there is a natural transformation `Lπ^*Rπ_* ⟶ Φ_𝒪` whose
  composite with `structureEval π` is the counit of `Lπ^* ⊣ Rπ_*`, invertible on `D_qc(C)` when
  `π` is flat, quasi-compact and quasi-separated (flat base change, Stacks 08IR/0A1K).

## What is used

`exists_structureCounitLift`: the tagged input `BaseChange.FlatBaseChangeInput`; the category
theory is `Spaces/Elliptic/CounitComparison.lean`.  No compatibility between the isomorphisms of
pseudofunctoriality is used.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Kernels
  RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {C P : AlgebraicSpaces B S hS} (π : C ⟶ P)

/-- `F ↦ Lp₁^*F ⊗^L 𝒪_{C ×_P C}`, so that `Φ_𝒪 = pullFstUnit π ⋙ Rp₂_*`. -/
abbrev pullFstUnit : D B S hS C ⥤ D B S hS (pullback π π) :=
  pull (pullback.fst π π) ⋙ (tensor (pullback π π)).flip.obj (structureObj (pullback π π))

/-- **The evaluation `Φ_𝒪 ⟶ 𝟭`**: the map of transforms induced by the morphism of kernels
`𝒪_{C ×_P C} ⟶ RΔ_*𝒪_C`, followed by `Φ_{RΔ_*𝒪_C} ⟶ 𝟭` (GL26 Lemma 2.25). -/
def structureEval : transformOver π π (structureObj (pullback π π)) ⟶ 𝟭 (D B S hS C) :=
  transformOverMap π π (structureUnit (pullback.diagonal π)) ≫ diagTrans π

/-- `LΔ^*` of the unit `𝒪 ⟶ RΔ_*𝒪`, followed by the counit, is `LΔ^*𝒪 ≅ 𝒪` (triangle identity). -/
theorem pull_structureUnit_counit {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y) :
    (pull g).map (structureUnit g) ≫ (pullPushAdj g).counit.app (structureObj X) =
      (pullStructureIso g).hom := by
  rw [structureUnit, Functor.map_comp, Category.assoc]
  have h := (pullPushAdj g).counit.naturality (pullStructureIso g).hom
  have h' := (pullPushAdj g).left_triangle_components (structureObj Y)
  exact (congrArg (fun t => (pull g).map ((pullPushAdj g).unit.app (structureObj Y)) ≫ t) h).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pullStructureIso g).hom) h').trans
      (Category.id_comp _)))

/-- **The projection formula at the unit of the structure sheaf.**  For `g : X ⟶ Y` and
`A ∈ D(𝒪_Y)`, the composite `A ⊗ 𝒪_Y ⟶ A ⊗ Rg_*𝒪_X ≅ Rg_*𝒪_X ⊗ A ⟶ Rg_*(𝒪_X ⊗ Lg^*A)` of the
unit `𝒪_Y ⟶ Rg_*𝒪_X`, the symmetry and the projection map is the unit of `Lg^* ⊣ Rg_*` at
`A ⊗ 𝒪_Y` followed by `Rg_*` of `Lg^*(A ⊗ 𝒪_Y) ≅ Lg^*(𝒪_Y ⊗ A) ≅ Lg^*𝒪_Y ⊗ Lg^*A ≅ 𝒪_X ⊗ Lg^*A`. -/
theorem structureUnit_projectionFormulaMap {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)
    (A : D B S hS Y) :
    ((tensor Y).obj A).map (structureUnit g) ≫
        ((tensorBraiding Y).inv.app ((push g).obj (structureObj X))).app A ≫
          projectionFormulaMap g (structureObj X) A =
      (pullPushAdj g).unit.app (tensorObj A (structureObj Y)) ≫
        (push g).map ((pull g).map (((tensorBraiding Y).inv.app (structureObj Y)).app A) ≫
          (smallEtaleDerivedPullbackTensorIso g).hom.app (structureObj Y, A) ≫
            ((tensor X).map (pullStructureIso g).hom).app ((pull g).obj A)) := by
  apply ((pullPushAdj g).homEquiv _ _).symm.injective
  have hr : ∀ {M : D B S hS Y} {N : D B S hS X} (k : (pull g).obj M ⟶ N),
      ((pullPushAdj g).homEquiv M N).symm ((pullPushAdj g).unit.app M ≫ (push g).map k) = k :=
    fun k => by rw [← Adjunction.homEquiv_unit, Equiv.symm_apply_apply]
  rw [hr, ← Category.assoc, projectionFormulaMap, Adjunction.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply]
  -- naturality of the symmetry
  have h1 := congrArg (fun t => NatTrans.app t A)
    ((tensorBraiding Y).inv.naturality (structureUnit g))
  simp only [NatTrans.comp_app, Functor.flip_map_app] at h1
  rw [h1, Functor.map_comp, Category.assoc]
  congr 1
  -- naturality of Stacks 07A4
  rw [← Category.assoc, ← Mates.pullTensorIso_naturality_left g (structureUnit g) A,
    Category.assoc]
  congr 1
  rw [uncurry_map_prod_id, ← NatTrans.comp_app, ← Functor.map_comp, pull_structureUnit_counit]


/-- `LΔ^*(A ⊗^L 𝒪) ≅ 𝒪 ⊗^L LΔ^*A`, naturally in `A`: symmetry of `⊗^L`, Stacks 07A4 and
`LΔ^*𝒪 ≅ 𝒪`. -/
def unitTensorPullIso :
    (tensor (pullback π π)).flip.obj (structureObj (pullback π π)) ⋙ pull (pullback.diagonal π) ≅
      pull (pullback.diagonal π) ⋙ (tensor C).obj (structureObj C) :=
  isoWhiskerRight ((tensorBraiding (pullback π π)).app (structureObj (pullback π π))).symm
      (pull (pullback.diagonal π)) ≪≫
    (pullTensor (pullback.diagonal π)).app (structureObj (pullback π π)) ≪≫
    isoWhiskerLeft (pull (pullback.diagonal π))
      ((tensor C).mapIso (pullStructureIso (pullback.diagonal π)))

theorem unitTensorPullIso_hom_app (A : D B S hS (pullback π π)) :
    (unitTensorPullIso π).hom.app A =
      (pull (pullback.diagonal π)).map
          (((tensorBraiding (pullback π π)).inv.app (structureObj (pullback π π))).app A) ≫
        (smallEtaleDerivedPullbackTensorIso (pullback.diagonal π)).hom.app
            (structureObj (pullback π π), A) ≫
          ((tensor C).map (pullStructureIso (pullback.diagonal π)).hom).app
            ((pull (pullback.diagonal π)).obj A) :=
  rfl

/-- `Rp₂_*RΔ_*LΔ^*(Lp₁^*F ⊗^L 𝒪) ≅ F`, naturally in `F`: `unitTensorPullIso` and the third step of
GL26 Lemma 2.25 (`Kernels.diagStep₃`). -/
def diagXi :
    pullFstUnit π ⋙ pull (pullback.diagonal π) ⋙ push (pullback.diagonal π) ⋙
      push (pullback.snd π π) ≅ 𝟭 (D B S hS C) :=
  isoWhiskerLeft (pull (pullback.fst π π))
      (isoWhiskerRight (unitTensorPullIso π)
        (push (pullback.diagonal π) ⋙ push (pullback.snd π π))) ≪≫
    diagStep₃ π

theorem diagXi_hom_app (F : D B S hS C) :
    (diagXi π).hom.app F =
      (push (pullback.snd π π)).map ((push (pullback.diagonal π)).map
          ((unitTensorPullIso π).hom.app ((pull (pullback.fst π π)).obj F))) ≫
        (diagStep₃ π).hom.app F :=
  rfl

/-- **The evaluation `Φ_𝒪 ⟶ 𝟭` is the evaluation along the diagonal**: `Rp₂_*` of the unit of
`LΔ^* ⊣ RΔ_*` at `Lp₁^*F ⊗^L 𝒪`, followed by `diagXi`. -/
theorem structureEval_eq :
    structureEval π = diagEval (pullPushAdj (pullback.diagonal π)) (pullFstUnit π) (diagXi π) := by
  ext F
  have hk := structureUnit_projectionFormulaMap (pullback.diagonal π)
    ((pull (pullback.fst π π)).obj F)
  rw [← unitTensorPullIso_hom_app π ((pull (pullback.fst π π)).obj F)] at hk
  have h := congrArg
    (fun t => (push (pullback.snd π π)).map t ≫ (diagStep₃ π).hom.app F) hk
  simp only [Functor.map_comp, Category.assoc] at h
  exact h

/-! ### The base change map and the counit -/

/-- `A ≅ A ⊗^L 𝒪`, naturally in `A` (symmetry of `⊗^L` and the unit law). -/
def tensorUnitRightIso (X : AlgebraicSpaces B S hS) :
    𝟭 (D B S hS X) ≅ (tensor X).flip.obj (structureObj X) :=
  (((tensorBraiding X).app (structureObj X)).symm ≪≫ tensorLeftUnitor X).symm

/-- **The base change map `Lπ^*Rπ_* ⟶ Φ_𝒪`**: the base change map `Lπ^*Rπ_*F ⟶ Rp₂_*Lp₁^*F` of
the square `p₁ ≫ π = p₂ ≫ π` (Stacks 08IR), followed by `Rp₂_*(Lp₁^*F ≅ Lp₁^*F ⊗^L 𝒪)`. -/
def structureBaseChange :
    push π ⋙ pull π ⟶ pullFstUnit π ⋙ push (pullback.snd π π) where
  app F := Stacks.CategoryTheory.BaseChange.map (pullPushAdj π) (pullPushAdj (pullback.snd π π))
      (moduleCompIso (pullback.snd π π) π)
      (moduleCompIso (pullback.fst π π) π ≪≫
        eqToIso (congrArg (fun f => pull f) (IsPullback.of_hasPullback π π).w)) F ≫
    (push (pullback.snd π π)).map
      ((tensorUnitRightIso (pullback π π)).hom.app ((pull (pullback.fst π π)).obj F))
  naturality F F' φ := by
    have h1 := Stacks.CategoryTheory.BaseChange.map_naturality (pullPushAdj π)
      (pullPushAdj (pullback.snd π π)) (moduleCompIso (pullback.snd π π) π)
      (moduleCompIso (pullback.fst π π) π ≪≫
        eqToIso (congrArg (fun f => pull f) (IsPullback.of_hasPullback π π).w)) φ
    have h2 := (tensorUnitRightIso (pullback π π)).hom.naturality
      ((pull (pullback.fst π π)).map φ)
    simp only [Functor.id_obj, Functor.id_map] at h2
    simp only [Functor.comp_map]
    rw [reassoc_of% h1, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h2]

theorem structureBaseChange_app (F : D B S hS C) :
    (structureBaseChange π).app F =
      Stacks.CategoryTheory.BaseChange.map (pullPushAdj π) (pullPushAdj (pullback.snd π π))
          (moduleCompIso (pullback.snd π π) π)
          (moduleCompIso (pullback.fst π π) π ≪≫
            eqToIso (congrArg (fun f => pull f) (IsPullback.of_hasPullback π π).w)) F ≫
        (push (pullback.snd π π)).map
          ((tensorUnitRightIso (pullback π π)).hom.app ((pull (pullback.fst π π)).obj F)) :=
  rfl

/-- The transpose of the base change map `structureBaseChange`. -/
theorem homEquiv_symm_structureBaseChange (F : D B S hS C) :
    ((pullPushAdj (pullback.snd π π)).homEquiv ((pull π).obj ((push π).obj F))
        ((pullFstUnit π).obj F)).symm ((structureBaseChange π).app F) =
      (moduleCompIso (pullback.snd π π) π).hom.app ((push π).obj F) ≫
        (moduleCompIso (pullback.fst π π) π ≪≫
          eqToIso (congrArg (fun f => pull f)
            (IsPullback.of_hasPullback π π).w)).inv.app ((push π).obj F) ≫
        (tensorUnitRightIso (pullback π π)).hom.app
            ((pull (pullback.fst π π)).obj ((pull π).obj ((push π).obj F))) ≫
          ((tensor (pullback π π)).flip.obj (structureObj (pullback π π))).map
            ((pull (pullback.fst π π)).map ((pullPushAdj π).counit.app F)) := by
  have h2 := (tensorUnitRightIso (pullback π π)).hom.naturality
    ((pull (pullback.fst π π)).map ((pullPushAdj π).counit.app F))
  have h3 := Stacks.CategoryTheory.BaseChange.homEquiv_symm_map (pullPushAdj π)
    (pullPushAdj (pullback.snd π π)) (moduleCompIso (pullback.snd π π) π)
    (moduleCompIso (pullback.fst π π) π ≪≫
      eqToIso (congrArg (fun f => pull f) (IsPullback.of_hasPullback π π).w)) F
  rw [structureBaseChange_app, Adjunction.homEquiv_naturality_right_symm, h3,
    Category.assoc, Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) h2

/-- **The counit of `Lπ^* ⊣ Rπ_*` lifts through `Φ_𝒪 ⟶ 𝟭`** (Stacks 08IR, 0A1K).  For
`π : C ⟶ P` flat, quasi-compact and quasi-separated there is a natural transformation
`Lπ^*Rπ_* ⟶ Φ_𝒪` whose composite with `structureEval π` is the counit, invertible at every
`F ∈ D_qc(C)`: the base change map of the square `p₁ ≫ π = p₂ ≫ π`, corrected by an automorphism
of `Lπ^*` (`exists_counit_lift`). -/
theorem exists_structureCounitLift (hF : FlatBaseChangeInput B S hS)
    (hqc : IsQuasiCompact B S hS π.hom) (hqs : IsQuasiSeparated B S hS π.hom)
    (hfl : IsFlatHom π) :
    ∃ lam : push π ⋙ pull π ⟶ transformOver π π (structureObj (pullback π π)),
      lam ≫ structureEval π = (pullPushAdj π).counit ∧
        ∀ F : D B S hS C, Dqc C F → IsIso (lam.app F) := by
  have : (push (pullback.diagonal π) ⋙ push (pullback.snd π π)).IsEquivalence :=
    Functor.isEquivalence_of_iso (diagPushIso π).symm
  obtain ⟨lam, h1, h2⟩ := exists_counit_lift (pullPushAdj π) (pullPushAdj (pullback.snd π π))
    (pullPushAdj (pullback.diagonal π)) (pullFstUnit π) (diagXi π)
    (moduleCompIso (pullback.snd π π) π ≪≫
      (moduleCompIso (pullback.fst π π) π ≪≫
        eqToIso (congrArg (fun f => pull f) (IsPullback.of_hasPullback π π).w)).symm ≪≫
      (Functor.rightUnitor _).symm ≪≫
      isoWhiskerLeft (pull π ⋙ pull (pullback.fst π π)) (tensorUnitRightIso (pullback π π)))
    (structureBaseChange π) (fun F => by
      refine (homEquiv_symm_structureBaseChange π F).trans ?_
      rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
        NatTrans.comp_app, Iso.symm_hom, Iso.symm_hom, Functor.rightUnitor_inv_app,
        Category.id_comp, Category.assoc, Category.assoc]
      rfl)
  refine ⟨lam, by rw [structureEval_eq]; exact h1, fun F hFq => h2 F ?_⟩
  have := hF (IsPullback.of_hasPullback π π) hqc hqs hfl F hFq
  dsimp only [structureBaseChange]
  infer_instance

end RelativeFM.Spaces.Elliptic
