/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.InternalHom.TensorHom
import Spaces.Properness.Lemma57
import FourierMukai.Tags.Attribute

/-!
# GL26 Definition 8.1 (`def:homologically_reflexive`): derived reflexivity

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §8
(`sec:derived_reflexive`), over an algebraic space `X`:

* **the canonical morphism** `E ⟶ R𝓗om(R𝓗om(E, A), A)` of GL26's Remark after Definition 8.1
  (`reflexMap`): the morphism corresponding to the identity of `R𝓗om(E, A)` under

  `Hom(R𝓗om(E, A), R𝓗om(E, A)) ≅ Hom(R𝓗om(E, A) ⊗^L E, A) ≅ Hom(E ⊗^L R𝓗om(E, A), A)
    ≅ Hom(E, R𝓗om(R𝓗om(E, A), A))`,

  i.e. the transpose, under `- ⊗^L R𝓗om(E, A) ⊣ R𝓗om(R𝓗om(E, A), -)` (Stacks 08J8), of the
  symmetry `E ⊗^L R𝓗om(E, A) ≅ R𝓗om(E, A) ⊗^L E` (Stacks 0FPT, `tensorBraiding`) followed by the
  evaluation `R𝓗om(E, A) ⊗^L E ⟶ A` (the counit of `- ⊗^L E ⊣ R𝓗om(E, -)`, `evalMap`);
* **Definition 8.1** (`IsDerivedReflexive`): `E` is *derived `A`-reflexive* if the canonical
  morphism is an isomorphism and `E`, `R𝓗om(E, A)` are bounded pseudo-coherent complexes;
* **Lemma 8.3, last claim** (`lem:derived_reflexive_by_covers`, "Moreover"): for `A ≅ B`, `E` is
  derived `A`-reflexive iff it is derived `B`-reflexive (`isDerivedReflexive_iff_of_iso`), for
  every algebraic space and every `E` (GL26 states it under the hypotheses of the lemma).  The
  proof is GL26's: the isomorphism `A ≅ B` induces an isomorphism
  `R𝓗om(R𝓗om(E, A), A) ≅ R𝓗om(R𝓗om(E, B), B)` (`doubleDualIsoOfIso`), and it carries the canonical
  morphism for `A` to the canonical morphism for `B` (`reflexMap_comp_doubleDualIsoOfIso`).  GL26
  concludes through (2) ⇒ (1) of the lemma; the commutation makes that step unnecessary.

## Rendering

* `R𝓗om` is the derived sheaf Hom of `D(X)` (GL26's blackboard `ℝ𝓗om`, `Spaces.sheafHomObj`),
  as in GL26's definition; `⊗^L` is `Spaces.tensorObj`.
* "Bounded pseudo-coherent complex" (`IsBoundedPseudoCoherent`): pseudo-coherent (Stacks 08FT,
  `Spaces.IsPseudoCoherent`) with cohomology sheaves vanishing outside a bounded range
  (AxiomMath's `DerivedCategoryB.IsBounded`).
* Avramov–Iyengar–Lipman, *Reflexivity and rigidity for complexes, II*, Definition 1.3.1 is the
  model; nothing of it is used.

## Assumptions

None: Mathlib and AxiomMath definitions and theorems of the `Spaces` import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X : AlgebraicSpaces B S hS}

/-! ### The canonical morphism -/

/-- **Stacks 08J8, dinaturality in the internal-Hom variable** (AxiomMath's
`smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural`, in the tree's names): for
`φ : P' ⟶ P`, the transpose of `ψ ≫ R𝓗om(φ, C)` is `A ⊗ φ` followed by the transpose of `ψ`. -/
theorem homEquiv_symm_comp_sheafHom_map {A C P P' : D B S hS X} (φ : P' ⟶ P)
    (ψ : A ⟶ sheafHomObj P C) :
    ((tensorSheafHomAdj P').homEquiv A C).symm (ψ ≫ ((sheafHom X).map φ.op).app C) =
      ((tensor X).obj A).map φ ≫ ((tensorSheafHomAdj P).homEquiv A C).symm ψ :=
  smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural B S hS X A C φ ψ

/-- The symmetry `E ⊗^L F ≅ F ⊗^L E` of `⊗^L` (Stacks 0FPT; `Spaces.tensorBraiding`). -/
abbrev braid (E F : D B S hS X) : tensorObj E F ≅ tensorObj F E :=
  ((tensorBraiding X).app E).app F

/-- Naturality of the symmetry in its second variable:
`(E ⊗ φ) ≫ braid(E, P') = braid(E, P) ≫ (φ ⊗ E)`. -/
@[reassoc]
theorem map_comp_braid_hom (E : D B S hS X) {P P' : D B S hS X} (φ : P ⟶ P') :
    ((tensor X).obj E).map φ ≫ (braid E P').hom = (braid E P).hom ≫ ((tensor X).map φ).app E :=
  ((tensorBraiding X).hom.app E).naturality φ

/-- **The evaluation** `R𝓗om(E, A) ⊗^L E ⟶ A`: the counit of `- ⊗^L E ⊣ R𝓗om(E, -)`
(Stacks 08J8). -/
def evalMap (E A : D B S hS X) : tensorObj (sheafHomObj E A) E ⟶ A :=
  (tensorSheafHomAdj E).counit.app A

/-- **The canonical morphism** `E ⟶ R𝓗om(R𝓗om(E, A), A)` (GL26, Remark after Definition 8.1):
the transpose under `- ⊗^L R𝓗om(E, A) ⊣ R𝓗om(R𝓗om(E, A), -)` of the symmetry followed by the
evaluation, `E ⊗^L R𝓗om(E, A) ≅ R𝓗om(E, A) ⊗^L E ⟶ A`. -/
def reflexMap (E A : D B S hS X) : E ⟶ sheafHomObj (sheafHomObj E A) A :=
  (tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A
    ((braid E (sheafHomObj E A)).hom ≫ evalMap E A)

/-- The transpose of the canonical morphism is the symmetry followed by the evaluation. -/
theorem homEquiv_symm_reflexMap (E A : D B S hS X) :
    ((tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A).symm (reflexMap E A) =
      (braid E (sheafHomObj E A)).hom ≫ evalMap E A :=
  Equiv.symm_apply_apply _ _

/-! ### Definition 8.1 -/

/-- **A bounded pseudo-coherent complex** on `X`: pseudo-coherent (Stacks 08FT) with bounded
cohomology. -/
def IsBoundedPseudoCoherent (E : D B S hS X) : Prop :=
  DerivedCategoryB.IsBounded E ∧ IsPseudoCoherent X E

/-- Bounded pseudo-coherence is invariant under isomorphism. -/
theorem IsBoundedPseudoCoherent.of_iso {E F : D B S hS X} (e : E ≅ F)
    (h : IsBoundedPseudoCoherent E) : IsBoundedPseudoCoherent F := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hpc⟩ := h
  exact ⟨⟨⟨a, fun i hi => (ha i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)⟩,
    ⟨b, fun i hi => (hb i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)⟩⟩,
    Properness.isPseudoCoherent_of_iso e hpc⟩

/-- **Definition 8.1** (`def:homologically_reflexive`).  Let `X` be an algebraic space and
`E, A ∈ D(X)`.  `E` is **derived `A`-reflexive** if
1. the canonical morphism `E ⟶ R𝓗om(R𝓗om(E, A), A)` is an isomorphism, and
2. `E` and `R𝓗om(E, A)` are bounded pseudo-coherent complexes. -/
@[paper GL26 "def:homologically_reflexive"]
structure IsDerivedReflexive (E A : D B S hS X) : Prop where
  isIso_reflexMap : IsIso (reflexMap E A)
  boundedPseudoCoherent : IsBoundedPseudoCoherent E
  boundedPseudoCoherent_sheafHom : IsBoundedPseudoCoherent (sheafHomObj E A)

/-! ### Changing `A` along an isomorphism -/

/-- The isomorphism `R𝓗om(R𝓗om(E, A), A) ≅ R𝓗om(R𝓗om(E, A'), A')` induced by `α : A ≅ A'`
(GL26, proof of Lemma 8.3, last claim): `R𝓗om(R𝓗om(E, α)⁻¹, A)` followed by
`R𝓗om(R𝓗om(E, A'), α)`. -/
def doubleDualIsoOfIso (E : D B S hS X) {A A' : D B S hS X} (α : A ≅ A') :
    sheafHomObj (sheafHomObj E A) A ≅ sheafHomObj (sheafHomObj E A') A' :=
  ((sheafHom X).mapIso (((sheafHom X).obj (op E)).mapIso α.symm).op).app A ≪≫
    ((sheafHom X).obj (op (sheafHomObj E A'))).mapIso α

/-- **The canonical morphism commutes with a change of `A` along an isomorphism**: for
`α : A ≅ A'`, the canonical morphism for `A` followed by `doubleDualIsoOfIso E α` is the
canonical morphism for `A'`.  Proof on transposes: dinaturality of Stacks 08J8 in the internal-Hom
variable (AxiomMath's `smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural`),
naturality of the symmetry, and naturality of the evaluation. -/
theorem reflexMap_comp_doubleDualIsoOfIso (E : D B S hS X) {A A' : D B S hS X} (α : A ≅ A') :
    reflexMap E A ≫ (doubleDualIsoOfIso E α).hom = reflexMap E A' := by
  apply ((tensorSheafHomAdj (sheafHomObj E A')).homEquiv E A').symm.injective
  rw [homEquiv_symm_reflexMap]
  simp only [doubleDualIsoOfIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.op_hom,
    Iso.symm_hom]
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_comp_sheafHom_map, homEquiv_symm_reflexMap]
  rw [map_comp_braid_hom_assoc]
  have hε := (tensorSheafHomAdj E).counit_naturality α.inv
  rw [Category.assoc, Category.assoc, evalMap]
  erw [reassoc_of% hε]
  rw [Iso.inv_hom_id, Category.comp_id]
  rfl

/-- **Lemma 8.3, last claim** (`lem:derived_reflexive_by_covers`): if `A ≅ A'` in `D(X)`, then
`E` is derived `A`-reflexive iff it is derived `A'`-reflexive.  Holds for every algebraic space
`X` and every `E ∈ D(X)`; GL26 states it under the standing hypotheses of Lemma 8.3. -/
@[paper GL26 "lem:derived_reflexive_by_covers" "(last claim)"]
theorem isDerivedReflexive_iff_of_iso (E : D B S hS X) {A A' : D B S hS X} (α : A ≅ A') :
    IsDerivedReflexive E A ↔ IsDerivedReflexive E A' := by
  have key : ∀ {A A' : D B S hS X} (α : A ≅ A'),
      IsDerivedReflexive E A → IsDerivedReflexive E A' := by
    intro A A' α h
    have := h.isIso_reflexMap
    refine ⟨?_, h.boundedPseudoCoherent,
      h.boundedPseudoCoherent_sheafHom.of_iso (((sheafHom X).obj (op E)).mapIso α)⟩
    rw [← reflexMap_comp_doubleDualIsoOfIso E α]
    infer_instance
  exact ⟨key α, key α.symm⟩

/-! ### Lemma 8.3, (1) ⇒ (2) -/

/-- **Lemma 8.3, (1) ⇒ (2)** (`lem:derived_reflexive_by_covers`): a derived `A`-reflexive `E`
admits an isomorphism `E ≅ R𝓗om(R𝓗om(E, A), A)` (the canonical one). -/
theorem IsDerivedReflexive.nonempty_iso {E A : D B S hS X} (h : IsDerivedReflexive E A) :
    Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A) :=
  have := h.isIso_reflexMap
  ⟨asIso (reflexMap E A)⟩

end RelativeFM.Spaces.Reflexive
