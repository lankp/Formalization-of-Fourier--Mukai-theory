/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Reflexive.Basic
import Spaces.QuasiPerfectRest.Proposition516

/-!
# The canonical morphism for the internal Hom of `D_qc`, and Lemma 2.11

GL26 states Proposition 5.16 (`prop:ballard_quasi_perfect_involution`) for the internal Hom
`𝐑𝓗om` of `D_qc(Y)` (bold in GL26) and Definition 8.1 for the derived sheaf Hom `ℝ𝓗om` of `D(Y)`
(blackboard).  The proof of Lemma 8.5 (`lem:involution_for_f_perfect`, second paragraph) passes
from one to the other by Lemma 2.11 (`lem:internal_hom`) and Stacks 0A8A.  This file does that step
for the canonical morphisms themselves:

* `qcReflexMap adj E A : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)` in `D_qc(X)`: the canonical morphism of GL26
  (proof of Proposition 5.16) for `𝐑𝓗om = Q ∘ R𝓗om(i -, i -)` (`Spaces.qcHom`, Lemma 2.11) and the
  adjunction `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` of `D_qc(X)` (`Spaces.tensorQcRightQcHomAdj`): the transpose
  of the symmetry (`QuasiPerfectRest.braidQc`) followed by the evaluation, as `reflexMap` on
  `D(X)`.  At `A = f^×𝒪_X` it is the morphism `ν` of Proposition 5.16,
  `QuasiPerfectRest.bidualNu` (`bidualNu_eq_qcReflexMap`, by definition);
* `qcReflexMap_comp`: if `R𝓗om(E, A)` and `R𝓗om(R𝓗om(E, A), A)` have quasi-coherent cohomology,
  then `i(qcReflexMap) ≫ ψ = reflexMap E A` for the isomorphism
  `ψ : i𝐑𝓗om(𝐑𝓗om(E, A), A) ≅ R𝓗om(R𝓗om(E, A), A)` built from the counit of `i ⊣ Q` (Lemma 2.11);
* `isIso_qcReflexMap_iff`: under the same hypotheses, `qcReflexMap` is an isomorphism iff
  `reflexMap` is.

GL26 obtains "an isomorphism" from Lemma 2.11 and then appeals to Lemma 8.3, (2) ⇒ (1); the
commutation `qcReflexMap_comp` shows that the canonical morphisms themselves correspond, so that
step is not needed.

## Assumptions

`Spaces.Tag08F5Input` (Stacks 08F5), through `tensorQcRight`; for `bidualNu_eq_qcReflexMap`, the
inputs through which `f^×` is defined (`Tag08FAInput`, `Duality.Tag0E55Input`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (h08F5 : Tag08F5Input B S hS) {X : AlgebraicSpaces B S hS}
  {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)

/-- **The canonical morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)` of `D_qc(X)`** (GL26, proof of
Proposition 5.16): the transpose under `- ⊗^L 𝐑𝓗om(E, A) ⊣ 𝐑𝓗om(𝐑𝓗om(E, A), -)` of the symmetry
followed by the evaluation (the counit of `- ⊗^L E ⊣ 𝐑𝓗om(E, -)`), for the internal Hom
`𝐑𝓗om = Q ∘ R𝓗om(i -, i -)` of a coherator `adj : i ⊣ Q` (Lemma 2.11). -/
def qcReflexMap (E A : (Dqc X).FullSubcategory) :
    E ⟶ (qcHom adj ((qcHom adj E).obj A)).obj A :=
  (tensorQcRightQcHomAdj h08F5 adj ((qcHom adj E).obj A)).homEquiv E A
    ((QuasiPerfectRest.braidQc h08F5 E).hom.app _ ≫
      (tensorQcRightQcHomAdj h08F5 adj E).counit.app A)

-- Unfolding `dualizingQc` and `upperTimes` needs a deeper recursion.
set_option maxRecDepth 10000 in
/-- The morphism `ν` of Proposition 5.16 (`QuasiPerfectRest.bidualNu`) is the canonical morphism of
`D_qc(Y)` at `A = f^×𝒪_X`. -/
theorem bidualNu_eq_qcReflexMap (h08FA : Tag08FAInput B S hS) (h0E55 : Duality.Tag0E55Input B S hS)
    {hZ : B.Contains (⊤_ Scheme.{u})} {X' : AlgebraicSpaces B S hS} (f : X ⟶ X')
    (hf : Duality.IsQcqsHom hZ f) (E : (Dqc X).FullSubcategory) :
    QuasiPerfectRest.bidualNu h08F5 h08FA h0E55 f hf adj E =
      qcReflexMap h08F5 adj E (QuasiPerfectRest.dualizingQc h08FA h0E55 f hf) :=
  rfl

/-- The transpose of `qcReflexMap`. -/
theorem homEquiv_symm_qcReflexMap (E A : (Dqc X).FullSubcategory) :
    ((tensorQcRightQcHomAdj h08F5 adj ((qcHom adj E).obj A)).homEquiv E A).symm
        (qcReflexMap h08F5 adj E A) =
      (QuasiPerfectRest.braidQc h08F5 E).hom.app _ ≫
        (tensorQcRightQcHomAdj h08F5 adj E).counit.app A :=
  Equiv.symm_apply_apply _ _

-- The comparison isomorphisms of `tensorQcRightQcHomAdj` are identities only up to unfolding the
-- full-subcategory lift, which needs a deeper recursion.
set_option maxRecDepth 10000 in
/-- **The evaluation of `D_qc(X)` is the evaluation of `D(X)` after the counit of `i ⊣ Q`**:
`i(ev_qc) = (ε ⊗ E) ≫ ev`. -/
theorem ι_map_counit_tensorQcRightQcHomAdj (E A : (Dqc X).FullSubcategory) :
    (Dqc X).ι.map ((tensorQcRightQcHomAdj h08F5 adj E).counit.app A) =
      ((tensor X).map (adj.counit.app (sheafHomObj E.obj A.obj))).app E.obj ≫
        evalMap E.obj A.obj := by
  rw [tensorQcRightQcHomAdj]
  erw [Adjunction.map_restrictFullyFaithful_counit_app, Adjunction.comp_counit_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact Category.id_comp _

/-- **Transposes in `D_qc(X)` and in `D(X)`**: for `x : E ⟶ 𝐑𝓗om(P, Z)` in `D_qc(X)`, the
transpose of `x` under the adjunction of `D_qc(X)` is, after `i`, the transpose under the
adjunction of `D(X)` of `i x` followed by the counit of `i ⊣ Q`. -/
theorem ι_map_homEquiv_symm (P E Z : (Dqc X).FullSubcategory)
    (x : E ⟶ (qcHom adj P).obj Z) :
    (Dqc X).ι.map (((tensorQcRightQcHomAdj h08F5 adj P).homEquiv E Z).symm x) =
      ((tensorSheafHomAdj P.obj).homEquiv E.obj Z.obj).symm
        ((Dqc X).ι.map x ≫ adj.counit.app (sheafHomObj P.obj Z.obj)) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
    ι_map_counit_tensorQcRightQcHomAdj]
  change ((tensor X).map ((Dqc X).ι.map x)).app P.obj ≫ _ =
    ((tensor X).map ((Dqc X).ι.map x ≫ adj.counit.app (sheafHomObj P.obj Z.obj))).app P.obj ≫ _
  erw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rfl

/-- The isomorphism `ψ : i𝐑𝓗om(𝐑𝓗om(E, A), A) ≅ R𝓗om(R𝓗om(E, A), A)` of Lemma 2.11, when
`D = R𝓗om(E, A)` and `R𝓗om(i Q D, A)` have quasi-coherent cohomology: the counit of `i ⊣ Q` at
`R𝓗om(i Q D, A)`, then `R𝓗om(ε_D⁻¹, A)`. -/
def doubleDualQcIso (E A : (Dqc X).FullSubcategory)
    (hD : Dqc X (sheafHomObj E.obj A.obj))
    (hDD : Dqc X (sheafHomObj ((Dqc X).ι.obj ((qcHom adj E).obj A)) A.obj)) :
    (Dqc X).ι.obj ((qcHom adj ((qcHom adj E).obj A)).obj A) ≅
      sheafHomObj (sheafHomObj E.obj A.obj) A.obj :=
  @asIso _ _ _ _ (adj.counit.app _) (isIso_counit_app_of_mem adj hDD) ≪≫
    ((sheafHom X).mapIso (@asIso _ _ _ _ (adj.counit.app (sheafHomObj E.obj A.obj))
      (isIso_counit_app_of_mem adj hD)).symm.op).app A.obj

/-- **The canonical morphisms of `D_qc(X)` and of `D(X)` correspond under Lemma 2.11**: when
`R𝓗om(E, A)` and `R𝓗om(i𝐑𝓗om(E, A), A)` have quasi-coherent cohomology,
`i(qcReflexMap E A) ≫ ψ = reflexMap E A`. -/
theorem qcReflexMap_comp (E A : (Dqc X).FullSubcategory)
    (hD : Dqc X (sheafHomObj E.obj A.obj))
    (hDD : Dqc X (sheafHomObj ((Dqc X).ι.obj ((qcHom adj E).obj A)) A.obj)) :
    (Dqc X).ι.map (qcReflexMap h08F5 adj E A) ≫ (doubleDualQcIso adj E A hD hDD).hom =
      reflexMap E.obj A.obj := by
  have := isIso_counit_app_of_mem adj hD
  apply ((tensorSheafHomAdj (sheafHomObj E.obj A.obj)).homEquiv E.obj A.obj).symm.injective
  rw [homEquiv_symm_reflexMap]
  rw [show (doubleDualQcIso adj E A hD hDD).hom =
      adj.counit.app (sheafHomObj ((Dqc X).ι.obj ((qcHom adj E).obj A)) A.obj) ≫
      ((sheafHom X).map (inv (adj.counit.app (sheafHomObj E.obj A.obj))).op).app A.obj from rfl]
  erw [← Category.assoc, homEquiv_symm_comp_sheafHom_map, ← ι_map_homEquiv_symm h08F5]
  rw [homEquiv_symm_qcReflexMap]
  erw [Functor.map_comp, ι_map_counit_tensorQcRightQcHomAdj]
  change _ ≫ (braid E.obj _).hom ≫ _ = _
  erw [map_comp_braid_hom_assoc]
  congr 1
  erw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- **Lemma 2.11 for the canonical morphisms**: when `R𝓗om(E, A)` and `R𝓗om(i𝐑𝓗om(E, A), A)`
have quasi-coherent cohomology, the canonical morphism of `D_qc(X)` is an isomorphism iff the
canonical morphism of `D(X)` is. -/
theorem isIso_qcReflexMap_iff (E A : (Dqc X).FullSubcategory)
    (hD : Dqc X (sheafHomObj E.obj A.obj))
    (hDD : Dqc X (sheafHomObj ((Dqc X).ι.obj ((qcHom adj E).obj A)) A.obj)) :
    IsIso (qcReflexMap h08F5 adj E A) ↔ IsIso (reflexMap E.obj A.obj) := by
  rw [← qcReflexMap_comp h08F5 adj E A hD hDD]
  constructor
  · intro h
    infer_instance
  · intro h
    have : IsIso ((Dqc X).ι.map (qcReflexMap h08F5 adj E A)) :=
      IsIso.of_isIso_comp_right _ (doubleDualQcIso adj E A hD hDD).hom
    exact isIso_of_fully_faithful (Dqc X).ι _

end RelativeFM.Spaces.Reflexive
