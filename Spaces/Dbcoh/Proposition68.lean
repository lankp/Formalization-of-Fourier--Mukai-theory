/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.Coherent
import Spaces.InternalHom.TensorHom
import Spaces.PerfectLocality.Descent

/-!
# GL26 Proposition 6.8: integral transforms preserving `D^b_coh`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Proposition 6.8** (`prop:preservation_of_dbcoh`).  Let `S` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S` proper morphisms of algebraic spaces and `p_i : Y₁ ×_S Y₂ ⟶ Y_i` the
projections.  For a pseudo-coherent `E ∈ D_qc(Y₁ ×_S Y₂)` the following are equivalent:
(1) `E` is `p₁`-perfect; (2) `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`.

## What is proved

* `IsRelativelyPerfectFstIffPreservesDbCohStatement`: the statement of the paper, as a `Prop` (no
  gap: `S'` Noetherian, `f₁`, `f₂` proper, `E ∈ D_qc` pseudo-coherent;
  `Φ_E = transformOver f₁ f₂ E`, `p₁`-perfect is `IsRelativelyPerfect (pullback.fst f₁ f₂) E`,
  `D^b_coh` is `DbCoh`).
* `transformOver_preserves_dbCoh_of_isRelativelyPerfect`: **(1) ⇒ (2)**, from tagged AxiomMath
  inputs only.  GL26's proof: `E ⊗^L Lp₁^*A ∈ D^b_coh(Y₁ ×_S Y₂)` for `A ∈ D^b_coh(Y₁)` (bounded
  because `E` is `p₁`-perfect, pseudo-coherent because `E` and `Lp₁^*A` are, Stacks 08H4 and 09J9),
  and `R(p₂)_*` preserves `D^b_coh` because `p₂` is proper (Stacks 08GK).
* `dbCoh_tensorObj_pull`: the first step, for any proper `f₂`.

**(2) ⇒ (1)** is in `Spaces/Dbcoh/Converse.lean`
(`isRelativelyPerfect_of_transformOver_preserves_dbCoh`), GL26's proof, **conditional** on Theorem
1.3 (`thm:stacky_all_coincide`) and Lemma 5.4 (`lem:neeman2023cor5_10`), taken there as hypotheses
in the form of their statements (Lemma 6.1, `lem:boundedness_via_coaisle`, is proved:
`Properness.exists_isGE_iff_hom_shift_eq_zero`).  So of Proposition 6.8 only (1) ⇒ (2) is proved
from AxiomMath inputs alone.

## Inputs of `transformOver_preserves_dbCoh_of_isRelativelyPerfect`

`Tag08F4Input`, `Tag08F5Input`, `PerfectLocality.PseudoCoherentPullbackInput` (08H4), the inputs
of `isPseudoCoherent_tensorObj` and of `dbCoh_push_of_isProper` (`Spaces/Dbcoh/Coherent.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **Proposition 6.8** (`prop:preservation_of_dbcoh`), the statement of the paper: for a Noetherian
algebraic space `S'`, proper morphisms `f_i : Y_i ⟶ S'` and a pseudo-coherent
`E ∈ D_qc(Y₁ ×_{S'} Y₂)`, `E` is `p₁`-perfect iff `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`.  No gap.
`transformOver_preserves_dbCoh_of_isRelativelyPerfect` proves (1) ⇒ (2); (2) ⇒ (1) is
`isRelativelyPerfect_of_transformOver_preserves_dbCoh` (`Spaces/Dbcoh/Converse.lean`), conditional
on Theorem 1.3 and Lemmas 5.4, 6.1 (module docstring). -/
def IsRelativelyPerfectFstIffPreservesDbCohStatement (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' → IsProperHom f₁ → IsProperHom f₂ →
    ∀ E : D B S hS (pullback f₁ f₂), Dqc _ E → IsPseudoCoherent _ E →
      (IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A))

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section

variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hY₁ : IsNoetherianSpace hZ Y₁) (hf₂ : IsProperHom f₂)

include h08F4 h08F5 h08H4 h08IK hPq h08HP h073B hqcs hiso hle hpt hN hY₁ hf₂ in
/-- **`Lp₁^*A ⊗^L E ∈ D^b_coh(Y₁ ×_S Y₂)`** for `A ∈ D^b_coh(Y₁)` and a pseudo-coherent,
`p₁`-perfect `E ∈ D_qc(Y₁ ×_S Y₂)`, when `Y₁` is Noetherian and `f₂` is proper (so that
`Y₁ ×_S Y₂` is Noetherian).  First step of GL26's proof of Proposition 6.8, (1) ⇒ (2). -/
theorem dbCoh_tensorObj_pull {E : D B S hS (pullback f₁ f₂)} (hEq : Dqc _ E)
    (hEpc : IsPseudoCoherent _ E) (hrel : IsRelativelyPerfect (pullback.fst f₁ f₂) E)
    {A : D B S hS Y₁} (hA : DbCoh Y₁ A) :
    DbCoh (pullback f₁ f₂) (tensorObj ((pull (pullback.fst f₁ f₂)).obj A) E) := by
  have hP : IsNoetherianSpace hZ (pullback f₁ f₂) :=
    isNoetherianSpace_of_isProperHom hN hZ (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  refine ⟨Perfectness.dbqc_of_iso (((tensorBraiding _).app E).app _) (hrel.2 A hA.1), ?_⟩
  exact isPseudoCoherent_tensorObj h08IK hZ hP h08F5 hPq h08HP h073B hqcs hiso hle hpt
    (h08F4 _ A hA.1.2) (h08H4 _ A hA.2) hEq hEpc

end

/-- **Proposition 6.8, (1) ⇒ (2)** (`prop:preservation_of_dbcoh`).  Let `S'` be a Noetherian
algebraic space, `f_i : Y_i ⟶ S'` proper and `E ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent.  If `E`
is `p₁`-perfect, then `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`.  From tagged AxiomMath inputs only
(module docstring). -/
theorem transformOver_preserves_dbCoh_of_isRelativelyPerfect (h08F4 : Tag08F4Input B S hS) (h08F5 :
    Tag08F5Input B S hS)
    (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
    (h08IK : LP26.Tag08IKInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
    (h08HP : LP26.Tag08HPInput B S hS)
    (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
    (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
    (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
    (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
    (hft : Properness.CoherentFiniteTypeInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hEq : Dqc _ E)
    (hEpc : IsPseudoCoherent _ E) (hrel : IsRelativelyPerfect (pullback.fst f₁ f₂) E)
    (A : D B S hS Y₁) (hA : DbCoh Y₁ A) : DbCoh Y₂ ((transformOver f₁ f₂ E).obj A) := by
  have hY₁ : IsNoetherianSpace hZ Y₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ : IsNoetherianSpace hZ Y₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  exact dbCoh_push_of_isProper h08IK h08GK hps hft hN hZ (pullback.snd f₁ f₂) hY₂
    (isProperHom_snd hf₁)
    (dbCoh_tensorObj_pull h08F4 h08F5 h08H4 h08IK hPq h08HP h073B hqcs hiso hle hpt hN hZ
      f₁ f₂ hY₁ hf₂ hEq hEpc hrel hA)

end RelativeFM.Spaces.Dbcoh
