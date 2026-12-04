/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.Transform
import Spaces.QuasiPerfectRest.Proposition512
import Spaces.QuasiPerfectRest.Ballard
import Spaces.QuasiPerfectRest.Theorem518
import Spaces.Properness.Proposition62
import Spaces.Dbcoh.Coherent
import Spaces.Kernels.Basic

/-!
# GL26 Corollary 9.4: the right adjoint of `Φ_K` restricts to `D^b_coh`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`).

**Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`): let
`f_i : Y_i ⟶ S` be proper flat morphisms of Noetherian algebraic spaces and
`K ∈ D_qc(Y₁ ×_S Y₂)` pseudocoherent and relatively perfect over each `Y_i`.  The right adjoint
`Φ_{K^r} : D_qc(Y₂) ⥤ D_qc(Y₁)` of `Φ_K` (Proposition 9.3 (1)) restricts to `D^b_coh`; therefore
`Φ_K ⊣ Φ_{K^r}` on `D^b_coh`.

## What is proved

* `RightAdjointPreservesDbCohStatement`: the statement.  It renders
  "`Φ_{K^r}(D^b_coh(Y₂)) ⊆ D^b_coh(Y₁)`" for
  **every** right adjoint `R` of **every** functor `F : D_qc(Y₁) ⥤ D_qc(Y₂)` representing `Φ_K`
  on `D_qc` (`F ⋙ ι ≅ ι ⋙ Φ_K`).  Right adjoints are unique up to isomorphism and `D^b_coh` is
  closed under isomorphisms, so this is GL26's statement about the right adjoint `Φ_{K^r}` of
  Proposition 9.3 (1), without naming the kernel `K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})`; the form for
  `Φ_{K^r}` and the adjunction on `D^b_coh` are
  `SpacesVerified.BaseChangeAdjoints.dbCoh_obj_of_rightAdjointKernel` and
  `SpacesVerified.BaseChangeAdjoints.exists_adjunction_dbCoh_rightAdjointKernel`.
* `RightAdjointKernelBoundedPseudoCoherentStatement`: the "in particular" clause of **Proposition
  9.3**
  (`prop:right_adjoint_pullback`) at `t = 1`: `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` is bounded and
  pseudo-coherent.  GL26 derives it from Lemma 5.15 (`lem:upper_shriek_coherent_cohomology`,
  open here) and `lem:quasi-perfect_bounded`; it is a premise here, and is derived from
  `Reflexive.UpperShriekPreservesDplusCohStatement` in `Proposition93.lean`
  (`rightAdjointKernelBoundedPseudoCoherentStatement_of_upperShriekCoherent`).
* **`rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel`: Corollary 9.4**, from
  `RightAdjointKernelBoundedPseudoCoherentStatement` (open: it rests on Lemma 5.15) and Proposition
  6.2 (`Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement`, premise `h62`, proved:
  `Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), by GL26's proof:
  1. `K` is `f'₁`-quasi-perfect (Proposition 6.2, "⇒"), so Proposition 5.12 at `G = 𝒪` identifies
     the right adjoint of `Φ_K` with `A ↦ R(f'₂)_*(K' ⊗^L L(f'₁)^*A)` (`transformAdjOfIso`;
     Lemma 9.2 is not needed at `t = 1`);
  2. `K'` is `f'₁`-quasi-perfect by Lemma 5.10 (Ballard, with `𝒪 ∈ Perf`,
     `QuasiPerfectRest.perf_structureObj`; `K'` is the sheaf `R𝓗om` of Lemma 5.10 through the
     counit of the coherator, Lemma 2.11), hence `f'₁`-perfect by Proposition 6.2, `K'` being
     pseudo-coherent (`RightAdjointKernelBoundedPseudoCoherentStatement`), so in `D^-_coh` (Stacks
     08IK);
  3. so `K' ⊗^L L(f'₁)^*A ∈ D^b_coh(Y₁ ×_S Y₂)` for `A ∈ D^b_coh(Y₂)` (relative perfectness and
     Stacks 09J9), and `R(f'₂)_*` preserves `D^b_coh` (`f'₂` proper, Stacks 08GK): the
     proof of Proposition 6.8, (1) ⇒ (2), for the transform from `Y₂` to `Y₁`.
* Helpers used here and by Lemma 10.9: `D^b_coh` is closed under isomorphisms and lies in `D_qc`;
  the projections of `Y₁ ×_S Y₂` are quasi-compact quasi-separated morphisms of qcqs spaces.

## Rendering

`f^!` is written `f^×` (`f'₁` is proper; Lemma 2.22, as in GL26's proof of Proposition 9.3).
`𝐑𝓗om(K, -)` is `qcHom adjZ K` for a coherator `adjZ` of `Y₁ ×_S Y₂` (Lemma 2.11);
`RightAdjointKernelBoundedPseudoCoherentStatement` quantifies over the coherator.

## Inputs

The statements and helpers use none.  `rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel`:
those of Proposition 5.12 (`QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect`),
Lemma 5.10 and of the proof of Proposition 6.8 (Stacks 08IK, 08GK, 09J9 and the support inputs);
premises `h62` and `h93`, proved in `SpacesVerified`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.QuasiPerfect RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Properness RelativeFM.Spaces.Kernels RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`).  Let
`S'` be a Noetherian algebraic space, `f_i : Y_i ⟶ S'` proper and flat (Setup 2.20 with
`t = 1_{S'}`), and `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudocoherent and relatively perfect over each `Y_i`.
For every functor `F : D_qc(Y₁) ⥤ D_qc(Y₂)` representing `Φ_K` on `D_qc` and every right adjoint
`R` of `F`, `R(D^b_coh(Y₂)) ⊆ D^b_coh(Y₁)`.  (Module docstring: `R ≅ Φ_{K'}` by Proposition 9.3.) -/
def RightAdjointPreservesDbCohStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsPseudoCoherent _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
      ∀ (F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)
        (_ : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K)
        (R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory) (_ : F ⊣ R)
        (A : (Dqc Y₂).FullSubcategory), DbCoh Y₂ A.obj → DbCoh Y₁ (R.obj A).obj

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Helpers -/

section Helpers

variable {X : AlgebraicSpaces B S hS}

/-- `D^b_coh(X)` is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_dbCoh : (DbCoh X).IsClosedUnderIsomorphisms :=
  ⟨fun e h => ⟨Perfectness.dbqc_of_iso e h.1, isPseudoCoherent_of_iso e h.2⟩⟩

/-- `D^b_coh(X) ⊆ D_qc(X)`. -/
theorem dbCoh_le_dqc : DbCoh X ≤ Dqc X := fun _ h => h.1.2

variable {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'}
  {f₂ : Y₂ ⟶ S'}

variable (hZ f₁ f₂) in
/-- The projections of `Y₁ ×_{S'} Y₂` are quasi-compact and quasi-separated morphisms of
quasi-compact quasi-separated spaces when `f₁`, `f₂` are proper and the spaces Noetherian. -/
theorem isQcqsHom_fst (hY₁ : IsNoetherianSpace hZ Y₁) (hW : IsNoetherianSpace hZ (pullback f₁ f₂))
    (hf₂ : IsProperHom f₂) : IsQcqsHom hZ (pullback.fst f₁ f₂) :=
  ⟨hW.1, hW.2.1, hY₁.2.1, isQuasiCompact_of_isProper (isProperHom_fst hf₂),
    isQuasiSeparated_of_isProper (isProperHom_fst hf₂)⟩

variable (hZ f₁ f₂) in
/-- The second projection, as `isQcqsHom_fst`. -/
theorem isQcqsHom_snd (hY₂ : IsNoetherianSpace hZ Y₂) (hW : IsNoetherianSpace hZ (pullback f₁ f₂))
    (hf₁ : IsProperHom f₁) : IsQcqsHom hZ (pullback.snd f₁ f₂) :=
  ⟨hW.1, hW.2.1, hY₂.2.1, isQuasiCompact_of_isProper (isProperHom_snd hf₁),
    isQuasiSeparated_of_isProper (isProperHom_snd hf₁)⟩

end Helpers

/-! ### Proposition 9.3, "in particular", at `t = 1` -/

/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), **"in particular" clause, at `t = 1`**: in
Setup 2.20 (`S'` Noetherian, `f_i` proper flat), for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and
relatively perfect over `Y₂`, the kernel `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` of the right adjoint of
`Φ_K` is bounded and pseudo-coherent.  `𝐑𝓗om` is `qcHom adjZ` for any coherator `adjZ` (Lemma
2.11); `f'₁ = pullback.snd f₁ f₂`.  GL26: from Lemma 5.15 and `lem:quasi-perfect_bounded`. -/
def RightAdjointKernelBoundedPseudoCoherentStatement (h08FA : Tag08FAInput B S hS) (h0E55 :
    Tag0E55Input B S hS) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : (Dqc (pullback f₁ f₂)).FullSubcategory, IsPseudoCoherent _ K.obj →
      IsRelPerfOverSnd f₁ f₂ K.obj →
      ∀ (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
        {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
        (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q),
        Dbqc _ ((qcHom adjZ K).obj
            ((upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp).obj
              (QuasiPerfectRest.structureQcObj Y₂))).obj ∧
          IsPseudoCoherent _ ((qcHom adjZ K).obj
            ((upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp).obj
              (QuasiPerfectRest.structureQcObj Y₂))).obj

/-! ### Corollary 9.4 -/

section Proof

variable (hassoc : Mates.PullTensorAssocInput B S hS)
  (hbraid : Mates.PullTensorBraidingInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (h0E55 : Tag0E55Input B S hS)
  (hT : Mates.TensorHomDiagonalPerfectInput B S hS) (h0A8A : Tag0A8AInput B S hS)
  (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h0CR4 : Tag0CR4Input B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (htr : QcohTruncLEInput B S hS)
  (h09JB : Tag09JBInput B S hS) (hGEt : Perfectness.PerfectTensorGEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))

set_option maxHeartbeats 800000 in
-- Elaborating this proof (large instance terms) exceeds the default limits.
set_option maxRecDepth 8000 in
include hassoc hbraid h08F4 h08F5 h08FA h08IN h0E55 hT h0A8A h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq
  h0CR4 h08FAb htr h09JB hGEt hpt h08IK h08IKp h08H4 h08HP h073B hqcs hiso hle h08GK hps hft
  hN h62 in
/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`), **from
the "in particular" clause of Proposition 9.3** (`h93`, which rests on Lemma 5.15; both are proved
in `SpacesVerified`, `rightAdjointKernelBoundedPseudoCoherentStatement_unconditional`), by GL26's
proof (module docstring): Proposition 5.12 identifies the right adjoint with
`A ↦ R(f'₂)_*(K' ⊗^L L(f'₁)^*A)`; `K'` is `f'₁`-quasi-perfect (Lemma 5.10), hence `f'₁`-perfect
(Proposition 6.2, `h62`, proved: `Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`);
then the argument of Proposition 6.8, (1) ⇒ (2), for the transform from `Y₂` to `Y₁`. -/
theorem rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel (h93 :
    RightAdjointKernelBoundedPseudoCoherentStatement h08FA h0E55) :
    RightAdjointPreservesDbCohStatement B S hS := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc _ h2 F e R adj A hA
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hp₁ := isQcqsHom_fst hZ f₁ f₂ hY₁ hW hf₂
  have hp₂ := isQcqsHom_snd hZ f₁ f₂ hY₂ hW hf₁
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  let adjZ := coheratorAdj h0CR4 hZ _ hW.1 hW.2.1
  let adjY₂ := coheratorAdj h0CR4 hZ Y₂ hY₂.1 hY₂.2.1
  have hKm : DminusCoh _ K := dminusCoh_of_isPseudoCoherent h08IKp hZ hW hKq hKpc
  have hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K :=
    (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) K hKm).1.1 h2
  -- Proposition 5.12 at `G = 𝒪`: the right adjoint is `Φ_{K'}`
  have h512 := isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect (hassoc := hassoc) (hbraid :=
      hbraid) (h08F4 := h08F4)
    (h08F5 := h08F5) (h08FA := h08FA) (h0E55 := h0E55) (h08IN := h08IN) (hT := hT) (h0A8A := h0A8A)
    (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8) (hsuppT := hsuppT) (h0AEC := h0AEC)
    (h0AED := h0AED) (hPq := hPq) (pullback.snd f₁ f₂) hp₂ hY₂.1 adjZ adjY₂ Kq hqp
    (QuasiPerfectRest.structureQcObj Y₂)
  have h512' : ∀ A, IsIso (tensorComparisonQc hassoc hbraid h08F4 h08F5 h08FA h08IN
      (pullback.snd f₁ f₂) h0E55 hp₂ adjZ Kq (QuasiPerfectRest.structureQcObj Y₂) A) := fun A =>
    NatIso.isIso_app_of_isIso (tensorComparisonQcNatTrans hassoc hbraid h08F4 h08F5 h08FA h08IN
      (pullback.snd f₁ f₂) h0E55 hp₂ adjZ Kq (QuasiPerfectRest.structureQcObj Y₂)) A
  let K' := (qcHom adjZ Kq).obj ((upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp₂).obj
    (QuasiPerfectRest.structureQcObj Y₂))
  let adj₀ := transformAdjOfIso hassoc hbraid h08F4 h08F5 h08FA h08IN h0E55 (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) (hp₂ := hp₂) adjZ Kq hp₁.qc hp₁.qs
    h512' K' (Iso.refl _)
  let iF : F ≅ transform h08F4 h08F5 h08FA (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂.qc hp₂.qs
      Kq := (((Dqc Y₂).fullyFaithfulι.whiskeringRight _).preimageIso e)
  let iR := adj.rightAdjointUniq (adj₀.ofNatIsoLeft iF.symm)
  refine (DbCoh Y₁).prop_of_iso ((Dqc Y₁).ι.mapIso (iR.app A)).symm ?_
  change DbCoh Y₁ ((push (pullback.fst f₁ f₂)).obj
    (tensorObj K'.obj ((pull (pullback.snd f₁ f₂)).obj A.obj)))
  -- `K'` is `f'₁`-perfect: Lemma 5.10 and Proposition 6.2
  obtain ⟨-, hK'pc⟩ := h93 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ Kq hKpc h2 hp₂ adjZ
  have hB := isQuasiPerfect_sheafHomObj_upperTimes_of_perf (h08F4 := h08F4) (h08F5 := h08F5) (h08FA
      := h08FA) (h0E55 := h0E55)
    (h08IN := h08IN) (h0CR4 := h0CR4) (h0A8A := h0A8A) (h08FAb := h08FAb) (htr := htr) (hPq := hPq)
    (h09JB := h09JB) (hGEt := hGEt) (hpt := hpt) (pullback.snd f₁ f₂) hp₂ hY₂.1 hqp hKpc
    (QuasiPerfectRest.structureQcObj Y₂) (perf_structureObj Y₂)
  have hK'qp : IsQuasiPerfect (pullback.snd f₁ f₂) K'.obj :=
    isQuasiPerfect_of_iso
      (@asIso _ _ _ _ (adjZ.counit.app _) (isIso_counit_app_of_mem adjZ hB.1)).symm hB
  have hK'rel : IsRelativelyPerfect (pullback.snd f₁ f₂) K'.obj :=
    (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) _
      (dminusCoh_of_isPseudoCoherent h08IKp hZ hW K'.property hK'pc)).1.2 hK'qp
  have hT' : DbCoh _ (tensorObj K'.obj ((pull (pullback.snd f₁ f₂)).obj A.obj)) :=
    ⟨hK'rel.2 A.obj hA.1, isPseudoCoherent_tensorObj h08IK hZ hW h08F5 hPq h08HP h073B hqcs
      hiso hle hpt K'.property hK'pc (h08F4 _ A.obj hA.1.2) (h08H4 _ A.obj hA.2)⟩
  exact dbCoh_push_of_isProper h08IK h08GK hps hft hN hZ (pullback.fst f₁ f₂) hY₁
    (isProperHom_fst hf₂) hT'

end Proof

end RelativeFM.Spaces.BaseChangeAdjoints
