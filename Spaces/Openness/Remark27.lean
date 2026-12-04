/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Openness.Inputs
import Spaces.Equivalences.Intrinsic
import Spaces.DescentAscent.Lemma109
import Spaces.Dbcoh.Converse
import Spaces.Dbcoh.Corollary14
import Spaces.Statements.Main

/-!
# GL26 Remark 2.7, the case of `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
over algebraic spaces.

**Remark 2.7** (`rem:rel_perfect_is_free`).  Let `f_i : Y_i ⟶ S` be proper morphisms of
Noetherian algebraic spaces.  Let `K ∈ D^-_coh(Y₁ ×_S Y₂)`.  If `Φ_K` induces an equivalence on
any of `D_qc`, `D^-_coh`, `D^b_coh` or `Perf`, then `K` is relatively perfect over each `Y_i`.

## What is proved

* `isRelPerfOver_of_isEquivalenceOn_dqc`: **the case of `D_qc`, without Remark 2.6**: if
  `Φ_K : D_qc(Y₁) ⟶ D_qc(Y₂)` is an equivalence, then `K` is relatively perfect over each `Y_i`.  A
  lemma of the `Spaces` closure, used in the proof of Theorem 12.9 (`thm:fm_locus_weak_approx`,
  `Spaces/Openness/Theorem129.lean`), whose premises do not include Remark 2.6.  Remark 2.7 itself,
  with GL26's proof through Remark 2.6, is `Equivalences.isRelPerfOver_of_isEquivalenceOn`.

## Proof

By Corollary 1.4 (`cor:preservation`, `h14`) it suffices that `Φ_K(Perf(Y₁)) ⊆ Perf(Y₂)` and
`Φ_K(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`.

* `Perf`: an equivalence preserves compact objects, and the compact objects of `D_qc(Y_i)` are
  the perfect ones (Stacks 09M8).
* `D^b_coh`: for `A ∈ D^b_coh(Y₁)` and `B = Φ_K(A)`:
  `B` is pseudo-coherent, since `L(p₁)^*A` and `K` are (Stacks 09J9 on the Noetherian space
  `Y₁ ×_S Y₂`) and `R(p₂)_*` is proper (`isPseudoCoherent_push_of_isProper`); and `B` is bounded
  below by GL26 Lemma 6.1 (`lem:boundedness_via_coaisle`, `h61`): for a compact generator `G₂` of
  `D_qc(Y₂)`, `Hom(G₂[t], B) ≅ Hom((Φ_K⁻¹G₂)[t], A)`, which vanishes for `t ≫ 0` because
  `Φ_K⁻¹G₂` is compact, hence perfect, hence bounded above, and `A` is bounded below.
  So Remark 2.6 is not needed: `Φ_K` has a kernel in `D^-_coh`, and only boundedness below has to
  be transported along the equivalence.

## Premises and inputs

`h14 : Dbcoh.RelativelyPerfectIffPreservesStatement` (GL26 Corollary 1.4),
`h61 : Dbcoh.ExistsIsGEIffHomShiftEqZeroStatement` (GL26 Lemma 6.1, proved by
`Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero`), `ProperPushforwardMinusCohInput` and the tagged
inputs of the lemmas quoted.

## Non-vacuity

`Spaces/Openness/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.BaseChangeAdjoints RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Equivalences RelativeWeakApprox

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Remark

variable (h14 : RelativelyPerfectIffPreservesStatement B S hS)
    (h61 : ExistsIsGEIffHomShiftEqZeroStatement B S hS)
  (hpush : ProperPushforwardMinusCohInput B S hS)
  (h06 : Tag06UQInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (hsuppT : SupportTriangulatedInput B S hS) (h0AEC : Tag0AECInput B S hS)
  (h0AED : Tag0AEDInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

set_option maxHeartbeats 400000 in
-- `Φ_K = Rp₂_* ∘ (- ⊗ K) ∘ Lp₁^*` on `D_qc` is a large term: its shift structure, the equivalence
-- and the transport of compact objects are elaborated in one proof
set_option synthInstance.maxHeartbeats 400000 in
-- the shift structure of `Φ_K` (as in `tfae_fFOrEquivOn_dqc_dbCoh_perf_core`)
include h14 h61 hpush h06 h09M8 hsuppT h0AEC h0AED h08F4 h08F5 h08FA h08H4 h08IK h08IKp hPq h08HP
  h073B hqcs hiso hle hpt hN hGEt hLEt hO in
/-- **The case of `D_qc` of Remark 2.7** (`rem:rel_perfect_is_free`), without Remark 2.6: let
`f_i : Y_i ⟶ S'` be proper morphisms with `S'` Noetherian and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If
`Φ_K` is an equivalence `D_qc(Y₁) ⟶ D_qc(Y₂)`, then `K` is relatively perfect over each `Y_i`.

From Corollary 1.4 (`h14`) and Lemma 6.1 (`h61`) (module docstring).  Remark 2.7 with GL26's proof
is `Equivalences.isRelPerfOver_of_isEquivalenceOn`. -/
theorem isRelPerfOver_of_isEquivalenceOn_dqc (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K)
    (hKe : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) :
    IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have := Dqc_isTriangulated h06 Y₁
  have := Dqc_isTriangulated h06 Y₂
  have := Dqc_isTriangulated h06 (pullback f₁ f₂)
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y₂
  have hKq : Dqc _ K := Properness.dqc_of_dminusCoh hK
  have hKpc : IsPseudoCoherent _ K := Properness.isPseudoCoherent_of_dminusCoh h08IKp hZ hW hK
  have hp₂ := isQcqsHom_snd hZ f₁ f₂ hY₂ hW hf₁
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  -- `Φ_K` on `D_qc`, an equivalence
  let F := pullQc h08F4 (pullback.fst f₁ f₂) ⋙ tensorQcRight h08F5 Kq ⋙
    pushQc h08FA (pullback.snd f₁ f₂) hp₂.qc hp₂.qs
  let e := transformDqcIso h08F4 h08F5 h08FA f₁ f₂ hp₂.qc hp₂.qs Kq
  have hFe : F.IsEquivalence :=
    ((isEquivalenceOn_iff_of_iso e le_rfl le_rfl).trans
      (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property))).1 hKe
  have hFadd : F.asEquivalence.functor.Additive :=
    RelativeFM.Adjunction.left_adjoint_additive_of_pretriangulated F.asEquivalence.toAdjunction
  have hFu : F.Full := hFe.full
  have hFa : F.Faithful := hFe.faithful
  have hFz : F.PreservesZeroMorphisms :=
    have : F.Additive := hFadd
    inferInstance
  have hcomp : ∀ P : (Dqc Y₁).FullSubcategory,
      SumUniverse.IsCompactAb.{u} (F.obj P) ↔ SumUniverse.IsCompactAb.{u} P :=
    fun P => SumUniverse.isCompactAb_functor_obj_iff F.asEquivalence P
  obtain ⟨h14a, h14b⟩ := h14 hZ f₁ f₂ hS' hf₁ hf₂ K hK
  refine ⟨h14a.2 fun A hA => ?_, h14b.2 fun A hA => ?_⟩
  · -- `Φ_K(D^b_coh) ⊆ D^b_coh`
    have hAq : Dqc Y₁ A := hA.1.2
    let Aq : (Dqc Y₁).FullSubcategory := ⟨A, hAq⟩
    have hBq : Dqc Y₂ ((transformOver f₁ f₂ K).obj A) := (F.obj Aq).property
    -- `B = Φ_K(A)` is pseudo-coherent
    have hPq' : Dqc _ ((pull (pullback.fst f₁ f₂)).obj A) := h08F4 _ A hAq
    have hT : IsPseudoCoherent _ (tensorObj ((pull (pullback.fst f₁ f₂)).obj A) K) :=
      isPseudoCoherent_tensorObj h08IK hZ hW h08F5 hPq h08HP h073B hqcs hiso hle hpt hPq'
        (h08H4 _ A hA.2) hKq hKpc
    have hBpc : IsPseudoCoherent Y₂ ((transformOver f₁ f₂ K).obj A) :=
      isPseudoCoherent_push_of_isProper hpush h08IKp hN hZ (pullback.snd f₁ f₂) hY₂
        (isProperHom_snd hf₁) (h08F5 _ _ _ hPq' hKq) hT
    obtain ⟨b, hb⟩ := (Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hY₂ hBq hBpc).1
    -- `B` is bounded below: Lemma 6.1 for a compact generator of `D_qc(Y₂)`
    obtain ⟨G₂, hG₂⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y₂ hY₂.1 hZ
      hY₂.2.1
    let G₂' : (Dqc Y₂).FullSubcategory := G₂
    let Q : (Dqc Y₁).FullSubcategory := F.asEquivalence.inverse.obj G₂'
    let ε : F.obj Q ≅ G₂' := F.asEquivalence.counitIso.app G₂'
    have hQc : SumUniverse.IsCompactAb.{u} Q :=
      (hcomp Q).1 (SumUniverse.isCompactAb_of_iso ε.symm
        ((Stacks.isCompactObject_iff_sumUniverse_isCompactAb G₂').1 hG₂.1))
    have hQp : Perf Y₁ Q.obj := (isCompactAb_iff_perf h09M8 hY₁.1 hY₁.2.1 Q).1 hQc
    obtain ⟨⟨-, c, -, hc⟩, -⟩ :=
      (Perfectness.dbqc_iff _).1 (dbqc_of_perf hPq h08F5 hGEt hLEt hO hY₁.1 hQp)
    obtain ⟨⟨a, -, ha, -⟩, -⟩ := (Perfectness.dbqc_iff _).1 hA.1
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, ((Dqc Y₂).ι.obj (F.obj Aq)).IsGE a' := by
      refine (h61 hZ Y₂ hY₂.1 hY₂.2.1 G₂ hG₂ ((Dqc Y₂).ι.obj (F.obj Aq)) (F.obj Aq).property).2
        ⟨max 0 (c - a + 1), le_max_left _ _, fun t ht => ?_⟩
      -- maps `Q[t] ⟶ A` vanish in `D(Y₁)`
      have h₁ : ∀ g : (Q.obj)⟦t⟧ ⟶ A, g = 0 := by
        intro g
        have : DerivedCategory.TStructure.t.IsLE (Q.obj⟦t⟧) (c - t) :=
          DerivedCategory.TStructure.t.isLE_shift Q.obj c t (c - t) (by omega)
        have : DerivedCategory.TStructure.t.IsLE (Q.obj⟦t⟧) (a - 1) :=
          DerivedCategory.TStructure.t.isLE_of_le _ (c - t) (a - 1)
            (by have := le_max_right 0 (c - a + 1); omega)
        have : DerivedCategory.TStructure.t.IsGE A a := ha
        exact DerivedCategory.TStructure.t.zero g (a - 1) a (by omega)
      -- hence in `D_qc(Y₁)`, hence after `Φ_K`, hence from `G₂[t]`
      have h₂ := (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc Y₁).ι Q Aq t).2 h₁
      have hCS : F.CommShift ℤ := inferInstance
      -- (instances passed explicitly: the search for `F.Full` through the composite is slow)
      have h₃ := (@forall_shift_hom_eq_zero_iff_of_fullyFaithful _ _ _ _ _ _ _ _ F hCS hFu hFa hFz Q
        Aq t).1 h₂
      have h₄ : ∀ g : G₂'⟦t⟧ ⟶ F.obj Aq, g = 0 := fun g => by
        rw [← cancel_epi ((shiftFunctor _ t).map ε.hom), comp_zero]
        exact h₃ _
      exact (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc Y₂).ι G₂' (F.obj Aq) t).1 h₄
    have ha'' : ((transformOver f₁ f₂ K).obj A).IsGE a' := ha'
    exact ⟨(Perfectness.dbqc_iff _).2
      ⟨⟨a', b, ha'', (DerivedCategory.isLE_iff _ b).2 hb⟩, hBq⟩, hBpc⟩
  · -- `Φ_K(Perf) ⊆ Perf`
    have hAq : Dqc Y₁ A := hPq Y₁ A hA
    exact (isCompactAb_iff_perf h09M8 hY₂.1 hY₂.2.1 (F.obj ⟨A, hAq⟩)).1
      ((hcomp ⟨A, hAq⟩).2 ((isCompactAb_iff_perf h09M8 hY₁.1 hY₁.2.1 ⟨A, hAq⟩).2 hA))

end Remark

end RelativeFM.Spaces.Openness
