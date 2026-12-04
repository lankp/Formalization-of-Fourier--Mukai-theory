/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.Localizing
import SpacesVerified.Duality.EtaleShriek

/-!
# `t^! ≅ Lt^*` on all of `D_qc` for an étale `t` whose `t^!` respects coproducts

For `t : V ⟶ Y` étale between Noetherian algebraic spaces with a compactification
`c : t = p ∘ j`, if `t^! = Lj^*p^×` respects coproducts then `t^! ≅ Lt^*` on all of `D_qc(Y)`
(`upperShriekIsoPullQcOfPreservesCoproducts`).  This is Stacks 0FWI
(`upperShriekIsoPullQcOfIsEtale`, on `D^+_qc`) on unbounded objects, under the coproduct
hypothesis.  It is the step of Neeman, arXiv:1406.7599 ([Nee23]), proof of **Theorem 6.10**,
that passes from the compactification `X''` of `V ⟶ X` back to `V` (in [Nee23] by
Proposition 6.8 (iii); here directly).

## Main results

* `selfFibreSection`: `m = j' ∘ Δ : V ⟶ Ȳ ×_Y V`, for the base change `c'` of `c` along `t`.
* `selfFibreSectionLeftIso`: `Lm^*Lū^*p^× ≅ Lj^*p^× = t^!`, from `ū ∘ m = j`.
* `selfFibreSectionRightIso`: `Lm^*p'^× ≅ LΔ^*pr₂^! ≅ L𝟙^*` for the base change `p'` of `p` along an
  étale `t` (`selfFibreSndIso`).
* `isIso_whiskerRight_upperTimesBaseChange_selfFibreSection`: `Lm^*` of the base change map of
  `(ū, p', p, t)` is invertible.
* `upperShriekIsoPullQcOfPreservesCoproducts`: `t^! ≅ Lt^*` on `D_qc` for an étale `t` whose `t^!`
  respects coproducts (Stacks 0FWI on unbounded objects …

## Proof

As in `upperShriekIsoPullQcOfIsEtale`: with `W = V ×_Y V`, the diagonal `Δ`, the base change
`c' : pr₂ = p' ∘ j'` of `c` along `t` and `m = j' ∘ Δ`,
`t^! ≅ LΔ^*Lpr₁^*t^! ⟶ LΔ^*pr₂^!Lt^* ≅ Lt^*` (`selfFibreFstIso`, `shriekBaseChange`,
`selfFibreSndIso`).  The middle map is `Lm^*` of the base change map of the cartesian square
`(ū, p', p, t)`; it is invertible by the localizing argument
(`isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts`): `Lm^*Lū^*p^× ≅ Lj^*p^×`
respects coproducts by hypothesis, and `Lm^*p'^×Lt^* ≅ Lt^*` does.  Nothing is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable {V Y : AlgebraicSpaces B S hS} {t : V ⟶ Y} (hYN : IsNoetherian B S hS hZ Y.1)
  (hVN : IsNoetherian B S hS hZ V.1) (c : Compactification t)

/-- `m = j' ∘ Δ : V ⟶ Ȳ ×_Y V`, for the base change `c'` of `c` along `t`. -/
abbrev selfFibreSection : V ⟶ pullback c.p t :=
  selfFibreDiag t ≫ compactificationBaseChangeJ (isPullback_selfFibre t) c

omit hYN hVN in
theorem selfFibreSection_fst : selfFibreSection c ≫ pullback.fst c.p t = c.j := by
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, selfFibreDiag_fst, Category.id_comp]

/-- `Lm^*Lū^*p^× ≅ Lj^*p^× = t^!`, from `ū ∘ m = j`. -/
def selfFibreSectionLeftIso (hp : IsQcqsHom hZ c.p) :
    (upperTimes c.p hp ⋙ pullQc (pullback.fst c.p t)) ⋙ pullQc (selfFibreSection c) ≅
      upperTimes c.p hp ⋙ pullQc c.j :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (quasicoherentDerivedModulePullbackCompIso (selfFibreSection c) (pullback.fst c.p t) ≪≫
      eqToIso (by rw [selfFibreSection_fst]; rfl))

include hVN in
/-- `Lm^*p'^× ≅ LΔ^*pr₂^! ≅ L𝟙^*` for the base change `p'` of `p` along an étale `t`
(`selfFibreSndIso`). -/
def selfFibreSectionRightIso (hét : IsEtale B S hS t.hom)
    (hp' : IsQcqsHom hZ (pullback.snd c.p t)) :
    upperTimes (pullback.snd c.p t) hp' ⋙ pullQc (selfFibreSection c) ≅ pullQc (𝟙 V) :=
  Functor.isoWhiskerLeft _ (quasicoherentDerivedModulePullbackCompIso (selfFibreDiag t)
    (compactificationBaseChangeJ (isPullback_selfFibre t) c)).symm ≪≫ selfFibreSndIso hVN c hét

include hYN hVN in
/-- **`Lm^*` of the base change map of `(ū, p', p, t)` is invertible** when `t^!` respects
coproducts (the localizing argument). -/
theorem isIso_whiskerRight_upperTimesBaseChange_selfFibreSection (hét : IsEtale B S hS t.hom)
    (hcop : ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (upperShriek c hYN.1 hYN.2.1)) :
    IsIso (Functor.whiskerRight (upperTimesBaseChange (IsPullback.of_hasPullback c.p t)
      (pQcqs hZ c hYN.1 hYN.2.1) hVN.1 hVN.2.1 (isFlat_of_isEtale B S hS hét))
      (pullQc (selfFibreSection c))) := by
  have hN := isNoetherian_of_isProper' hZ c.p hYN c.isProper_p
  have hp := pQcqs hZ c hYN.1 hYN.2.1
  have : ∀ E, IsIso ((Functor.whiskerRight (upperTimesBaseChange (IsPullback.of_hasPullback c.p t)
      (pQcqs hZ c hYN.1 hYN.2.1) hVN.1 hVN.2.1 (isFlat_of_isEtale B S hS hét))
      (pullQc (selfFibreSection c))).app E) := fun E =>
    isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts
      (IsPullback.of_hasPullback c.p t) hp c.isProper_p hN hYN hVN (isFlat_of_isEtale B S hS hét)
      (selfFibreSection c) hVN.1 hVN.2.1
      (fun J => by
        have : PreservesColimitsOfShape (Discrete J) (upperTimes c.p hp ⋙ pullQc c.j) := hcop J
        exact preservesColimitsOfShape_of_natIso (selfFibreSectionLeftIso c hp).symm)
      (fun J => by
        have := preservesCoproducts_pullQc t
          (isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y.2 hYN.2.1 hVN.1 t.hom)
          (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ V.2 hVN.2.1 t.hom) J
        have := preservesCoproducts_pullQc (𝟙 V)
          (isQuasiCompact_of_isQuasiCompactSpace B S hS hZ V.2 hVN.2.1 hVN.1 _)
          (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ V.2 hVN.2.1 _) J
        exact preservesColimitsOfShape_of_natIso (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (selfFibreSectionRightIso hVN c hét _)).symm) E
  exact NatIso.isIso_of_isIso_app _

include hYN hVN in
/-- **`t^! ≅ Lt^*` on `D_qc` for an étale `t` whose `t^!` respects coproducts** (Stacks 0FWI on
unbounded objects; [Nee23], proof of Theorem 6.10): for `t : V ⟶ Y` étale between Noetherian
algebraic spaces with a compactification `c`, if `t^! = Lj^*p^×` respects coproducts, then
`t^! ≅ Lt^*`. -/
def upperShriekIsoPullQcOfPreservesCoproducts (hét : IsEtale B S hS t.hom)
    (hcop : ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (upperShriek c hYN.1 hYN.2.1)) :
    upperShriek c hYN.1 hYN.2.1 ≅ pullQc t :=
  have := isIso_whiskerRight_upperTimesBaseChange_selfFibreSection hYN hVN c hét hcop
  (selfFibreSectionLeftIso c _).symm ≪≫
    asIso (Functor.whiskerRight (upperTimesBaseChange (IsPullback.of_hasPullback c.p t)
      (pQcqs hZ c hYN.1 hYN.2.1) hVN.1 hVN.2.1 (isFlat_of_isEtale B S hS hét))
      (pullQc (selfFibreSection c))) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (selfFibreSectionRightIso hVN c hét _) ≪≫
    Functor.isoWhiskerLeft _ (pullQcIdIso V) ≪≫ Functor.rightUnitor _

end RelativeFM.SpacesVerified.Duality

#print axioms
  RelativeFM.SpacesVerified.Duality.isIso_whiskerRight_upperTimesBaseChange_selfFibreSection
#print axioms RelativeFM.SpacesVerified.Duality.upperShriekIsoPullQcOfPreservesCoproducts
