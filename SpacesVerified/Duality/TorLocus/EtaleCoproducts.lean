/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.EtaleUpperShriek

/-!
# `La^*g^×` respects coproducts, given a compactification of `a` (Neeman, Theorem 6.10)

The assembly of Neeman, *An improvement on the base-change theorem and the functor f^!*,
arXiv:1406.7599 ([Nee23]), proof of **Theorem 6.10**, for the trivial square (`v = id`): let
`g : X ⟶ Z` be proper and `a : V ⟶ X` étale, between Noetherian algebraic spaces, and let
`c : a = q' ∘ i` be a compactification of `a` (in [Nee23], the closure `X''` of `V` in
`P(S') ×_X P(g^*T')`) such that both `a^! = Li^*q'^×` and `Li^*(g ∘ q')^×` respect coproducts.
Then `La^*g^× : D_qc(Z) ⥤ D_qc(V)` respects coproducts.

Proof: `La^* ≅ a^! = Li^*q'^×` (`upperShriekIsoPullQcOfPreservesCoproducts`, the step that
replaces [Nee23, Proposition 6.8 (iii)]), so `La^*g^× ≅ Li^*q'^×g^× ≅ Li^*(g ∘ q')^×`.
Nothing is assumed.

## Main results

* `preservesCoproducts_upperTimes_comp_pullQc_of_compactification`: `La^*g^×` respects coproducts,
  given a compactification of `a` ([Nee23], proof of Theorem 6.10, for `v = id`).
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

variable {V X Z : AlgebraicSpaces B S hS} {g : X ⟶ Z} {a : V ⟶ X}

/-- **`La^*g^×` respects coproducts, given a compactification of `a`** ([Nee23], proof of
Theorem 6.10, for `v = id`): for `g` proper, `a` étale and a compactification `c : a = q' ∘ i`
with `Li^*q'^×` and `Li^*(g ∘ q')^×` respecting coproducts, `La^*g^×` respects coproducts. -/
theorem preservesCoproducts_upperTimes_comp_pullQc_of_compactification (c : Compactification a)
    (hg : IsQcqsHom hZ g) (hXN : IsNoetherian B S hS hZ X.1) (hVN : IsNoetherian B S hS hZ V.1)
    (hét : IsEtale B S hS a.hom) (hpg : IsQcqsHom hZ (c.p ≫ g))
    (hc_cop : ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (upperShriek c hXN.1 hXN.2.1))
    (hcg_cop : ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (upperTimes (c.p ≫ g) hpg ⋙ pullQc c.j))
    (J : Type u) : PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc a) := by
  have hp := pQcqs hZ c hXN.1 hXN.2.1
  have eA : upperTimes g hg ⋙ pullQc a ≅ upperTimes (c.p ≫ g) hpg ⋙ pullQc c.j :=
    Functor.isoWhiskerLeft _
      (upperShriekIsoPullQcOfPreservesCoproducts hXN hVN c hét hc_cop).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (upperTimesCompIso (tag08FA B S hS) (tag0E55 B S hS) c.p g hp hg
        hpg).symm _
  have := hcg_cop J
  exact preservesColimitsOfShape_of_natIso eA.symm

end RelativeFM.SpacesVerified.Duality

#print axioms
  RelativeFM.SpacesVerified.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_compactification
