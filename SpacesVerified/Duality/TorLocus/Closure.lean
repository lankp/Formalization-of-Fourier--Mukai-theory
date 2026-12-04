/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Domination

/-!
# The closure of a locally closed subspace (Neeman, proof of Theorem 6.10)

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), proof of **Theorem 6.10**: the stack-theoretic closure `X''` of `V` in a space `P`
(there `P(S') ×_X P(g^*T')`), when `V ⟶ P` is a locally closed immersion.  For a closed immersion
`t : T ⟶ P₀` into an open subspace `s : P₀ ⟶ P` with `s ∘ t` quasi-compact, the scheme-theoretic
image `Z̄` of `s ∘ t` (Stacks 082X) is a closed subspace `ι : Z̄ ⟶ P`, `T ⟶ Z̄` is an open
immersion (Stacks 088G), and `Z̄ ×_P P₀ = T`: the canonical `T ⟶ Z̄ ×_P P₀` is an open immersion
with dense image which is also a closed immersion, hence an isomorphism
(`exists_isPullback_closure`).

The argument is that of `isPullback_of_isOpenImmersion_of_denseRange`
(`SpacesVerified/Duality/Domination.lean`), with the closed immersion `t` in place of a section.
Nothing is assumed: every input is an AxiomMath theorem.

## Main results

* `exists_isPullback_closure`: The closure of a locally closed subspace ([Nee23], proof of Theorem
  6.10).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

universe u

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {T P₀ P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **The closure of a locally closed subspace** ([Nee23], proof of Theorem 6.10): for a closed
immersion `t : T ⟶ P₀` and an open immersion `s : P₀ ⟶ P` with `s ∘ t` quasi-compact, there are
an algebraic space `Z̄`, an open immersion `k : T ⟶ Z̄` and a closed immersion `ι : Z̄ ⟶ P` with
`ι ∘ k = s ∘ t` and the square `(k, t, ι, s)` cartesian: `Z̄ ×_P P₀ = T`. -/
theorem exists_isPullback_closure (hT : IsAlgebraicSpace B S hS T)
    (hP₀ : IsAlgebraicSpace B S hS P₀) (hP : IsAlgebraicSpace B S hS P) {t : T ⟶ P₀} {s : P₀ ⟶ P}
    (ht : IsClosedImmersion B S hS t) (hs : IsOpenImmersion B S hS s)
    (hqc : IsQuasiCompact B S hS (t ≫ s)) :
    ∃ (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B S hS Z) (k : T ⟶ Z)
      (ι : Z ⟶ P), IsOpenImmersion B S hS k ∧ IsClosedImmersion B S hS ι ∧ IsPullback k t ι s := by
  have himm : IsImmersion B S hS (t ≫ s) :=
    isImmersion_comp B S hS _ _ (isImmersion_of_isClosedImmersion B S hS ht)
      (isImmersion_of_isOpenImmersion B S hS hs)
  obtain ⟨hopen, -, -, -, hdense⟩ :=
    isOpenImmersion_and_dense_toSchemeTheoreticImage_of_qc_or_reduced B S hS hT hP (t ≫ s) himm
      (Or.inl hqc)
  have hG := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS (t ≫ s) hP
  have hk := toSchemeTheoreticImage_ι B S hS (t ≫ s)
  set k := toSchemeTheoreticImage B S hS (t ≫ s)
  set ι := (schemeTheoreticImageSubfunctor B S hS (t ≫ s)).ι
  have hZ := hG.1
  have hPb : IsAlgebraicSpace B S hS (pullback ι s) :=
    AlgebraicGeometry.isAlgebraicSpace_pullback B S hS ι s hZ hP₀ hP
  let φ : T ⟶ pullback ι s := pullback.lift k t hk
  have hφ₁ : φ ≫ pullback.fst ι s = k := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd ι s = t := pullback.lift_snd _ _ _
  have hfst : IsOpenImmersion B S hS (pullback.fst ι s) :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).of_isPullback (IsPullback.of_hasPullback ι s).flip hs
  have : Mono (pullback.fst ι s) := mono_of_isOpenImmersion B S hS _ hfst
  have hφo : IsOpenImmersion B S hS φ := isOpenImmersion_of_comp_mono B S hS φ (pullback.fst ι s)
    (by rw [hφ₁]; exact hopen)
  -- `φ` has dense image
  have hφd : Dense (Set.range (pointsMap B S hS T φ)) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hx⟩ := hne
    have hU' : IsOpen ((pointsMap B S hS _ (pullback.fst ι s)) '' U) :=
      isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hfst U hU
    obtain ⟨_, ⟨u, hu, rfl⟩, ⟨y, hy⟩⟩ :=
      (dense_iff_inter_open.1 hdense) _ hU' ⟨_, ⟨x, hx, rfl⟩⟩
    refine ⟨u, hu, y, ?_⟩
    apply pointsMap_injective_of_mono B S hS (pullback.fst ι s)
    rw [← pointsMap_comp_apply, hφ₁, hy]
  -- `φ ∘ pr₂ = t` is a closed immersion and `pr₂` is separated, so `φ` is a closed immersion
  have hsndc : IsClosedImmersion B S hS (pullback.snd ι s) :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).of_isPullback (IsPullback.of_hasPullback ι s) hG.2
  have hφc : IsClosedImmersion B S hS φ :=
    isClosedImmersion_of_comp_of_isSeparated B S hS φ (pullback.snd ι s) (by rw [hφ₂]; exact ht)
      (isSeparated_of_isClosedImmersion B S hS _ hsndc)
  have hcl : IsClosed (Set.range (pointsMap B S hS T φ)) :=
    (isClosedImmersion_iff_isClosed_range_pointsMap B S hS hPb φ
      (isImmersion_of_isClosedImmersion B S hS hφc)).1 hφc
  have hsurj : Function.Surjective (pointsMap B S hS T φ) := by
    rw [← Set.range_eq_univ, ← hcl.closure_eq]
    exact hφd.closure_eq
  have : IsIso φ := isIso_of_isOpenImmersion_of_surjective_pointsMap B S hS φ hφo hsurj
  refine ⟨_, hZ, k, ι, hopen, hG.2, ?_⟩
  exact IsPullback.of_iso (IsPullback.of_hasPullback ι s) (asIso φ).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp [← hφ₁]) (by simp [← hφ₂]) (by simp) (by simp)

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.exists_isPullback_closure
