/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.EtaleCoproducts
import SpacesVerified.Duality.TorLocus.Closure
import SpacesVerified.Duality.TorLocus.PerfectCancellation
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothFlat
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothLocalAtSource

/-!
# `La^*g^×` respects coproducts when `V` embeds into a smooth proper `P` (Neeman, Theorem 6.10)

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), proof of **Theorem 6.10**, for the trivial square (`v = id`), with [Nee23, Lemma 6.9]
replaced by an embedding into a smooth proper space: let `g : X ⟶ Z` be proper and `a : V ⟶ X`
étale with `g ∘ a` perfect, between Noetherian algebraic spaces, and suppose that `g ∘ a`
factors as a closed immersion `e : V ⟶ V₀` into an open subspace `s₀ : V₀ ⟶ P` of a smooth
proper `π : P ⟶ Z` (in the application `P = ℙⁿ_Z` over an affine `Z`).  Then
`La^*g^× : D_qc(Z) ⥤ D_qc(V)` respects coproducts.

## Main results

* `isSmooth_of_isPullback'`: Smoothness of morphisms of algebraic spaces is stable under base change
  (Stacks 03ZE).
* `preservesCoproducts_upperTimes_comp_pullQc_of_locallyClosedEmbedding`: `La^*g^×` respects
  coproducts when `V` embeds into a smooth proper space ([Nee23], proof of Theorem 6.10, for …

## Proof

Let `P_X = P ×_Z X` with projections `f_P`, `π_X`, let `V₀_X = V₀ ×_P P_X ⊂ P_X` and let
`i' : V ⟶ V₀_X` be induced by `e` and `a`; it is a closed immersion, `V₀_X ⟶ V₀` being
separated.  The closure `X''` of `V` in `P_X` (`exists_isPullback_closure`) is a compactification
`c : a = q' ∘ i` of `a`, with `q' = π_X ∘ ι` and `X'' ×_{P_X} V₀_X = V`.  Then:

* `Li^*q'^×` respects coproducts by [Nee23, Lemma 6.5 (ii)]
  (`preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect`) for `q' = π_X ∘ ι`, `π_X` being
  smooth and proper and `i'` perfect (`i'` followed by the smooth `V₀_X ⟶ X` is the étale `a`;
  `isPerfect_of_comp_of_isSmooth`);
* `Li^*(g ∘ q')^×` respects coproducts by the same lemma for `g ∘ q' = π ∘ (f_P ∘ ι)` and the
  cartesian square `X'' ×_P V₀ = V`, `e` being perfect (`e` followed by the smooth `V₀ ⟶ Z` is
  the perfect `g ∘ a`);

and `preservesCoproducts_upperTimes_comp_pullQc_of_compactification` concludes.  Nothing is
assumed.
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

variable {V X Z P V₀ : AlgebraicSpaces B S hS} {g : X ⟶ Z} {a : V ⟶ X} {π : P ⟶ Z}
  {s₀ : V₀ ⟶ P} {e : V ⟶ V₀}

/-- Smoothness of morphisms of algebraic spaces is stable under base change (Stacks 03ZE). -/
theorem isSmooth_of_isPullback' {W X' Y' Z' : AlgebraicSpaces B S hS} {p : W ⟶ X'}
    {q : W ⟶ Y'} {f : X' ⟶ Z'} {h : Y' ⟶ Z'} (sq : IsPullback p q f h)
    (hh : IsSmooth B S hS h.hom) : IsSmooth B S hS p.hom :=
  (isSmooth_isStableUnderBaseChange_of_isLocalAtSource B S hS inferInstance).of_isPullback sq.flip
    hh

/-- **`La^*g^×` respects coproducts when `V` embeds into a smooth proper space** ([Nee23], proof
of Theorem 6.10, for `v = id`): see the module docstring. -/
theorem preservesCoproducts_upperTimes_comp_pullQc_of_locallyClosedEmbedding
    (hw : e ≫ s₀ ≫ π = a ≫ g) (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom)
    (hXN : IsNoetherian B S hS hZ X.1) (hZN : IsNoetherian B S hS hZ Z.1)
    (hVN : IsNoetherian B S hS hZ V.1) (hV₀N : IsNoetherian B S hS hZ V₀.1)
    (hπp : IsProper B S hS π.hom)
    (hπs : IsSmooth B S hS π.hom) (hs₀ : IsOpenImmersion B S hS s₀.hom)
    (he : IsClosedImmersion B S hS e.hom) (hét : IsEtale B S hS a.hom)
    (hperf : Space.IsPerfect B S hS (a ≫ g).hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc a) := by
  -- `P_X = P ×_Z X` and `V₀_X = V₀ ×_P P_X`
  have sqP := IsPullback.of_hasPullback π g
  have sq₀ := IsPullback.of_hasPullback s₀ (pullback.fst π g)
  set fP := pullback.fst π g
  set πX := pullback.snd π g
  set t₀ := pullback.fst s₀ fP
  set sX := pullback.snd s₀ fP
  have hPN := isNoetherian_of_isProper' hZ π hZN hπp
  have hπXp : IsProper B S hS πX.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback
    sqP hπp
  have hfPp : IsProper B S hS fP.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback
    sqP.flip hgp
  have hPXN := isNoetherian_of_isProper' hZ πX hXN hπXp
  have hsX : IsOpenImmersion B S hS sX.hom := isOpenImmersion_of_isPullback B S hS sq₀ hs₀
  have ht₀s : IsSeparated B S hS t₀.hom :=
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq₀.flip hfPp).1
  -- `i' : V ⟶ V₀_X`
  let iV : V ⟶ pullback π g := pullback.lift (e ≫ s₀) a (by rw [Category.assoc, hw])
  let i' : V ⟶ pullback s₀ fP := pullback.lift e iV (by simp [iV, fP])
  have hi't : i' ≫ t₀ = e := pullback.lift_fst _ _ _
  have hi's : i' ≫ sX = iV := pullback.lift_snd _ _ _
  have hi'c : IsClosedImmersion B S hS i'.hom :=
    isClosedImmersion_of_comp_of_isSeparated B S hS i'.hom t₀.hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, hi't]; exact he) ht₀s
  -- smoothness and perfectness
  have hs₀ét : IsEtale B S hS s₀.hom := isEtale_of_isOpenImmersion B S hS hs₀
  have hsXét : IsEtale B S hS sX.hom := isEtale_of_isOpenImmersion B S hS hsX
  have hπXs : IsSmooth B S hS πX.hom := isSmooth_of_isPullback' sqP.flip hπs
  have hπXperf : Space.IsPerfect B S hS πX.hom :=
    isPerfect_of_isFlat_of_isLocallyOfFinitePresentation πX (isFlat_of_isSmooth B S hS _ hπXs)
      (isLocallyOfFinitePresentation_of_isSmooth B S hS hπXs)
  have hπperf : Space.IsPerfect B S hS π.hom :=
    isPerfect_of_isFlat_of_isLocallyOfFinitePresentation π (isFlat_of_isSmooth B S hS _ hπs)
      (isLocallyOfFinitePresentation_of_isSmooth B S hS hπs)
  have haperf : Space.IsPerfect B S hS a.hom :=
    isPerfect_of_isFlat_of_isLocallyOfFinitePresentation a (isFlat_of_isEtale B S hS hét)
      (isLocallyOfFinitePresentation_of_isEtale B S hS hét)
  have hi'perf : Space.IsPerfect B S hS i'.hom := by
    refine isPerfect_of_comp_of_isSmooth V.2 (pullback s₀ fP).2 X.2 i'.hom (sX.hom ≫ πX.hom)
      (isSmooth_comp B S hS (pullback s₀ fP).2 (pullback π g).2 X.2 _ _
        (isSmooth_of_isEtale B S hS (pullback π g).2 hsXét) hπXs) ?_
    have : i'.hom ≫ sX.hom ≫ πX.hom = a.hom := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom,
        reassoc_of% hi's, pullback.lift_snd]
    rw [this]
    exact haperf
  have heperf : Space.IsPerfect B S hS e.hom := by
    refine isPerfect_of_comp_of_isSmooth V.2 V₀.2 Z.2 e.hom (s₀.hom ≫ π.hom)
      (isSmooth_comp B S hS V₀.2 P.2 Z.2 _ _ (isSmooth_of_isEtale B S hS P.2 hs₀ét) hπs) ?_
    have : e.hom ≫ s₀.hom ≫ π.hom = (a ≫ g).hom := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom, hw]
    rw [this]
    exact hperf
  -- Noetherian spaces
  have ht₀p : IsProper B S hS t₀.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq₀.flip hfPp
  have hV₀XN := isNoetherian_of_isProper' hZ t₀ hV₀N ht₀p
  -- the closure `X''` of `V` in `P_X`
  have hqc : IsQuasiCompact B S hS (i'.hom ≫ sX.hom) :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ (pullback π g).2 hPXN.2.1 hVN.1 _
  obtain ⟨Zb, hZb, k, ι, hk, hι, hpb⟩ :=
    exists_isPullback_closure V.2 (pullback s₀ fP).2 (pullback π g).2 hi'c hsX hqc
  let X'' : AlgebraicSpaces B S hS := ⟨Zb, hZb⟩
  let kk : V ⟶ X'' := ObjectProperty.homMk k
  let ιι : X'' ⟶ pullback π g := ObjectProperty.homMk ι
  have sqc : IsPullback kk i' ιι sX := IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) hpb
  have hιp : IsProper B S hS ιι.hom :=
    isProper_of_isClosedImmersion B S hS hZb (pullback π g).2 _ hι
  have hkι : kk ≫ ιι = i' ≫ sX := sqc.w
  have hfac : kk ≫ ιι ≫ πX = a := by
    rw [reassoc_of% hkι, reassoc_of% hi's, pullback.lift_snd]
  let c : Compactification a :=
    { space := X''
      j := kk
      p := ιι ≫ πX
      isOpenImmersion_j := hk
      isProper_p := isProper_comp' B S hS _ _ (pullback π g).2 X.2 hιp hπXp
      fac := hfac }
  have hX''N := isNoetherian_of_isProper' hZ c.p hXN c.isProper_p
  have hιq : IsQcqsHom hZ ιι := isQcqsHom_of_qcqs hZ _ hX''N.1 hX''N.2.1 hPXN.2.1
  have hπXq : IsQcqsHom hZ πX := isQcqsHom_of_qcqs hZ _ hPXN.1 hPXN.2.1 hXN.2.1
  have hπq : IsQcqsHom hZ π := isQcqsHom_of_qcqs hZ _ hPN.1 hPN.2.1 hZN.2.1
  have hιfq : IsQcqsHom hZ (ιι ≫ fP) := isQcqsHom_of_qcqs hZ _ hX''N.1 hX''N.2.1 hPN.2.1
  have hpg : IsQcqsHom hZ (c.p ≫ g) := isQcqsHom_of_qcqs hZ _ hX''N.1 hX''N.2.1 hZN.2.1
  have hιfπ : IsQcqsHom hZ ((ιι ≫ fP) ≫ π) := isQcqsHom_of_qcqs hZ _ hX''N.1 hX''N.2.1 hZN.2.1
  -- `Li^*q'^×` respects coproducts ([Nee23, Lemma 6.5 (ii)])
  have hc_cop : ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (upperShriek c hXN.1 hXN.2.1) := fun J =>
    preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect sqc πX hιq hπXq
      (pQcqs hZ c hXN.1 hXN.2.1) hιp hπXp hX''N hPXN hV₀XN hXN
      (isFlat_of_isEtale B S hS hsXét) hπXperf hi'perf J
  -- `Li^*(g ∘ q')^×` respects coproducts ([Nee23, Lemma 6.5 (ii)])
  have sqe : IsPullback kk e (ιι ≫ fP) s₀ := by
    have := sqc.paste_vert sq₀.flip
    rwa [hi't] at this
  have hcg_cop : ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (upperTimes (c.p ≫ g) hpg ⋙ pullQc c.j) := by
    intro J
    have h := preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect sqe π hιfq hπq hιfπ
      (isProper_comp' B S hS _ _ (pullback π g).2 P.2 hιp hfPp) hπp hX''N hPN hV₀N hZN
      (isFlat_of_isEtale B S hS hs₀ét) hπperf heperf J
    have heq : c.p ≫ g = (ιι ≫ fP) ≫ π := by
      change (ιι ≫ πX) ≫ g = (ιι ≫ fP) ≫ π
      rw [Category.assoc, Category.assoc, sqP.w]
    exact preservesColimitsOfShape_of_natIso
      (Functor.isoWhiskerRight (upperTimesCongr heq hpg hιfπ).symm _)
  exact preservesCoproducts_upperTimes_comp_pullQc_of_compactification c hg hXN hVN hét hpg
    hc_cop hcg_cop J

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isSmooth_of_isPullback'
open RelativeFM.SpacesVerified.Duality in
#print axioms preservesCoproducts_upperTimes_comp_pullQc_of_locallyClosedEmbedding
