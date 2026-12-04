/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.ShriekFiniteTorDimension
import StacksFrontier.AlgebraicGeometry.Spaces.FlatComposition
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartComposition

/-!
# Neeman's Theorem 6.10 for Noetherian algebraic spaces

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), **Theorem 6.10**: in a cartesian square of Noetherian algebraic spaces

`W --u--> X`, `W --f--> Y`, `X --g--> Z`, `Y --v--> Z`

with `g` proper and `v` flat, let `W₀ ⊆ W` be an open subspace on which `f` is perfect.  For every
`ρ : V ⟶ W` factoring through `W₀`,
* (coproduct clause) `Lρ^*Lu^*g^× : D_qc(Z) ⥤ D_qc(V)` respects coproducts
  (`preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isPerfect`), and
* (base change clause) `Lρ^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is invertible for
  every `E ∈ D_qc(Z)` (`isIso_pullQc_map_upperTimesBaseChange_app_of_isPerfect`).

## Main results

* `preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isPerfect`: [Nee23, Theorem 6.10],
  coproduct clause (Noetherian spaces, `v` flat and locally of finite presentation).
* `isIso_pullQc_map_upperTimesBaseChange_app_of_isPerfect`: [Nee23, Theorem 6.10], base change
  clause (Noetherian spaces, `v` flat and locally of finite presentation).

## Differences from [Nee23]

* `v` is assumed flat **and locally of finite presentation**, as every morphism of GL26's
  `(Sp/S)_{Noeth,sep,fp}` is: then `g` is perfect on an open subspace of `X` through which
  `u ∘ ι` factors (`exists_isOpenImmersion_isPerfect_of_isFlat`, Stacks 042S and 069D), which
  reduces the coproduct clause for `Lρ^*Lu^*g^×` to the case `v = id`
  (`preservesCoproducts_upperTimes_comp_pullQc`).  [Nee23] needs only `v` flat.
* `ρ` need not be flat: `Lρ^*` respects coproducts for any `ρ` of Noetherian spaces.
* The route differs from [Nee23]'s: no relative dualizing complex, no support theory; Lemma 6.9
  only over an affine base with free modules (`AffineEmbedding.lean`); the passage from an affine
  étale cover of `Z` to `Z` is Stacks 08GP (`CoproductInduction.lean`) instead of Proposition 6.8.

Nothing is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable {W X Y Z W₀ V : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z}
  {v : Y ⟶ Z} (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom)
  (hXN : IsNoetherian B S hS hZ X.1) (hZN : IsNoetherian B S hS hZ Z.1)
  (hYN : IsNoetherian B S hS hZ Y.1) (hvf : IsFlat B S hS v.hom)
  (hvlfp : IsLocallyOfFinitePresentation B S hS v.hom) (ι : W₀ ⟶ W)
  (hι : IsOpenImmersion B S hS ι.hom) (hW₀N : IsNoetherian B S hS hZ W₀.1)
  (hιf : Space.IsPerfect B S hS (ι ≫ f).hom) (ρ₀ : V ⟶ W₀) (hVN : IsNoetherian B S hS hZ V.1)

include sq hgp hXN hZN hvf hvlfp hι hW₀N hιf hVN in
/-- **[Nee23, Theorem 6.10], coproduct clause** (Noetherian spaces, `v` flat and locally of
finite presentation): for `ρ = ι ∘ ρ₀ : V ⟶ W` through an open subspace `ι : W₀ ⟶ W` on which `f`
is perfect, `Lρ^*Lu^*g^×` respects coproducts. -/
@[paper Nee23 "6.10" "coproduct clause, Noetherian spaces, v flat of finite presentation"]
theorem preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isPerfect (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((upperTimes g hg ⋙ pullQc u) ⋙ pullQc (ρ₀ ≫ ι)) := by
  have huf : IsFlat B S hS u.hom :=
    isFlat_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS sq)
      Y.2 Z.2 hvf
  have hulfp : IsLocallyOfFinitePresentation B S hS u.hom :=
    (isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq.flip hvlfp
  have hιét : IsEtale B S hS ι.hom := isEtale_of_isOpenImmersion B S hS hι
  let w := ι ≫ u
  have hwf : IsFlat B S hS w.hom :=
    isFlat_comp B S hS W₀.2 W.2 X.2 ι.hom u.hom (isFlat_of_isEtale B S hS hιét) huf
  have hwlfp : IsLocallyOfFinitePresentation B S hS w.hom :=
    isLocallyOfFinitePresentation_comp B S hS W₀.2 W.2 X.2 ι.hom u.hom
      (isLocallyOfFinitePresentation_of_isOpenImmersion B S hS hι) hulfp
  have hperf : Space.IsPerfect B S hS (w.hom ≫ g.hom) := by
    have h : (w ≫ g).hom = ((ι ≫ f) ≫ v).hom := by
      simp only [w, Category.assoc, sq.w]
    change Space.IsPerfect B S hS (w ≫ g).hom
    rw [h]
    exact isPerfect_comp B S hS (perfect_isEtaleLocalOnSourceAndTarget inferInstance) W₀.2 Y.2
      Z.2 _ _ hιf (isPerfect_of_isFlat_of_isLocallyOfFinitePresentation v hvf hvlfp)
  obtain ⟨X₀, κ, w₀, hκ, hw₀, hX₀N, hκg⟩ :=
    exists_isOpenImmersion_isPerfect_of_isFlat w g hXN hW₀N hwf hwlfp hperf
  have h₁ := preservesCoproducts_upperTimes_comp_pullQc hZN g κ hg hgp hXN hX₀N
    (isEtale_of_isOpenImmersion B S hS hκ) hκg J
  have hρ := isQcqsHom_of_qcqs hZ (ρ₀ ≫ w₀) hVN.1 hVN.2.1 hX₀N.2.1
  have h₂ : PreservesColimitsOfShape (Discrete J) (pullQc (ρ₀ ≫ w₀)) :=
    preservesCoproducts_pullQc (ρ₀ ≫ w₀) hρ.qc hρ.qs J
  have e : (upperTimes g hg ⋙ pullQc κ) ⋙ pullQc (ρ₀ ≫ w₀) ≅
      (upperTimes g hg ⋙ pullQc u) ⋙ pullQc (ρ₀ ≫ ι) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (quasicoherentDerivedModulePullbackCompIso (ρ₀ ≫ w₀) κ ≪≫
        eqToIso (by simp only [Category.assoc, hw₀, w]; rfl) ≪≫
        (quasicoherentDerivedModulePullbackCompIso (ρ₀ ≫ ι) u).symm) ≪≫
      (Functor.associator _ _ _).symm
  exact @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _ e inferInstance

include sq hgp hXN hZN hvf hvlfp hι hW₀N hιf hVN in
/-- **[Nee23, Theorem 6.10], base change clause** (Noetherian spaces, `v` flat and locally of
finite presentation): for `ρ = ι ∘ ρ₀ : V ⟶ W` through an open subspace `ι : W₀ ⟶ W` on which `f`
is perfect, `Lρ^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is invertible for every
`E ∈ D_qc(Z)`: both `Lρ^*Lu^*g^×` (the coproduct clause) and `Lρ^*f^×Lv^*` (Theorem 6.10 for
`v = id`, `preservesCoproducts_upperTimes_comp_pullQc`) respect coproducts, and the localizing
argument applies (`isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts`). -/
@[paper Nee23 "6.10" "base change clause, Noetherian spaces, v flat of finite presentation"]
theorem isIso_pullQc_map_upperTimesBaseChange_app_of_isPerfect
    (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((pullQc (ρ₀ ≫ ι)).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E)) := by
  have hf := isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1
  have hfp : IsProper B S hS f.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := isNoetherian_of_isProper' hZ f hYN hfp
  have hρ := isQcqsHom_of_qcqs hZ (ρ₀ ≫ ι) hVN.1 hVN.2.1 hWN.2.1
  have hvqc : IsQuasiCompact B S hS v.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Z.2 hZN.2.1 hYN.1 v.hom
  have hvqs : IsQuasiSeparated B S hS v.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYN.2.1 v.hom
  have hl := preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isPerfect sq hg hgp hXN
    hZN hvf hvlfp ι hι hW₀N hιf ρ₀ hVN
  have hr : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((pullQc v ⋙ upperTimes f hf) ⋙ pullQc (ρ₀ ≫ ι)) := fun J => by
    have h₁ := preservesCoproducts_pullQc v hvqc hvqs J
    have h₂ := preservesCoproducts_upperTimes_comp_pullQc hYN f ι hf hfp hWN hW₀N
      (isEtale_of_isOpenImmersion B S hS hι) hιf J
    have hρ₀ := isQcqsHom_of_qcqs hZ ρ₀ hVN.1 hVN.2.1 hW₀N.2.1
    have h₃ : PreservesColimitsOfShape (Discrete J) (pullQc ρ₀) :=
      preservesCoproducts_pullQc ρ₀ hρ₀.qc hρ₀.qs J
    have e : pullQc v ⋙ ((upperTimes f hf ⋙ pullQc ι) ⋙ pullQc ρ₀) ≅
        (pullQc v ⋙ upperTimes f hf) ⋙ pullQc (ρ₀ ≫ ι) :=
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (quasicoherentDerivedModulePullbackCompIso ρ₀ ι)) ≪≫
        (Functor.associator _ _ _).symm
    exact @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _ e inferInstance
  exact isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts sq hg hgp hXN hZN hYN
    hvf (ρ₀ ≫ ι) hVN.1 hVN.2.1 hl hr E

end RelativeFM.SpacesVerified.Duality

open RelativeFM.SpacesVerified.Duality in
#print axioms preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isPerfect
#print axioms
  RelativeFM.SpacesVerified.Duality.isIso_pullQc_map_upperTimesBaseChange_app_of_isPerfect
