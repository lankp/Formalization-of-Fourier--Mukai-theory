/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Nagata
import SpacesVerified.Duality.TorLocus.Localizing
import SpacesVerified.Duality.TorLocus.CoproductInduction
import SpacesVerified.Duality.FiniteTorDimension

/-!
# GL26 Lemma 2.21, case (1): `ρ(f,g)` for `f` of finite tor-dimension

Guisado Villalgordo–Lank (GL26), **Lemma 2.21** (`lem:neeman186`), case (1): for composable
1-morphisms `f : Z ⟶ Y`, `g : Y ⟶ X` of `(Sp/S)_{Noeth,sep,fp}` with `f` of finite
tor-dimension, `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` is an isomorphism on all of `D_qc(X)`.  Neeman,
*An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599 ([Nee23]),
Proposition 9.12 (i).

The statement as printed, with `f` of finite tor-dimension, is
`exists_rhoData_isIso_rho_of_hasFiniteTorDimension`; it reduces to the form with `f` perfect by
Stacks 068B / 069C (`isPerfect_of_hasFiniteTorDimension`).

## Main results

* `isIso_rho_app_of_isPerfect`: `ρ(f,g)` is invertible for `f` perfect (GL26 Lemma 2.21, case (1),
  `lem:neeman186`; [Nee23], Proposition 9.12 …
* `exists_rhoData_isIso_rho_of_isPerfect`: GL26 Lemma 2.21, case (1), for `f` perfect
  (`lem:neeman186`; [Nee23], Proposition 9.12 (i)).
* `exists_rhoData_isIso_rho_of_hasFiniteTorDimension`: GL26 Lemma 2.21, case (1) (`lem:neeman186`;
  [Nee23], Proposition 9.12 (i)).

## Proof ([Nee23], Proposition 9.12 (i), through Theorem 6.10)

The only non-invertible constituent of `ρ` (`rho`, `SpacesVerified/Duality/Rho.lean`) is
`Lj₁^*Li^*` of the base change map `γ : Lu'^*p₃^× ⟶ p'^×Lj₂^*` of the cartesian square
`(u', p', p₃, j₂)`, `U' = W ×_Ȳ Y`.  With `w = i ∘ j₁ : Z ⟶ U'` (an open immersion),
`Lw^*γ` is invertible on all of `D_qc(Ȳ)` by the localizing argument
(`isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts`), once both
`Lw^*Lu'^*p₃^×` and `Lw^*p'^×Lj₂^*` respect coproducts.  Both do by [Nee23, Theorem 6.10],
coproduct clause (`preservesCoproducts_upperTimes_comp_pullQc`): `u' ∘ w` and `w` are étale with
`p₃ ∘ u' ∘ w = j₂ ∘ f` and `p' ∘ w = f` perfect.  Nothing is assumed.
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

variable {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X}

/-- **`ρ(f,g)` is invertible for `f` perfect** (GL26 Lemma 2.21, case (1), `lem:neeman186`;
[Nee23], Proposition 9.12 (i)): for a datum `D` defining `ρ(f,g)`, `X`, `Y`, `Z` Noetherian and
`f` perfect, `ρ(f,g) : (g ∘ f)^!E ⟶ f^!g^!E` is an isomorphism for every `E ∈ D_qc(X)`. -/
@[paper Nee23 "9.12" "(i), Noetherian algebraic spaces, f perfect"]
theorem isIso_rho_app_of_isPerfect (D : RhoData f g) (hXN : IsNoetherian B S hS hZ X.1)
    (hYN : IsNoetherian B S hS hZ Y.1) (hZN : IsNoetherian B S hS hZ Z.1)
    (hperf : Space.IsPerfect B S hS f.hom) (E : (Spaces.Dqc X).FullSubcategory) :
    IsIso ((rho D hXN hYN).app E) := by
  have hF := D.facts hXN hYN
  have hp₂ := pQcqs hZ D.c₂ hXN.1 hXN.2.1
  have hp₃ : IsQcqsHom hZ D.c₃.p := isQcqsHom_of_qcqs hZ _ hF.2.2.1.1 hF.2.2.1.2.1 hF.2.1.2.1
  have hp' : IsQcqsHom hZ (pullback.snd D.c₃.p D.c₂.j) :=
    isQcqsHom_of_qcqs hZ _ hF.2.2.2.1.1 hF.2.2.2.1.2.1 hYN.2.1
  have hj₂ét : IsEtale B S hS D.c₂.j.hom := isEtale_of_isOpenImmersion B S hS D.c₂.isOpenImmersion_j
  have hj₂f : IsFlat B S hS D.c₂.j.hom := isFlat_of_isEtale B S hS hj₂ét
  have hj₂qc : IsQuasiCompact B S hS D.c₂.j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ D.c₂.space.2 hF.2.1.2.1 hYN.1 D.c₂.j.hom
  have hj₂qs : IsQuasiSeparated B S hS D.c₂.j.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYN.2.1 D.c₂.j.hom
  -- `w = i ∘ j₁ : Z ⟶ U'`
  let u' := pullback.fst D.c₃.p D.c₂.j
  let p' := pullback.snd D.c₃.p D.c₂.j
  let w := D.c₁.j ≫ D.i
  have hw : IsOpenImmersion B S hS w.hom :=
    isOpenImmersion_comp B S hS _ _ D.c₁.isOpenImmersion_j hF.2.2.2.2.2.2.1
  have hwét : IsEtale B S hS w.hom := isEtale_of_isOpenImmersion B S hS hw
  have hu'ét : IsEtale B S hS u'.hom := isEtale_of_isOpenImmersion B S hS hF.2.2.2.2.1
  have hwp : w ≫ p' = f := by
    simp only [w, p', Category.assoc, pullback.lift_snd, D.c₁.fac]
  have hj₂perf : Space.IsPerfect B S hS D.c₂.j.hom :=
    isPerfect_of_isFlat_of_isLocallyOfFinitePresentation D.c₂.j hj₂f
      (isLocallyOfFinitePresentation_of_isEtale B S hS hj₂ét)
  have hfj₂ : Space.IsPerfect B S hS ((w ≫ u') ≫ D.c₃.p).hom := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hwp]
    exact isPerfect_comp B S hS (perfect_isEtaleLocalOnSourceAndTarget inferInstance) Z.2 Y.2
      D.c₂.space.2 _ _ hperf hj₂perf
  -- the two coproduct clauses
  have hl : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((upperTimes D.c₃.p hp₃ ⋙ pullQc u') ⋙ pullQc w) := fun J => by
    have h := preservesCoproducts_upperTimes_comp_pullQc hF.2.1 D.c₃.p (w ≫ u') hp₃
      D.c₃.isProper_p hF.2.2.1 hZN (isEtale_comp B S hS hwét hu'ét) hfj₂ J
    exact @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (quasicoherentDerivedModulePullbackCompIso w u')).symm h
  have hr : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((pullQc D.c₂.j ⋙ upperTimes p'
        (isQcqsHom_of_isPullback (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃ hYN.1 hYN.2.1)) ⋙
        pullQc w) := fun J => by
    have h₁ := preservesCoproducts_pullQc D.c₂.j hj₂qc hj₂qs J
    have h₂ := preservesCoproducts_upperTimes_comp_pullQc hYN p' w
      (isQcqsHom_of_isPullback (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃ hYN.1 hYN.2.1)
      hF.2.2.2.2.2.1 hF.2.2.2.1 hZN hwét (by rw [hwp]; exact hperf) J
    exact preservesColimitsOfShape_of_natIso (Functor.associator _ _ _).symm
  have hγ := isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts
    (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃ D.c₃.isProper_p hF.2.2.1 hF.2.1 hYN hj₂f w
    hZN.1 hZN.2.1 hl hr ((upperTimes D.c₂.p hp₂).obj E)
  have hγ' := (NatIso.isIso_map_iff (quasicoherentDerivedModulePullbackCompIso D.c₁.j D.i)
    _).2 hγ
  simp only [rho]
  refine IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' ?_ (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)))
  exact hγ'

/-- **GL26 Lemma 2.21, case (1), for `f` perfect** (`lem:neeman186`; [Nee23],
Proposition 9.12 (i)): for composable 1-morphisms `f : Z ⟶ Y`, `g : Y ⟶ X` of
`(Sp/S)_{Noeth,sep,fp}` with `f` perfect, compactifications defining
`ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` exist (`nonempty_rhoData`), and `ρ(f,g)` is an isomorphism on
all of `D_qc(X)` (`isIso_rho_app_of_isPerfect`). -/
@[paper GL26 "lem:neeman186" "(1), f perfect"]
theorem exists_rhoData_isIso_rho_of_isPerfect (hf : IsNoethSepFpHom hZ f)
    (hg : IsNoethSepFpHom hZ g) (hperf : Space.IsPerfect B S hS f.hom) :
    ∃ D : RhoData f g, ∀ (E : (Spaces.Dqc X).FullSubcategory),
      IsIso ((rho D hg.noetherian_target hf.noetherian_target).app E) := by
  obtain ⟨D⟩ := nonempty_rhoData_of_isNoethSepFpHom hZ hf hg
  exact ⟨D, fun E => isIso_rho_app_of_isPerfect D _ _ hf.noetherian_source hperf E⟩

/-- **GL26 Lemma 2.21, case (1)** (`lem:neeman186`; [Nee23], Proposition 9.12 (i)): for
composable 1-morphisms `f : Z ⟶ Y`, `g : Y ⟶ X` of `(Sp/S)_{Noeth,sep,fp}` with `f` of finite
tor-dimension, compactifications defining `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` exist, and `ρ(f,g)` is
an isomorphism on all of `D_qc(X)`.  `f` is perfect by Stacks 068B / 069C
(`isPerfect_of_hasFiniteTorDimension`). -/
@[paper GL26 "lem:neeman186" "(1)"]
theorem exists_rhoData_isIso_rho_of_hasFiniteTorDimension (hf : IsNoethSepFpHom hZ f)
    (hg : IsNoethSepFpHom hZ g) (hftd : HasFiniteTorDimension f) :
    ∃ D : RhoData f g, ∀ (E : (Spaces.Dqc X).FullSubcategory),
      IsIso ((rho D hg.noetherian_target hf.noetherian_target).app E) :=
  exists_rhoData_isIso_rho_of_isPerfect hf hg (isPerfect_of_hasFiniteTorDimension hZ f
    hf.noetherian_target (isFiniteType_of_isNoethSepFpHom hf).1 hftd)

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isIso_rho_app_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.exists_rhoData_isIso_rho_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.exists_rhoData_isIso_rho_of_hasFiniteTorDimension
