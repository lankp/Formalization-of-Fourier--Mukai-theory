/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Domination
import SpacesVerified.Duality.ProperRestriction
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBoundedBelow

/-!
# GL26 Lemma 2.21 (`lem:neeman186`), the map `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!`, over spaces

Guisado Villalgordo–Lank (GL26), **Lemma 2.21** (`lem:neeman186`; Neeman 2023, Theorem 1.8 (iii)):
for composable `f : Z ⟶ Y`, `g : Y ⟶ X` there is a natural `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!`,
an isomorphism (1) if `f` has finite tor-dimension, (2) if `g` is proper, (3) if `g ∘ f` is
proper, (4) on `D^+_qc(X)`.

## The construction (as in Neeman 2023, Theorem 1.8 (iii), and Lipman's Notes, §4.8)

For compactifications `f = p₁ ∘ j₁` (`j₁ : Z ⟶ Z̄`), `g = p₂ ∘ j₂` (`j₂ : Y ⟶ Ȳ`) and a
compactification `p₁ ≫ j₂ = p₃ ∘ j₃` (`j₃ : Z̄ ⟶ W`, `p₃ : W ⟶ Ȳ`) of the intermediate morphism
(`RhoData`), `g ∘ f = (p₂ ∘ p₃) ∘ (j₃ ∘ j₁)` is a compactification (`RhoData.comp`), and
`ρ` (`rho`) is the composite

`(j₃j₁)^*(p₂p₃)^× ≅ j₁^*j₃^*p₃^×p₂^× ≅ j₁^*i^*u'^*p₃^×p₂^× ⟶ j₁^*i^*p'^×j₂^*p₂^×`
`  ≅ j₁^*i^×p'^×j₂^*p₂^× ≅ j₁^*p₁^×j₂^*p₂^×`

where `U' = W ×_Ȳ Y` with projections `u' : U' ⟶ W`, `p' : U' ⟶ Y`, and `i : Z̄ ⟶ U'` the open
and closed immersion induced by `j₃` and `p₁`: `δ` (`upperTimesCompIso`), Stacks 0D6D, the base
change map of the cartesian square `(u', p', p₃, j₂)` (Stacks 0E5D), `i^× ≅ Li^*`
(`upperTimesIsoPullQc`, GL26 Lemma 2.22's step) and `δ(i, p')` with `i ≫ p' = p₁`.  By the
independence of the compactification (`Domination.lean`), `f^!`, `g^!`, `(g ∘ f)^!` may be
computed with these compactifications.

## Main results

* `rho`, `rho_app`: the map, for every such datum;
* `isIso_rho_app_of_dplusQc`: **case (4)**: `ρ` is invertible on `D^+_qc(X)` (`p₂^×` preserves
  `D^+_qc`,
  Stacks 0E56, and the base change map is invertible on `D^+_qc` for the open immersion `j₂`,
  `isIso_upperTimesBaseChange_app_of_isOpenImmersion`).

Case (2) (`g` proper) is `isIso_rho_app_of_isProper` (`RhoProper.lean`), case (3) (`g ∘ f` proper)
`isIso_rho_app_of_isProper_comp` (`RhoComposite.lean`).  The datum exists for composable separated
morphisms of finite type (`nonempty_rhoData`, `Nagata.lean`, Stacks 0F4D).  Case (1) (`f` of
finite tor-dimension) is `exists_rhoData_isIso_rho_of_hasFiniteTorDimension`
(`SpacesVerified/Duality/TorLocus/RhoFiniteTorDimension.lean`).

Nothing is assumed: every input is an AxiomMath theorem.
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

/-- **The data defining `ρ(f,g)`**: compactifications `c₁` of `f` and `c₂` of `g`, and a
compactification `c₃` of the intermediate morphism `p₁ ≫ j₂ : Z̄ ⟶ Ȳ`. -/
structure RhoData {Z Y X : AlgebraicSpaces B S hS} (f : Z ⟶ Y) (g : Y ⟶ X) where
  /-- A compactification of `f`. -/
  c₁ : Compactification f
  /-- A compactification of `g`. -/
  c₂ : Compactification g
  /-- A compactification of `p₁ ≫ j₂`. -/
  c₃ : Compactification (c₁.p ≫ c₂.j)

/-- The trivial compactification `f = f ∘ 𝟙` of a proper morphism. -/
def Compactification.ofProper {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProper B S hS f.hom) : Compactification f where
  space := Y
  j := 𝟙 Y
  p := f
  isOpenImmersion_j := LP26.isOpenImmersion_id Y
  isProper_p := hf
  fac := Category.id_comp f

namespace RhoData

variable {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X} (D : RhoData f g)

/-- The composite compactification `g ∘ f = (p₂ ∘ p₃) ∘ (j₃ ∘ j₁)`. -/
def comp : Compactification (f ≫ g) where
  space := D.c₃.space
  j := D.c₁.j ≫ D.c₃.j
  p := D.c₃.p ≫ D.c₂.p
  isOpenImmersion_j :=
    isOpenImmersion_comp B S hS _ _ D.c₁.isOpenImmersion_j D.c₃.isOpenImmersion_j
  isProper_p := isProper_comp' B S hS _ _ D.c₂.space.2 X.2 D.c₃.isProper_p D.c₂.isProper_p
  fac := by
    rw [Category.assoc, ← Category.assoc D.c₃.j, D.c₃.fac, Category.assoc, D.c₂.fac,
      ← Category.assoc, D.c₁.fac]

/-- `U' = W ×_Ȳ Y`. -/
abbrev U' : AlgebraicSpaces B S hS := pullback D.c₃.p D.c₂.j

/-- The open and closed immersion `i : Z̄ ⟶ W ×_Ȳ Y` induced by `j₃` and `p₁`. -/
abbrev i : D.c₁.space ⟶ D.U' := pullback.lift D.c₃.j D.c₁.p D.c₃.fac

end RhoData

section Rho

variable {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X} (D : RhoData f g)
  (hXN : IsNoetherian B S hS hZ X.1) (hYN : IsNoetherian B S hS hZ Y.1)

include hXN hYN in
/-- The finiteness facts used to define `ρ`: the spaces of the datum are Noetherian, so every
morphism in it satisfies the hypotheses of Stacks 0E55; `i` is an open immersion with closed
image; `u' : U' ⟶ W` is an open immersion and `p' : U' ⟶ Y` is proper. -/
theorem RhoData.facts :
    IsNoetherian B S hS hZ D.c₁.space.1 ∧ IsNoetherian B S hS hZ D.c₂.space.1 ∧
      IsNoetherian B S hS hZ D.c₃.space.1 ∧ IsNoetherian B S hS hZ D.U'.1 ∧
      IsOpenImmersion B S hS (pullback.fst D.c₃.p D.c₂.j).hom ∧
      IsProper B S hS (pullback.snd D.c₃.p D.c₂.j).hom ∧
      IsOpenImmersion B S hS D.i.hom ∧
      IsClosed (Set.range (pointsMap B S hS D.c₁.space.1 D.i.hom)) := by
  have hN₁ := isNoetherian_of_isProper' hZ D.c₁.p hYN D.c₁.isProper_p
  have hN₂ := isNoetherian_of_isProper' hZ D.c₂.p hXN D.c₂.isProper_p
  have hN₃ := isNoetherian_of_isProper' hZ D.c₃.p hN₂ D.c₃.isProper_p
  have hsq := IsPullback.of_hasPullback D.c₃.p D.c₂.j
  have hp' : IsProper B S hS (pullback.snd D.c₃.p D.c₂.j).hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback hsq D.c₃.isProper_p
  have hNU := isNoetherian_of_isProper' hZ (pullback.snd D.c₃.p D.c₂.j) hYN hp'
  have hu' : IsOpenImmersion B S hS (pullback.fst D.c₃.p D.c₂.j).hom :=
    isOpenImmersion_of_isPullback _ _ _ hsq.flip D.c₂.isOpenImmersion_j
  have : Mono (pullback.fst D.c₃.p D.c₂.j).hom := mono_of_isOpenImmersion B S hS _ hu'
  have hi : IsOpenImmersion B S hS D.i.hom :=
    isOpenImmersion_of_comp_mono B S hS D.i.hom (pullback.fst D.c₃.p D.c₂.j).hom (by
      rw [← ObjectProperty.FullSubcategory.comp_hom, pullback.lift_fst]
      exact D.c₃.isOpenImmersion_j)
  have hip : IsProper B S hS D.i.hom :=
    tag04NX B S hS D.c₁.space.2 D.U'.2 Y.2 D.i.hom (pullback.snd D.c₃.p D.c₂.j).hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, pullback.lift_snd]; exact D.c₁.isProper_p)
      hp'.1
  exact ⟨hN₁, hN₂, hN₃, hNU, hu', hp', hi,
    (isClosedMap_pointsMap_of_pullback_fst_id B S hS D.i.hom
      (hip.2.2 _ D.U'.2 (𝟙 _))).isClosed_range⟩

/-- **The map `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!`** (GL26 `lem:neeman186`; Neeman 2023,
Theorem 1.8 (iii)) for the datum `D`, `X` and `Y` Noetherian: the composite of the module
docstring. -/
def rho : upperShriek D.comp hXN.1 hXN.2.1 ⟶
    upperShriek D.c₂ hXN.1 hXN.2.1 ⋙ upperShriek D.c₁ hYN.1 hYN.2.1 :=
  have hF := D.facts hXN hYN
  have hp₂ := pQcqs hZ D.c₂ hXN.1 hXN.2.1
  have hp₁ := pQcqs hZ D.c₁ hYN.1 hYN.2.1
  have hp₃ : IsQcqsHom hZ D.c₃.p := isQcqsHom_of_qcqs hZ _ hF.2.2.1.1 hF.2.2.1.2.1 hF.2.1.2.1
  have hp₃₂ : IsQcqsHom hZ (D.c₃.p ≫ D.c₂.p) :=
    isQcqsHom_of_qcqs hZ _ hF.2.2.1.1 hF.2.2.1.2.1 hXN.2.1
  have hp' : IsQcqsHom hZ (pullback.snd D.c₃.p D.c₂.j) :=
    isQcqsHom_of_qcqs hZ _ hF.2.2.2.1.1 hF.2.2.2.1.2.1 hYN.2.1
  have hi : IsQcqsHom hZ D.i := isQcqsHom_of_qcqs hZ _ hF.1.1 hF.1.2.1 hF.2.2.2.1.2.1
  have hip : IsQcqsHom hZ (D.i ≫ pullback.snd D.c₃.p D.c₂.j) :=
    isQcqsHom_of_qcqs hZ _ hF.1.1 hF.1.2.1 hYN.2.1
  have hj₂f : IsFlat B S hS D.c₂.j.hom :=
    isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS D.c₂.isOpenImmersion_j)
  let γ := upperTimesBaseChange (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃ hYN.1 hYN.2.1 hj₂f
  let eI : upperTimes D.i hi ≅ pullQc D.i :=
    Spaces.Duality.upperTimesIsoPullQc D.i (openImmersionCounit B S hS)
      (etaleRestrictionSupport B S hS) (supportTriangulated B S hS) (edsOfComplSubset B S hS)
      (tag08GGUnit B S hS) (pullbackDisjoint B S hS) (tag0AFJ B S hS) (tag08FA B S hS)
      (tag08F4 B S hS) (tag0E55 B S hS) hi hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2
  let e₃ : pullQc D.c₃.j ≅ pullQc (pullback.fst D.c₃.p D.c₂.j) ⋙ pullQc D.i :=
    eqToIso (by rw [pullback.lift_fst]; rfl) ≪≫
      (quasicoherentDerivedModulePullbackCompIso D.i (pullback.fst D.c₃.p D.c₂.j)).symm
  let eJ : pullQc (D.c₁.j ≫ D.c₃.j) ≅
      pullQc (pullback.fst D.c₃.p D.c₂.j) ⋙ pullQc D.i ⋙ pullQc D.c₁.j :=
    (quasicoherentDerivedModulePullbackCompIso D.c₁.j D.c₃.j).symm ≪≫
      Functor.isoWhiskerRight e₃ (pullQc D.c₁.j)
  let eP : upperTimes (pullback.snd D.c₃.p D.c₂.j) hp' ⋙ pullQc D.i ≅ upperTimes D.c₁.p hp₁ :=
    Functor.isoWhiskerLeft _ eI.symm ≪≫
      (Spaces.Duality.upperTimesCompIso (tag08FA B S hS) (tag0E55 B S hS) D.i
        (pullback.snd D.c₃.p D.c₂.j) hi hp' hip).symm ≪≫
      upperTimesCongr (pullback.lift_snd _ _ _) hip hp₁
  (Functor.isoWhiskerRight (Spaces.Duality.upperTimesCompIso (tag08FA B S hS) (tag0E55 B S hS)
      D.c₃.p D.c₂.p hp₃ hp₂ hp₃₂) (pullQc (D.c₁.j ≫ D.c₃.j))).hom ≫
    (Functor.isoWhiskerLeft (upperTimes D.c₂.p hp₂ ⋙ upperTimes D.c₃.p hp₃) eJ).hom ≫
    Functor.whiskerLeft (upperTimes D.c₂.p hp₂)
      (Functor.whiskerRight γ (pullQc D.i ⋙ pullQc D.c₁.j)) ≫
    (Functor.isoWhiskerLeft (upperTimes D.c₂.p hp₂ ⋙ pullQc D.c₂.j)
      (Functor.isoWhiskerRight eP (pullQc D.c₁.j))).hom

include hXN hYN in
/-- **Lemma 2.21, case (4)** (`lem:neeman186`; Neeman 2023, Theorem 1.8 (iii)): `ρ(f,g)` is an
isomorphism on `D^+_qc(X)`.  The only non-invertible constituent of `ρ` is `Lj₁^*Li^*` of the base
change map of `(u', p', p₃, j₂)` at `p₂^×E`; `p₂^×E ∈ D^+_qc(Ȳ)` (Stacks 0E56), and that base
change map is invertible on `D^+_qc` (`isIso_upperTimesBaseChange_app_of_isOpenImmersion`). -/
@[paper GL26 "lem:neeman186" "(4)"]
theorem isIso_rho_app_of_dplusQc (E : (Spaces.Dqc X).FullSubcategory) (hE : DplusQc X E.obj) :
    IsIso ((rho D hXN hYN).app E) := by
  have hF := D.facts hXN hYN
  have hp₂ := pQcqs hZ D.c₂ hXN.1 hXN.2.1
  have hp₃ : IsQcqsHom hZ D.c₃.p := isQcqsHom_of_qcqs hZ _ hF.2.2.1.1 hF.2.2.1.2.1 hF.2.1.2.1
  have hj₂f : IsFlat B S hS D.c₂.j.hom :=
    isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS D.c₂.isOpenImmersion_j)
  have hj₂qc : IsQuasiCompact B S hS D.c₂.j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ D.c₂.space.2 hF.2.1.2.1 hYN.1 D.c₂.j.hom
  have hE' : DplusQc D.c₂.space ((upperTimes D.c₂.p hp₂).obj E).obj :=
    ⟨(quasicoherentDerivedRightAdjoint_boundedBelow hZ D.c₂.p hF.2.1.1 hF.2.1.2.1 hXN.2.1
      hXN.1).1 E hE.1, ((upperTimes D.c₂.p hp₂).obj E).property⟩
  have hγ : IsIso ((upperTimesBaseChange (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃ hYN.1
      hYN.2.1 hj₂f).app ((upperTimes D.c₂.p hp₂).obj E)) :=
    isIso_upperTimesBaseChange_app_of_isOpenImmersion hZ (IsPullback.of_hasPullback _ _) hp₃
      D.c₃.isProper_p hF.2.2.1 hF.2.1 D.c₂.isOpenImmersion_j hj₂qc hYN.1 hYN.2.1 hj₂f _ hE'
  simp only [rho]
  refine IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' ?_ (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)))
  exact @Functor.map_isIso _ _ _ _ _ _ (pullQc D.i ⋙ pullQc D.c₁.j) _ hγ

end Rho

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.rho
#print axioms RelativeFM.SpacesVerified.Duality.isIso_rho_app_of_dplusQc
