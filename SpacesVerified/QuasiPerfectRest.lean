/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.BoxGeneration
import SpacesVerified.Coherence
import SpacesVerified.Conservative
import SpacesVerified.Dbcoh
import SpacesVerified.Detecting
import SpacesVerified.Discharge
import SpacesVerified.Duality
import SpacesVerified.InternalHom
import SpacesVerified.LP26Inputs
import SpacesVerified.PerfectLocality
import SpacesVerified.Perfectness
import SpacesVerified.Properness
import SpacesVerified.QuasiPerfect
import SpacesVerified.Statements
import SpacesVerified.Supported

/-!
# GL26 §5, the rest, and Proposition 6.8 ⇐, unconditional

Guisado Villalgordo–Lank (GL26), §5 (`sec:quasi-perfect`) and §6.  The results of
`Spaces/QuasiPerfectRest/` and `Spaces/Dbcoh/Converse.lean` use only tagged inputs proved in
`SpacesVerified` and GL26 Lemma 5.4 (`boxObjIsCompactGeneratorQcStatement_holds_unconditional`,
`SpacesVerified/BoxGeneration.lean`).

## Main results

* **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`):
  `isQuasiPerfect_sheafHomObj_upperTimes_of_perf_unconditional`, and as stated, for the internal
  Hom of `D_qc(Y)`, `isQuasiPerfect_qcHom_upperTimes`;
* **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`):
  `isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_unconditional`;
* **Lemma 5.13** (`lem:zero_iff_pushforward_zero`):
  `isZero_iff_isZero_push_tensorObj_unconditional`;
* **Lemma 5.14** (`lem:upper_shriek_preserves_Dplusqc`):
  `exists_isGE_upperShriek_obj_unconditional`;
* **Proposition 5.6** (`prop:preservation_of_perfect`):
  `isQuasiPerfect_snd_iff_perf_transformOver_obj_unconditional`;
* **Proposition 6.8, (2) ⇒ (1)** (`prop:preservation_of_dbcoh`):
  `isRelativelyPerfect_of_transformOver_preserves_dbCoh_of_isRelativelyPerfectTFAE`, from GL26
  Theorem 1.3, every other premise proved.

## Implementation notes

Proposition 6.8, (2) ⇒ (1) takes GL26 Theorem 1.3 (`IsRelativelyPerfectTFAEStatement`) as a
premise, every other premise proved; with Theorem 1.3 proved
(`isRelativelyPerfect_tfae_unconditional`, `Theorem13.lean`) it is
`Section6.isRelativelyPerfect_of_transformOver_preserves_dbCoh_unconditional`
(`Section6Rest.lean`).

The statements are those of `Spaces/QuasiPerfectRest/` and `Spaces/Dbcoh/Converse.lean`.
Non-vacuity of Lemmas 5.10 and 5.11:
`isQuasiPerfect_sheafHomObj_upperTimes_of_perf_unconditional_nonVacuity`,
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_unconditional_nonVacuity`
(`f = 𝟙` on an affine space).

## References

* GL26, §5 (`sec:quasi-perfect`): Lemmas 5.4, 5.10, 5.11, 5.13, 5.14, Proposition 5.6; §6,
  Proposition 6.8 (`prop:preservation_of_dbcoh`); Theorem 1.3.

## Tags

quasi-perfect, relatively perfect, upper cross functor, Fourier–Mukai transform, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.QuasiPerfectRest ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`), unconditional: for
`f : Y ⟶ X` a morphism of quasi-compact
quasi-separated algebraic spaces and `E` an `f`-quasi-perfect pseudo-coherent complex on `Y`,
`R𝓗om(E, f^× P)` is `f`-quasi-perfect for every `P ∈ Perf(X)`
(`Spaces.QuasiPerfectRest.isQuasiPerfect_sheafHomObj_upperTimes_of_perf` with its inputs proved). -/
@[paper GL26 "lem:Ballard_relative_perf_implies_dual_is_such" "for the derived sheaf Hom"]
theorem isQuasiPerfect_sheafHomObj_upperTimes_of_perf_unconditional {hZ : B.Contains (⊤_
    Scheme.{u})} {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    {E : D B S hS Y} (hE : IsQuasiPerfect f E) (hpc : IsPseudoCoherent Y E)
    (P : (Spaces.Dqc X).FullSubcategory) (hP : Spaces.Perf X P.obj) :
    IsQuasiPerfect f
      (sheafHomObj E ((upperTimes (tag08FA B S hS) (tag0E55 B S hS) f hf).obj P).obj) :=
  isQuasiPerfect_sheafHomObj_upperTimes_of_perf (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
      (h08FA := tag08FA B S hS)
    (h0E55 := tag0E55 B S hS) (h08IN := tag08IN B S hS) (h0CR4 := tag0CR4 B S hS)
    (h0A8A := tag0A8A B S hS) (h08FAb := tag08FABound B S hS) (htr := qcohTruncLE B S hS)
    (hPq := perfectQcoh B S hS) (h09JB := tag09JB B S hS) (hGEt := perfectTensorGE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) f hf hXqc hE hpc P hP

/-- **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`), unconditional, as stated:
for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`
an `f`-quasi-perfect pseudo-coherent complex, `𝐑𝓗om(E, f^× P)` is `f`-quasi-perfect for every
`P ∈ Perf(X)`, where `𝐑𝓗om(E, -) = qcHom adjY E` is the internal Hom of `D_qc(Y)` (for a
coherator `adjY` of `Y`, Stacks 0CR4).  By
`isQuasiPerfect_sheafHomObj_upperTimes_of_perf_unconditional`, `R𝓗om(E, f^× P)` is
`f`-quasi-perfect, in particular in `D_qc(Y)`, so it is isomorphic to `𝐑𝓗om(E, f^× P)` (Lemma
2.11, `qcHomIsoSheafHomObj`). -/
@[paper GL26 "lem:Ballard_relative_perf_implies_dual_is_such"]
theorem isQuasiPerfect_qcHom_upperTimes {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory}
    (adjY : (Spaces.Dqc Y).ι ⊣ Q) {E : (Spaces.Dqc Y).FullSubcategory}
    (hE : IsQuasiPerfect f E.obj) (hpc : IsPseudoCoherent Y E.obj)
    (P : (Spaces.Dqc X).FullSubcategory) (hP : Spaces.Perf X P.obj) :
    IsQuasiPerfect f ((Spaces.Dqc Y).ι.obj
      ((qcHom adjY E).obj ((upperTimes (tag08FA B S hS) (tag0E55 B S hS) f hf).obj P))) := by
  have h := isQuasiPerfect_sheafHomObj_upperTimes_of_perf_unconditional f hf hXqc hE hpc P hP
  exact QuasiPerfectRest.isQuasiPerfect_of_iso
    (qcHomIsoSheafHomObj adjY E (tensorQcRightQcHomAdj (tag08F5 B S hS) adjY E) _ h.1).symm h

/-- **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`), unconditional: for
`f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`, `E`
is `f`-quasi-perfect iff `R𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)` preserves small coproducts
(`Spaces.QuasiPerfectRest.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom` with its
inputs proved). -/
@[paper GL26 "lem:f-quasi-perfect_via_small_coproducts"]
theorem isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_unconditional {hZ : B.Contains
    (⊤_ Scheme.{u})} {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f) {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory}
    (adjY : (Spaces.Dqc Y).ι ⊣ Q) (E : (Spaces.Dqc Y).FullSubcategory)
    (hXqc : IsQuasiCompactSpace B S hS X.1) :
    IsQuasiPerfect f E.obj ↔ ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J)
        (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f hf ⋙ qcHom adjY E) :=
  isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom (h06 := tag06UQ B S hS) (h08F3 :=
      tag08F3 B S hS) (h08F5 := tag08F5 B S hS)
    (h08FA := tag08FA B S hS) (h0E55 := tag0E55 B S hS) (h09M8 := tag09M8 B S hS)
    (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
    (hPq := perfectQcoh B S hS) f hf adjY E hXqc

/-- **Lemma 5.10, non-vacuity**, unconditional: on an affine space `X = h_{T₀}`, with `f = 𝟙`,
`E = 0` and `P = 0`, all hypotheses of `isQuasiPerfect_sheafHomObj_upperTimes_of_perf_unconditional`
hold
(`Spaces.QuasiPerfectRest.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity` with its inputs
proved). -/
theorem isQuasiPerfect_sheafHomObj_upperTimes_of_perf_unconditional_nonVacuity (hZ : B.Contains (⊤_
    Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (_ : IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1)
      (_ : IsAbsolutelyQuasiSeparated B S hS hZ (Supported.representedSpace T₀).1),
      IsQcqsHom hZ (𝟙 (Supported.representedSpace T₀)) ∧
      IsQuasiPerfect (𝟙 (Supported.representedSpace T₀)) 0 ∧
      IsPseudoCoherent (Supported.representedSpace T₀) 0 ∧
      Spaces.Perf (Supported.representedSpace T₀) (zeroQc (Supported.representedSpace T₀)).obj :=
  isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity (affineQuasiSeparatedYoneda B S hS)
      (isQuasiCompactOfIsIso B S hS) hZ T₀
    hT₀

/-- **Lemma 5.11, non-vacuity**, unconditional: on an affine space `X = h_{T₀}`, with `f = 𝟙`, a
coherator of `X` exists and `0 ∈ D_qc(X)`, so all hypotheses of
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_unconditional` hold
(`Spaces.QuasiPerfectRest.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`
with its inputs proved). -/
theorem isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_unconditional_nonVacuity (hZ :
    B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (_ : IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1)
      (_ : IsAbsolutelyQuasiSeparated B S hS hZ (Supported.representedSpace T₀).1),
      IsQcqsHom hZ (𝟙 (Supported.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Supported.representedSpace T₀) ⥤
          (Spaces.Dqc (Supported.representedSpace T₀)).FullSubcategory,
        Nonempty ((Spaces.Dqc (Supported.representedSpace T₀)).ι ⊣ Q)) ∧
      Spaces.Dqc (Supported.representedSpace T₀) 0 :=
  isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity
      (affineQuasiSeparatedYoneda B S hS) (isQuasiCompactOfIsIso B S hS)
    (tag0CR4 B S hS) hZ T₀ hT₀

/-- **Lemma 5.13** (`lem:zero_iff_pushforward_zero`), unconditional: for `f : Y ⟶ X` a morphism of
quasi-compact quasi-separated algebraic spaces and `P` a compact generator of `D_qc(Y)`,
`E ∈ D_qc(Y)` is zero iff `Rf_*(E ⊗^L P) ≅ 0`
(`Spaces.QuasiPerfectRest.isZero_iff_isZero_push_tensorObj` with its
inputs proved). -/
@[paper GL26 "lem:zero_iff_pushforward_zero"]
theorem isZero_iff_isZero_push_tensorObj_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) (hP : IsCompactGeneratorQc P)
    (E : D B S hS Y) (hE : Spaces.Dqc Y E) :
    IsZero E ↔ IsZero ((push f).obj (tensorObj E (qcObj P))) :=
  isZero_iff_isZero_push_tensorObj (tag06UQ B S hS) (supportTriangulated B S hS) (tag0AED B S hS)
      (tag0GFD B S hS)
    (tag09M8 B S hS) (perfectQcoh B S hS) hZ f hf P hP E hE

/-- **Lemma 5.14** (`lem:upper_shriek_preserves_Dplusqc`), unconditional: for `f : Y ⟶ X`
separated of finite presentation between Noetherian algebraic spaces and a Nagata
compactification `c : f = p ∘ j`, `f^! = Lj^* ∘ p^×` preserves `D^+_qc`
(`Spaces.QuasiPerfectRest.exists_isGE_upperShriek_obj` with its inputs proved). -/
@[paper GL26 "lem:upper_shriek_preserves_Dplusqc"]
theorem exists_isGE_upperShriek_obj_unconditional {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsNoethSepFpHom hZ f)
    (c : Compactification f) (E : (Spaces.Dqc X).FullSubcategory) (hE : ∃ a : ℤ, E.obj.IsGE a) :
    ∃ b : ℤ, ((upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
      (quasiCompactSource B S hS) c hf.noetherian_target.1
      hf.noetherian_target.2.1).obj E).obj.IsGE b :=
  exists_isGE_upperShriek_obj (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS) (quasiCompactSource
      B S hS)
    (tag08FABound B S hS) (qcohTruncLE B S hS) (flatPullbackExact B S hS) hf c E hE

/-- **Proposition 5.6** (`prop:preservation_of_perfect`), unconditional: for `S'` quasi-compact
quasi-separated, `f_i : Y_i ⟶ S'` from quasi-compact quasi-separated spaces and
`E ∈ D_qc(Y₁ ×_{S'} Y₂)`, `E` is `p₂`-quasi-perfect iff `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`
(`Spaces.QuasiPerfectRest.isQuasiPerfect_snd_iff_perf_transformOver_obj` with Lemma 5.4 and its
inputs proved). -/
@[paper GL26 "prop:preservation_of_perfect"]
theorem isQuasiPerfect_snd_iff_perf_transformOver_obj_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS'qc : IsQuasiCompactSpace B S hS S'.1) (hS'qs : IsAbsolutelyQuasiSeparated B S hS hZ S'.1)
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₁.1)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₂.1)
    (E : D B S hS (pullback f₁ f₂)) (hE : Spaces.Dqc _ E) :
    IsQuasiPerfect (pullback.snd f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, Spaces.Perf Y₁ A → Spaces.Perf Y₂ ((transformOver f₁ f₂ E).obj A) :=
  isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂ hZ (h06 := tag06UQ B S hS) (h08F5 := tag08F5 B
      S hS)
    (h08FA := tag08FA B S hS) (h08IN := tag08IN B S hS) (h09JB := tag09JB B S hS)
    (h09M8 := tag09M8 B S hS) (hPq := perfectQcoh B S hS) (hpp := perfectPullback B S hS)
    (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (hsuppT := supportTriangulated B S hS) (h08F3 := tag08F3 B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (h0GFD := tag0GFD B S hS)
        (boxObjIsCompactGeneratorQcStatement_holds_unconditional hZ)
    hS'qc hS'qs hY₁qc hY₁qs hY₂qc hY₂qs E hE

/-- **Proposition 6.8, (2) ⇒ (1)** (`prop:preservation_of_dbcoh`), from GL26 Theorem 1.3
(`h13 : IsRelativelyPerfectTFAEStatement`, proved as `isRelativelyPerfect_tfae_unconditional`;
the unconditional form is
`Section6.isRelativelyPerfect_of_transformOver_preserves_dbCoh_unconditional`), every other premise,
Lemma 5.4 included, proved: for `S'` Noetherian, `f_i : Y_i ⟶ S'` proper and
`E ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent, if `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` then `E` is
`p₁`-perfect (`Spaces.Dbcoh.isRelativelyPerfect_of_transformOver_preserves_dbCoh`). -/
theorem isRelativelyPerfect_of_transformOver_preserves_dbCoh_of_isRelativelyPerfectTFAE (hZ :
    B.Contains (⊤_ Scheme.{u}))
    (h13 : Statements.IsRelativelyPerfectTFAEStatement B S hS)
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : Statements.IsNoetherianSpace hZ S') (hf₁ : Statements.IsProperHom f₁)
    (hf₂ : Statements.IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hEq : Spaces.Dqc _ E) (hEpc : IsPseudoCoherent _ E)
    (h2 : ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) :
    Spaces.IsRelativelyPerfect (pullback.fst f₁ f₂) E :=
  Dbcoh.isRelativelyPerfect_of_transformOver_preserves_dbCoh hZ h13 (tag08F3 B S hS)
      (supportedDirectSums B S hS) (tag0GFD B S hS)
    (stepInputs B S hS) (perfectQcohSupported B S hS)
        (boxObjIsCompactGeneratorQcStatement_holds_unconditional hZ)
    (tag08F4 B S hS) (tag08F5 B S hS) (pseudoCoherentPullback B S hS) (tag08IK B S hS)
    (perfectQcoh B S hS) (tag08HP B S hS) (tag073B B S hS)
    (openSubspaceQuasiCompact B S hS) (coherentOfIso B S hS) (tensorIsLE B S hS)
    (perfectTensorPseudoCoherent B S hS) (properNoetherian B S hS) (tag08I3Perfect B S hS)
    (perfectPullback B S hS) (perfectTensorGE B S hS) (perfectTensorLE B S hS) (tag06UQ B S hS)
    (supportTriangulated B S hS) (tag0AEC B S hS) (tag0AED B S hS) (tag09M8 B S hS) f₁ f₂ hS'
    hf₁ hf₂ hEq hEpc h2

end RelativeFM.SpacesVerified
