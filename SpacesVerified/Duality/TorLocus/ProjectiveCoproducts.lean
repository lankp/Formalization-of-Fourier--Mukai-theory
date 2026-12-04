/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.Pasting
import SpacesVerified.Duality.NonVacuity

/-!
# `g^×` respects coproducts over the Tor-dimension locus of a projective factorization
(Neeman, Lemma 6.5 (ii))

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), **Lemma 6.5 (ii)**, for Noetherian algebraic spaces and the trivial square
(`v = id`): let `g = p ∘ i` with `i : W ⟶ P` proper (in [Nee23], a closed immersion into the
projective bundle `P = 𝐏(𝒱)` of a vector bundle) and `p : P ⟶ Y` proper and perfect (in [Nee23],
the projection of `𝐏(𝒱)`).  Let `s : V ⟶ P` be flat (in [Nee23], the inclusion of an open
subset) with `U = W ×_P V`, `r : U ⟶ W`, `i' : U ⟶ V`, and suppose that `i'` is perfect (of
finite Tor dimension).  Then `Lr^* ∘ g^× : D_qc(Y) ⥤ D_qc(U)` respects coproducts.

Proof ([Nee23]): `Lr^* ∘ (p ∘ i)^× ≅ Lr^* ∘ i^× ∘ p^× ≅ i'^× ∘ Ls^* ∘ p^×`, the second
isomorphism being the base change map of the square, invertible by [Nee23, Lemma 5.20 (i)]
(`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`); `Ls^*` is a left adjoint, and `p^×`,
`i'^×` respect coproducts since `p`, `i'` are proper and perfect ([Nee23, Corollary 5.18 (iii)]:
`Rp_*` preserves perfect, that is compact, objects by Stacks 0E4U, and a right adjoint whose left
adjoint preserves a compact generator respects coproducts, Stacks 09M8, 09IY).

"Of finite Tor dimension" is rendered by `Space.IsPerfect`, as in
`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`; the two agree for morphisms of finite
type of locally Noetherian spaces (Stacks 068B).

## Main results

* `preservesCoproducts_upperTimes_of_isProper_of_isPerfect`: `g^×` respects coproducts for `g`
  proper and perfect with Noetherian target.
* `preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect`: [Nee23, Lemma 6.5 (ii)] for
  `v = id`, in the form above.
* `upperTimes_comp_pullQc_coproducts_nonVacuity`: its hypotheses hold for the identities of an
  affine Noetherian space and a flat map onto it.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- `Lf^* : D_qc(Y) ⥤ D_qc(X)` respects coproducts, being a left adjoint, for `f` quasi-compact
and quasi-separated. -/
theorem preservesCoproducts_pullQc {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (pullQc f) :=
  have := (quasicoherentDerivedModuleAdjunction B S hS f hfqc hfqs).leftAdjoint_preservesColimits
  (inferInstance : PreservesColimitsOfShape (Discrete J) (quasicoherentDerivedModulePullback f))

/-- **`g^×` respects coproducts for `g` proper and perfect** ([Nee23, Corollary 5.18 (iii)]):
for `g : X ⟶ Y` proper and perfect with `Y` Noetherian, `Rg_*` carries a compact generator `M`
of `D_qc(X)` (Stacks 09IY) to a perfect, hence compact, object (Stacks 0E4U, 09M8), so its right
adjoint `g^×` respects coproducts. -/
theorem preservesCoproducts_upperTimes_of_isProper_of_isPerfect {X Y : AlgebraicSpaces B S hS}
    (g : X ⟶ Y) (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom)
    (hgperf : Space.IsPerfect B S hS g.hom) (hYN : IsNoetherian B S hS hZ Y.1) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes g hg) := by
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS hZ X hg.srcQc hg.srcQs
  have hM := (isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs M).1 hMc
  have hgM := isPerfect_derivedModulePushforward_of_isProper B S hS hZ g hYN hgperf hgp M.obj hM
  rw [totalRightDerived_modulePushforward_eq] at hgM
  have hgMc := (isCompactObject_iff_isPerfect Y hYN.1 hYN.2.1 ((pushQc g hg.qc hg.qs).obj M)).2 hgM
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS Y.1 Y.2
  let adj : quasicoherentDerivedPushforward B S hS g hg.qc hg.qs ⊣
      (upperTimes g hg : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
        Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) := upperTimesAdj g hg
  have := adj.right_adjoint_additive
  have h := CategoryTheory.Pretriangulated.preservesCoproducts_of_isCompactObject_map
    adj M hMgen hMc hgMc J
  exact h

variable {U W P V Y : AlgebraicSpaces B S hS} {r : U ⟶ W} {i' : U ⟶ V} {i : W ⟶ P}
  {s : V ⟶ P}

/-- **[Nee23, Lemma 6.5 (ii)]** for `v = id`, for Noetherian algebraic spaces: for `i : W ⟶ P`
and `p : P ⟶ Y` proper, `p` perfect, a cartesian square `U = W ×_P V` with `s : V ⟶ P` flat and
`i' : U ⟶ V` perfect, the functor `Lr^* ∘ (p ∘ i)^× : D_qc(Y) ⥤ D_qc(U)` respects coproducts. -/
@[paper Nee23 "6.5" "(ii), for v = id and g = p ∘ i with p proper and perfect"]
theorem preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect (sq : IsPullback r i' i s)
    (p : P ⟶ Y) (hi : IsQcqsHom hZ i) (hp : IsQcqsHom hZ p) (hip : IsQcqsHom hZ (i ≫ p))
    (hip' : IsProper B S hS i.hom) (hpp : IsProper B S hS p.hom)
    (hWN : IsNoetherian B S hS hZ W.1) (hPN : IsNoetherian B S hS hZ P.1)
    (hVN : IsNoetherian B S hS hZ V.1) (hYN : IsNoetherian B S hS hZ Y.1)
    (hsf : IsFlat B S hS s.hom) (hpperf : Space.IsPerfect B S hS p.hom)
    (hi'perf : Space.IsPerfect B S hS i'.hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes (i ≫ p) hip ⋙ pullQc r) := by
  have hi'p : IsProper B S hS i'.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hip'
  have hi' : IsQcqsHom hZ i' := isQcqsHom_of_isPullback sq hi hVN.1 hVN.2.1
  have hsqc : IsQuasiCompact B S hS s.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ P.2 hPN.2.1 hVN.1 s.hom
  have hsqs : IsQuasiSeparated B S hS s.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ V.2 hVN.2.1 s.hom
  have : ∀ E, IsIso ((upperTimesBaseChange sq hi hVN.1 hVN.2.1 hsf).app E) := fun E =>
    isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect hZ sq hi hip' hWN hPN hVN hsf hi'perf E
  have : IsIso (upperTimesBaseChange sq hi hVN.1 hVN.2.1 hsf) := NatIso.isIso_of_isIso_app _
  have e : upperTimes (i ≫ p) hip ⋙ pullQc r ≅ upperTimes p hp ⋙ (pullQc s ⋙ upperTimes i' hi') :=
    Functor.isoWhiskerRight (upperTimesCompIso (tag08FA B S hS) (tag0E55 B S hS) i p hi hp hip) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (asIso (upperTimesBaseChange sq hi hVN.1 hVN.2.1 hsf))
  have := preservesCoproducts_upperTimes_of_isProper_of_isPerfect p hp hpp hpperf hYN J
  have := preservesCoproducts_pullQc s hsqc hsqs J
  have := preservesCoproducts_upperTimes_of_isProper_of_isPerfect i' hi' hi'p hi'perf hVN J
  exact preservesColimitsOfShape_of_natIso e.symm

/-- **Non-vacuity** of `preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect`: over an affine
locally Noetherian base `S`, the square of identities of `S` with the flat
`s = h(𝟙 S)` satisfies all its hypotheses (`i = p = 𝟙` proper and perfect, `i' = 𝟙` perfect,
everything Noetherian). -/
theorem upperTimes_comp_pullQc_coproducts_nonVacuity (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (_ : IsPullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hi : IsQcqsHom hZ (𝟙 (baseSpace B S hS)))
      (_ : IsNoetherian B S hS hZ (baseSpace B S hS).1)
      (_ : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      IsProper B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom ∧
        Space.IsPerfect B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
          (upperTimes (𝟙 (baseSpace B S hS) ≫ 𝟙 (baseSpace B S hS))
            ((Category.comp_id (𝟙 (baseSpace B S hS))).symm ▸ hi) ⋙
            pullQc (𝟙 (baseSpace B S hS))) := by
  obtain ⟨sq, hg, hN, hv, hp, hperf, -, -, -⟩ :=
    upperTimesBaseChange_etale_perfect_nonVacuity B S hS hZ
  exact ⟨sq, hg, hN, hv, hp, hperf, fun J =>
    preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect sq _ hg hg _ hp hp hN hN hN hN hv
      hperf hperf J⟩

end RelativeFM.SpacesVerified.Duality

#print axioms
  RelativeFM.SpacesVerified.Duality.preservesCoproducts_upperTimes_of_isProper_of_isPerfect
#print axioms
  RelativeFM.SpacesVerified.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.upperTimes_comp_pullQc_coproducts_nonVacuity
