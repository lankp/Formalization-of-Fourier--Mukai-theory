/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.ProjectiveCoproducts
import SpacesVerified.Supported
import SpacesVerified.LocallySmall
import Spaces.QuasiPerfectRest.Proposition512

/-!
# The localizing argument for base change maps (Neeman, Theorem 6.10)

The step of Neeman, *An improvement on the base-change theorem and the functor f^!*,
arXiv:1406.7599 ([Nee23]), that turns the coproduct clause of **Theorem 6.10** into its
isomorphism clause: in a cartesian square `W = X ×_Z Y` of Noetherian algebraic spaces with
`g : X ⟶ Z` proper and `v : Y ⟶ Z` flat, and for `w : U ⟶ W`, if the two functors
`Lw^*Lu^*g^×` and `Lw^*f^×Lv^*` respect coproducts, then `Lw^*` of the base change map
`Φ : Lu^*g^× ⟶ f^×Lv^*` is invertible on all of `D_qc(Z)`.

Proof: both functors are triangulated; `Lw^*Φ` is invertible on the compact (perfect, hence
bounded) objects by the bounded case (Stacks 0E9U, `isIso_upperTimesBaseChange_app_of_isFlat`);
`D_qc(Z)` is compactly generated (Stacks 09IY), so the full subcategory where `Lw^*Φ` is
invertible, a localizing subcategory containing the compacts, is everything (Stacks 09SN,
AxiomMath's `isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`).

## Main results

* `isIso_of_isIso_app_of_isCompactObject`: a natural transformation between triangulated
  functors out of `D_qc(Z)` respecting coproducts which is invertible on compact objects is
  invertible.
* `isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts`: the statement above.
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

/-- **The localizing argument** (Stacks 09SN): for `Z` quasi-compact and quasi-separated, a
natural transformation `τ : F ⟶ G` between triangulated functors `D_qc(Z) ⥤ D_qc(W)` which
respect coproducts is invertible as soon as it is invertible at every compact object. -/
theorem isIso_of_isIso_app_of_isCompactObject {Z W : AlgebraicSpaces B S hS}
    (hZqc : IsQuasiCompactSpace B S hS Z.1) (hZqs : IsAbsolutelyQuasiSeparated B S hS hZ Z.1)
    {F G : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2 ⥤
      Space.QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] (τ : F ⟶ G)
    (hτ : ∀ E, IsCompactObject.{u} E → IsIso (τ.app E)) : IsIso τ := by
  have := tag08F3 B S hS Z.1 Z.2
  have := locallySmall_qcohDerived Z
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS hZ Z hZqc hZqs
  have heq : ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => M) = ObjectProperty.singleton M := by
    ext K
    simp [ObjectProperty.ofObj_iff]
  have hgen' : ∀ K : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2,
      ((ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => M)).shiftClosure ℤ).rightOrthogonal K →
        IsZero K := by
    rw [heq]
    exact hMgen
  have : ∀ K, IsIso (τ.app K) := fun K =>
    StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
      τ (fun _ : PUnit.{u + 1} => M) (fun _ => hMc) hgen'
      (fun _ n => hτ _ (isCompactObject_shift hMc n)) K
  exact NatIso.isIso_of_isIso_app _

variable {W X Y Z U : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **The localizing argument for base change maps** ([Nee23], Theorem 6.10, the step from the
coproduct clause to the isomorphism clause): in a cartesian square `W = X ×_Z Y` of Noetherian
algebraic spaces with `g` proper and `v` flat, and for `w : U ⟶ W`, if `Lw^*Lu^*g^×` and
`Lw^*f^×Lv^*` respect coproducts then `Lw^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is
invertible for every `E ∈ D_qc(Z)`. -/
theorem isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts
    (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom)
    (hXN : IsNoetherian B S hS hZ X.1) (hZN : IsNoetherian B S hS hZ Z.1)
    (hYN : IsNoetherian B S hS hZ Y.1) (hvf : IsFlat B S hS v.hom) (w : U ⟶ W)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ U.1)
    (hl : ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) ((upperTimes g hg ⋙ pullQc u) ⋙ pullQc w))
    (hr : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((pullQc v ⋙ upperTimes f (isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1)) ⋙ pullQc w))
    (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((pullQc w).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E)) := by
  have hf := isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1
  have hWqc := isQuasiCompactSpace_of_isPullback hZ sq hg.srcQc hg.tgtQs hYN.1
  have hWqs := isAbsolutelyQuasiSeparated_of_isPullback hZ sq hg.srcQs hYN.2.1
  have huqc : IsQuasiCompact B S hS u.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hg.srcQs hWqc u.hom
  have huqs : IsQuasiSeparated B S hS u.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ W.2 hWqs u.hom
  have hvqc : IsQuasiCompact B S hS v.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Z.2 hZN.2.1 hYN.1 v.hom
  have hvqs : IsQuasiSeparated B S hS v.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYN.2.1 v.hom
  have hwqc : IsQuasiCompact B S hS w.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ W.2 hWqs hUqc w.hom
  have hwqs : IsQuasiSeparated B S hS w.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ U.2 hUqs w.hom
  have : (quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction hZ g hg.srcQc hg.srcQs hg.tgtQs).isTriangulated_rightAdjoint
  have : (quasicoherentDerivedRightAdjoint hZ f hf.srcQc hf.srcQs hf.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction hZ f hf.srcQc hf.srcQs hf.tgtQs).isTriangulated_rightAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS u huqc huqs).isTriangulated_leftAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS v hvqc hvqs).isTriangulated_leftAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS w hwqc hwqs).isTriangulated_leftAdjoint
  let τ : (quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs ⋙
        quasicoherentDerivedModulePullback u) ⋙ quasicoherentDerivedModulePullback w ⟶
      (quasicoherentDerivedModulePullback v ⋙
        quasicoherentDerivedRightAdjoint hZ f hf.srcQc hf.srcQs hf.tgtQs) ⋙
        quasicoherentDerivedModulePullback w :=
    Functor.whiskerRight (upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf) (pullQc w)
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs ⋙
        quasicoherentDerivedModulePullback u) ⋙ quasicoherentDerivedModulePullback w) := hl
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((quasicoherentDerivedModulePullback v ⋙
        quasicoherentDerivedRightAdjoint hZ f hf.srcQc hf.srcQs hf.tgtQs) ⋙
        quasicoherentDerivedModulePullback w) := hr
  have : IsIso τ := isIso_of_isIso_app_of_isCompactObject hZN.1 hZN.2.1 τ fun E hE => by
    have hEp := (isCompactObject_iff_isPerfect Z hZN.1 hZN.2.1 E).1 hE
    obtain ⟨a, -, ha, -⟩ := exists_isGE_isLE_of_isPerfect hZN.1 E.obj hEp
    have hb : DplusQc Z E.obj :=
      ⟨⟨a, fun n hn => (DerivedCategory.isZero_of_isGE E.obj a n hn (hX := ha))⟩, E.property⟩
    have := isIso_upperTimesBaseChange_app_of_isFlat hZ sq hg hgp hXN hZN hYN hvf E hb
    exact Functor.map_isIso (pullQc w) _
  exact NatIso.isIso_app_of_isIso τ E

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isIso_of_isIso_app_of_isCompactObject
#print axioms
  RelativeFM.SpacesVerified.Duality.isIso_pullQc_map_upperTimesBaseChange_app_of_preservesCoproducts
