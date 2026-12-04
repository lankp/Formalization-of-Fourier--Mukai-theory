/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Lemma109
import Spaces.LP26.Recollement

/-!
# GL26 Remark 2.6, (1) ⇔ (4): equivalences of `D_qc` and of `Perf`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.6** (`rmk:equivalences_induced`), over algebraic spaces.  For Noetherian algebraic
spaces `Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves coproducts:
(1) `Φ` is an equivalence iff (4) `Φ` restricts to an equivalence on `Perf`.

## What is proved

* `isEquivalenceOn_perf_of_isEquivalence`: (1) ⇒ (4).  An equivalence preserves and reflects
  compact objects, and the compact objects of `D_qc(Y_i)` are the perfect ones (Stacks 09M8).
  (Exactness and coproducts are not used.)
* `isEquivalence_of_isEquivalenceOn_perf`: (4) ⇒ (1), GL26's argument: `Φ` has a right adjoint
  (Brown representability, Stacks 0A8G, `LP26.isLeftAdjoint_of_brown`), which preserves coproducts
  because `Φ` preserves compact objects (Neeman 1996, Theorem 5.1), and the unit and counit are
  invertible at compact generators (GL26 Lemma 2.5,
  `lem:equivalence_or_fully_faithful_via_compacts`, in the form
  `DescentAscent.isEquivalence_of_isEquivalenceOn`).

GL26 obtains (1) ⇒ (4) through (2) and (3) (and cites Canonaco–Haesemeyer–Neeman–Stellari,
Theorem B, for them); the direct argument above gives (1) ⇒ (4) at once.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Supported RelativeFM.Spaces.QuasiPerfectRest RelativeWeakApprox

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (h09M8 : LP26.Tag09M8Input B S hS) {hZ : B.Contains (⊤_ Scheme.{u})}
  {Y₁ Y₂ : AlgebraicSpaces B S hS} [(Dqc Y₁).IsTriangulated] [(Dqc Y₂).IsTriangulated]
  (Φ : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)

omit [(Dqc Y₂).IsTriangulated] in
include h09M8 in
/-- **Remark 2.6, (1) ⇒ (4)** (`rmk:equivalences_induced`): an equivalence
`Φ : D_qc(Y₁) ⟶ D_qc(Y₂)`, for `Y_i` quasi-compact quasi-separated, restricts to an equivalence
`Perf(Y₁) ⟶ Perf(Y₂)`. -/
theorem isEquivalenceOn_perf_of_isEquivalence (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hY₁qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₁.1)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1)
    (hY₂qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₂.1) [Φ.IsEquivalence] :
    IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory => Perf Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory => Perf Y₂ A.obj) Φ := by
  have hadd : Φ.asEquivalence.functor.Additive :=
    RelativeFM.Adjunction.left_adjoint_additive_of_pretriangulated Φ.asEquivalence.toAdjunction
  have hcomp : ∀ P : (Dqc Y₁).FullSubcategory,
      SumUniverse.IsCompactAb.{u} (Φ.obj P) ↔ SumUniverse.IsCompactAb.{u} P :=
    fun P => SumUniverse.isCompactAb_functor_obj_iff Φ.asEquivalence P
  have hperf : ∀ P : (Dqc Y₁).FullSubcategory, Perf Y₂ (Φ.obj P).obj ↔ Perf Y₁ P.obj := fun P =>
    (isCompactAb_iff_perf h09M8 hY₂qc hY₂qs (Φ.obj P)).symm.trans
      ((hcomp P).trans (isCompactAb_iff_perf h09M8 hY₁qc hY₁qs P))
  refine isEquivalenceOn_of_fullyFaithfulOn
    (fullyFaithfulOn_of_full_faithful fun A hA => (hperf A).2 hA) fun Bq hB => ?_
  let e : Φ.obj (Φ.asEquivalence.inverse.obj Bq) ≅ Bq := Φ.asEquivalence.counitIso.app Bq
  have : (Perf Y₂).IsClosedUnderIsomorphisms := inferInstance
  exact ⟨_, (hperf _).1 ((Perf Y₂).prop_of_iso ((Dqc Y₂).ι.mapIso e.symm) hB), ⟨e.symm⟩⟩

variable (h0A8G : LP26.Tag0A8GInput.{u}) (h08F3 : Tag08F3Input B S hS)
  (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS)

include h09M8 h0A8G h08F3 h06 hsuppT h0AEC h0AED in
/-- **Brown representability for `D_qc`** (Stacks 0A8G; Neeman 1996, Theorem 4.1): for `Y₁`
quasi-compact quasi-separated, an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves
coproducts has a right adjoint (`D_qc(Y₁)` has a compact generator, Stacks 09IY). -/
theorem isLeftAdjoint_of_preservesCoproducts (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hY₁qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₁.1) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) Φ) : Φ.IsLeftAdjoint := by
  have : HasCoproducts.{u} (Dqc Y₁).FullSubcategory := h08F3 Y₁.1 Y₁.2
  obtain ⟨G₁, hG₁c, hG₁⟩ := exists_compactGenerator h06 hsuppT h0AEC h0AED h09M8 hY₁qc hY₁qs
  exact LP26.isLeftAdjoint_of_brown h0A8G Φ hΦ G₁
    ((Stacks.isCompactObject_iff_sumUniverse_isCompactAb G₁).2 hG₁c) hG₁

include h09M8 h08F3 h06 hsuppT h0AEC h0AED in
/-- **Remark 2.6, (4) ⇒ (1), for a left adjoint**: an exact left adjoint
`Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` restricting to an equivalence `Perf(Y₁) ⟶ Perf(Y₂)` is an equivalence
(Neeman 1996 Theorem 5.1 and GL26 Lemma 2.5, as
`DescentAscent.isEquivalence_of_isEquivalenceOn`). -/
theorem isEquivalence_of_isEquivalenceOn_perf_of_adjunction
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hY₁qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₁.1)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1)
    (hY₂qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₂.1) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory} (adj : Φ ⊣ R)
    (h : IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory => Perf Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory => Perf Y₂ A.obj) Φ) : Φ.IsEquivalence := by
  have : HasCoproducts.{u} (Dqc Y₁).FullSubcategory := h08F3 Y₁.1 Y₁.2
  have : HasCoproducts.{u} (Dqc Y₂).FullSubcategory := h08F3 Y₂.1 Y₂.2
  obtain ⟨G₁, hG₁c, hG₁⟩ := exists_compactGenerator h06 hsuppT h0AEC h0AED h09M8 hY₁qc hY₁qs
  obtain ⟨G₂, hG₂c, hG₂⟩ := exists_compactGenerator h06 hsuppT h0AEC h0AED h09M8 hY₂qc hY₂qs
  have hc₁ := sumCompactObjects_eq h09M8 hY₁qc hY₁qs
  have hc₂ := sumCompactObjects_eq h09M8 hY₂qc hY₂qs
  have hFc : ∀ A : (Dqc Y₁).FullSubcategory, SumUniverse.IsCompactAb.{u} A →
      SumUniverse.IsCompactAb.{u} (Φ.obj A) := fun A hA =>
    (isCompactAb_iff_perf h09M8 hY₂qc hY₂qs _).2
      ((DescentAscent.IsEquivalenceOn.fullyFaithfulOn h).choose A
        ((isCompactAb_iff_perf h09M8 hY₁qc hY₁qs A).1 hA))
  have h' : IsEquivalenceOn (sumCompactObjects.{u} (Dqc Y₁).FullSubcategory)
      (sumCompactObjects.{u} (Dqc Y₂).FullSubcategory) Φ := by
    rw [hc₁, hc₂]
    exact h
  exact isEquivalence_of_isEquivalenceOn adj hFc le_rfl le_rfl h' hG₁c hG₁ hG₂c hG₂

include h09M8 h0A8G h08F3 h06 hsuppT h0AEC h0AED in
/-- **Remark 2.6, (4) ⇒ (1)** (`rmk:equivalences_induced`): let `Y₁`, `Y₂` be quasi-compact
quasi-separated algebraic spaces and `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` an exact functor that preserves
coproducts.  If `Φ` restricts to an equivalence `Perf(Y₁) ⟶ Perf(Y₂)`, then `Φ` is an
equivalence.  Brown representability (Stacks 0A8G), Neeman 1996 Theorem 5.1 and GL26 Lemma 2.5. -/
theorem isEquivalence_of_isEquivalenceOn_perf (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hY₁qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₁.1)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1)
    (hY₂qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₂.1) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) Φ)
    (h : IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory => Perf Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory => Perf Y₂ A.obj) Φ) : Φ.IsEquivalence :=
  have := isLeftAdjoint_of_preservesCoproducts h09M8 Φ h0A8G h08F3 h06 hsuppT h0AEC h0AED hY₁qc
    hY₁qs hΦ
  isEquivalence_of_isEquivalenceOn_perf_of_adjunction h09M8 Φ h08F3 h06 hsuppT h0AEC h0AED hY₁qc
    hY₁qs hY₂qc hY₂qs (Adjunction.ofIsLeftAdjoint Φ) h

end RelativeFM.Spaces.Equivalences
