/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.Zero
import Spaces.BaseChange.Inputs
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.DistinguishedTrianglesGeneral

/-!
# GL26 Proposition 5.6: `p₂`-quasi-perfect kernels are those preserving perfect objects

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`):

* **Proposition 5.6** (`prop:preservation_of_perfect`): let `S` be a quasi-compact quasi-separated
  algebraic space, `f_i : Y_i ⟶ S` morphisms of quasi-compact quasi-separated algebraic spaces and
  `p_i` the projections of `Y₁ ×_S Y₂`.  For `E ∈ D_qc(Y₁ ×_S Y₂)`: `E` is `p₂`-quasi-perfect iff
  `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)` (`isQuasiPerfect_snd_iff_perf_transformOver_obj`).

## What is proved

`isQuasiPerfect_snd_iff_perf_transformOver_obj`, GL26's statement, **conditional on GL26 Lemma 5.4**
(`lem:neeman2023cor5_10`, the box product of compact generators is a compact generator) in the form
of its statement `BoxGeneration.BoxObjIsCompactGeneratorQcStatement`, which is proved
unconditionally in `SpacesVerified`
(`SpacesVerified.boxObjIsCompactGeneratorQcStatement_holds_unconditional`); in `Spaces` it is a
hypothesis.  The implication (1) ⇒ (2) (`perf_transformOver_obj_of_isQuasiPerfect_snd`) does not use
it.

`isQuasiPerfect_of_compactGenerator`: for a quasi-compact quasi-separated morphism `f : Y ⟶ X` of
quasi-compact quasi-separated spaces, `E ∈ D_qc(Y)` is `f`-quasi-perfect as soon as
`Rf_*(E ⊗^L G)` is perfect for one compact generator `G` of `D_qc(Y)` (the thick-envelope step of
the proof below; used again for GL26 Proposition 12.8, `Spaces/Locus/Proposition128.lean`).

## Proof (GL26's)

(1) ⇒ (2): `Lp₁^*` preserves perfect objects, and `Φ_E(A) = Rp₂_*(Lp₁^*A ⊗^L E)`.

(2) ⇒ (1): the objects `Q ∈ D_qc(Y₁ ×_S Y₂)` with `Rp₂_*(E ⊗^L Q)` perfect form a thick
subcategory (`pushTensorPerfZ`: perfect objects are stable under shifts and extensions, Stacks
08G9 via AxiomMath's `isPerfect_shift_general`, `isPerfect_obj₂_of_distinguished_general`, and
under retracts, being the compact objects of `D_qc(Y₂)`, Stacks 09M8).  It contains the box
product `G = Lp₁^*G₁ ⊗^L Lp₂^*G₂` of compact generators `G_i` of `D_qc(Y_i)` (Stacks 09IY), since
`Rp₂_*(E ⊗^L G) ≅ Φ_E(G₁) ⊗^L G₂` (associativity and symmetry of `⊗^L` and the projection formula,
Stacks 08IN) is perfect (09JB).  By Lemma 5.4, `G` is a compact generator of
`D_qc(Y₁ ×_S Y₂)`, so its thick envelope is `Perf(Y₁ ×_S Y₂)` (GL26 Lemma A.9: 0GFD with 0AED;
GL26 cites 09SR and 09M8), and the property holds for every perfect object.

## Rendering

`Φ_E` is `transformOver f₁ f₂ E` on all of `D(𝒪_{Y₁})`; perfect objects lie in `D_qc`.

## Inputs

`BoxGeneration.BoxObjIsCompactGeneratorQcStatement` (hypothesis, proved in `SpacesVerified`);
AxiomMath inputs: `Spaces.Tag06UQInput`, `Spaces.Tag08F5Input`, `Spaces.Tag08FAInput`,
`BaseChange.Tag08INInput`, `QuasiPerfect.Tag09JBInput`, `LP26.Tag09M8Input`,
`LP26.PerfectQcohInput`, `LP26.PerfectPullbackInput`, `LP26.Tag073BInput`, `LP26.Tag073BTwoInput`,
`LP26.QuasiCompactSourceInput`, `Supported.SupportTriangulatedInput`, `Supported.Tag08F3Input`,
`Supported.Tag0AECInput`, `Supported.Tag0AEDInput`, `Supported.Tag0GFDInput`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space Opposite RelativeWeakApprox ZeroObject

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The objects `Q` with `Rf_*(E ⊗^L Q)` perfect -/

section Kernel

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y)

/-- The objects `Q` of `D(𝒪_Y)` with `Rf_*(E ⊗^L Q)` perfect. -/
def pushTensorPerf : ObjectProperty (D B S hS Y) :=
  fun Q => Perf X ((push f).obj (tensorObj E Q))

instance : (pushTensorPerf f E).IsClosedUnderIsomorphisms where
  of_iso e h := RingedSite.IsPerfect.of_iso _ h ((push f).mapIso (((tensor Y).obj E).mapIso e))

instance : (pushTensorPerf f E).ContainsZero where
  exists_zero := ⟨0, isZero_zero _,
    Perf_of_isZero (isZero_push_obj f (isZero_tensorObj_right E (isZero_zero _)))⟩

instance : (pushTensorPerf f E).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun Q (h : Perf X ((push f).obj (tensorObj E Q))) => by
    let _ := (smallEtaleDerivedTensorProduct B S hS Y).commShift_right E
    let _ : (push f).CommShift ℤ := Perfectness.push_commShift' f
    change Perf X ((push f).obj (tensorObj E (Q⟦a⟧)))
    exact RingedSite.IsPerfect.of_iso _ (RingedSite.isPerfect_shift_general _ h a)
      ((push f).mapIso
        ((((smallEtaleDerivedTensorProduct B S hS Y).tensor.obj E).commShiftIso a).app Q) ≪≫
        ((push f).commShiftIso a).app _).symm⟩

instance : (pushTensorPerf f E).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ => by
    have hT₁ := ((smallEtaleDerivedTensorProduct B S hS Y).exact_right E).map_distinguished T hT
    have hT₂ := (Perfectness.push_isTriangulated' f).map_distinguished _ hT₁
    exact RingedSite.isPerfect_obj₂_of_distinguished_general (smallEtaleRingedSite B S hS X.1 X.2)
      _ hT₂ h₁ h₃)

instance : (pushTensorPerf f E).IsTriangulated where

/-- The same property on `D_{qc,|Y|}(Y)`. -/
def pushTensorPerfZ [(qcohDerived Y).IsTriangulated]
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 Set.univ)] :
    ObjectProperty (DqcZ Y Set.univ) :=
  fun Q => pushTensorPerf f E ((ιZ Y Set.univ).obj Q)

variable [(qcohDerived Y).IsTriangulated]
  [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 Set.univ)]

instance : (pushTensorPerfZ f E).IsClosedUnderIsomorphisms where
  of_iso e h := (pushTensorPerf f E).prop_of_iso ((ιZ Y Set.univ).mapIso e) h

instance : (pushTensorPerfZ f E).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (pushTensorPerf f E).prop_of_isZero
    ((ιZ Y Set.univ).map_isZero (isZero_zero _))⟩

instance : (pushTensorPerfZ f E).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun Q h => (pushTensorPerf f E).prop_of_iso
    (((ιZ Y Set.univ).commShiftIso a).app Q).symm ((pushTensorPerf f E).le_shift a _ h)⟩

instance : (pushTensorPerfZ f E).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ =>
    (pushTensorPerf f E).ext_of_isTriangulatedClosed₂ _
      ((ιZ Y Set.univ).map_distinguished T hT) h₁ h₃)

instance : (pushTensorPerfZ f E).IsTriangulated where

/-- **Retracts**: for `X` quasi-compact quasi-separated, `f` quasi-compact quasi-separated and
`E ∈ D_qc(Y)`, the property is stable under retracts, perfect objects of `D_qc(X)` being its
compact objects (Stacks 09M8), which are stable under retracts. -/
theorem isStableUnderRetracts_pushTensorPerfZ (h08F5 : Tag08F5Input B S hS)
    (h08FA : Tag08FAInput B S hS) (h08F3 : Tag08F3Input B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (hE : Dqc Y E) :
    (pushTensorPerfZ f E).IsStableUnderRetracts where
  of_retract {Q Q'} r h := by
    have := h08F3 X.1 X.2
    let F : DqcZ Y Set.univ ⥤ D B S hS X :=
      ιZ Y Set.univ ⋙ (tensor Y).obj E ⋙ push f
    have hq : ∀ R : DqcZ Y Set.univ, Dqc X (F.obj R) := fun R =>
      h08FA f hfqc hfqs _ (h08F5 Y E _ hE R.obj.property)
    let R : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 := ⟨F.obj Q, hq Q⟩
    let R' : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 := ⟨F.obj Q', hq Q'⟩
    have hR' : IsCompactObject.{u} R' := (h09M8 hZ X hXqc hXqs R').2 h
    have hR : IsCompactObject.{u} R := isCompactObject_of_retract hR'
      (ObjectProperty.homMk (F.map r.i)) (ObjectProperty.homMk (F.map r.r))
      (ObjectProperty.hom_ext _ (by
        change F.map r.i ≫ F.map r.r = 𝟙 _
        rw [← F.map_comp, r.retract, F.map_id]))
    exact (h09M8 hZ X hXqc hXqs R).1 hR

end Kernel

/-! ### Quasi-perfectness is tested on one compact generator -/

section Generator

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h06 : Tag06UQInput B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (hsuppT : SupportTriangulatedInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)

include h06 h08F5 h08FA h09M8 hPq hsuppT h08F3 h0AED h0GFD in
/-- **Quasi-perfectness is tested on one compact generator** (the argument of GL26
Proposition 5.6, `prop:preservation_of_perfect`, and of the proof of Proposition 12.8,
`prop:relatively_perfect_locus`): let `f : Y ⟶ X` be a quasi-compact quasi-separated morphism of
quasi-compact quasi-separated algebraic spaces, `E ∈ D_qc(Y)` and `G` a compact generator of
`D_qc(Y)`.  If `Rf_*(E ⊗^L G)` is perfect, then `E` is `f`-quasi-perfect.

The objects `Q` with `Rf_*(E ⊗^L Q)` perfect form a thick subcategory (`pushTensorPerfZ`)
containing `G`, whose thick envelope is `Perf(Y)` (GL26 Lemma A.9: Stacks 0GFD with 0AED). -/
theorem isQuasiPerfect_of_compactGenerator {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    {E : D B S hS Y} (hE : Dqc Y E)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) (hG : IsCompactGeneratorQc G)
    (h : Perf X ((push f).obj (tensorObj E (qcObj G)))) : IsQuasiPerfect f E := by
  refine ⟨hE, fun P hP => ?_⟩
  have := isTriangulated_qcohDerived h06 Y
  have := isTriangulated_support hsuppT Y Set.univ
  have := isStableUnderRetracts_pushTensorPerfZ f E h08F5 h08FA h08F3 h09M8 hZ hXqc hXqs hfqc
    hfqs hE
  have hT : IsClosed (Set.univ : Set (points B S hS Y.1)) := isClosed_univ
  have hTc : _root_.IsCompact (Set.univ : Set (points B S hS Y.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  have hGp : Perf Y (qcObj G) := (h09M8 hZ Y hYqc hYqs G).1 hG.1
  let G' : DqcZ Y Set.univ := ⟨G, fun _ => Set.subset_univ _⟩
  have hGg : IsPaperGenerator G' := by
    intro F hF
    have h0 : IsZero ((ιZ Y Set.univ).obj F) :=
      hG.2 _ F.obj.property fun n g =>
        (Dbcoh.forall_shift_hom_eq_zero_iff Y Set.univ G' F n).1 (hF n) g
    exact IsZero.of_full_of_faithful_of_isZero (ιZ Y Set.univ) F h0
  -- the thick envelope of `G` is `Perf(Y)`
  have henv := triangEnvelope_singleton_eq_isCompactObject h0AED h0GFD Y hYqc hZ hYqs
    Set.univ hT hTc G' hGp hGg
  have hle : (ObjectProperty.singleton G').triangEnvelope ≤ pushTensorPerfZ f E := by
    rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
    exact h
  let P' : DqcZ Y Set.univ := ⟨⟨P, hPq Y P hP⟩, fun _ => Set.subset_univ _⟩
  have hP' : IsCompactObject.{u} P' :=
    (isCompactObject_iff_isPerfect h0AED Y hYqc hZ hYqs Set.univ hT hTc P').2 hP
  exact hle P' (by rw [henv]; exact hP')

end Generator

/-! ### Proposition 5.6 -/

section Proposition

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- `Φ_E(A) ≅ Rp₂_*(E ⊗^L Lp₁^*A)`: the symmetry of `⊗^L`. -/
def transformObjIso (E : D B S hS (pullback f₁ f₂)) (A : D B S hS Y₁) :
    (transformOver f₁ f₂ E).obj A ≅
      (push (pullback.snd f₁ f₂)).obj (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A)) :=
  (push (pullback.snd f₁ f₂)).mapIso
    (((tensorBraiding _).app ((pull (pullback.fst f₁ f₂)).obj A)).app E)

/-- **Proposition 5.6, (1) ⇒ (2)** (`prop:preservation_of_perfect`): if `E` is
`p₂`-quasi-perfect, then `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`. -/
theorem perf_transformOver_obj_of_isQuasiPerfect_snd (hpp : LP26.PerfectPullbackInput B S hS)
    {E : D B S hS (pullback f₁ f₂)} (hE : IsQuasiPerfect (pullback.snd f₁ f₂) E)
    (A : D B S hS Y₁) (hA : Perf Y₁ A) : Perf Y₂ ((transformOver f₁ f₂ E).obj A) :=
  RingedSite.IsPerfect.of_iso _ (hE.2 _ (hpp (pullback.fst f₁ f₂) A hA))
    (transformObjIso f₁ f₂ E A).symm

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h06 : Tag06UQInput B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (h09JB : QuasiPerfect.Tag09JBInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS) (h073B : LP26.Tag073BInput B S hS)
  (h073B2 : LP26.Tag073BTwoInput B S hS) (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (hsuppT : SupportTriangulatedInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)

include h06 h08F5 h08FA h08IN h09JB h09M8 hPq hpp h073B h073B2 hsrc hsuppT h08F3 h0AEC h0AED
  h0GFD in
/-- **Proposition 5.6** (`prop:preservation_of_perfect`), **conditional on Lemma 5.4**
(`h54 : BoxGeneration.BoxObjIsCompactGeneratorQcStatement`, proved in `SpacesVerified`; module
docstring).  Let `S'` be a quasi-compact quasi-separated algebraic space and `f_i : Y_i ⟶ S'`
morphisms from quasi-compact quasi-separated spaces.  For `E ∈ D_qc(Y₁ ×_{S'} Y₂)`, `E` is
`p₂`-quasi-perfect iff `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`. -/
theorem isQuasiPerfect_snd_iff_perf_transformOver_obj
    (h54 : BoxObjIsCompactGeneratorQcStatement (S := S) (hS := hS)
    hZ)
    (hS'qc : IsQuasiCompactSpace B S hS S'.1) (hS'qs : IsAbsolutelyQuasiSeparated B S hS hZ S'.1)
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₁.1)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₂.1)
    (E : D B S hS (pullback f₁ f₂)) (hE : Dqc _ E) :
    IsQuasiPerfect (pullback.snd f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A) := by
  refine ⟨fun h => perf_transformOver_obj_of_isQuasiPerfect_snd f₁ f₂ hpp h, fun h => ?_⟩
  obtain ⟨hWqc, hWqs⟩ := pullback_isQcqs f₁ f₂ hZ h073B h073B2 hsrc hS'qs hY₁qc hY₁qs hY₂qc hY₂qs
  have hp₂qc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom :=
    h073B hZ Y₂.2 hY₂qs hWqc (pullback.snd f₁ f₂).hom
  have hp₂qs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom :=
    h073B2 hZ (pullback f₁ f₂).2 hWqs (pullback.snd f₁ f₂).hom
  -- compact generators and the box product
  obtain ⟨G₁, hG₁⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y₁ hY₁qc hZ hY₁qs
  obtain ⟨G₂, hG₂⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y₂ hY₂qc hZ hY₂qs
  obtain ⟨hGq, hG⟩ := h54 f₁ f₂ hS'qc hS'qs hY₁qc hY₁qs hY₂qc hY₂qs G₁ G₂ hG₁ hG₂
  have hG₁p : Perf Y₁ (qcObj G₁) := (h09M8 hZ Y₁ hY₁qc hY₁qs G₁).1 hG₁.1
  have hG₂p : Perf Y₂ (qcObj G₂) := (h09M8 hZ Y₂ hY₂qc hY₂qs G₂).1 hG₂.1
  -- the box product satisfies the property: `Rp₂_*(E ⊗ Lp₁^*G₁ ⊗ Lp₂^*G₂) ≅ Φ_E(G₁) ⊗ G₂`
  have hΦ : Perf Y₂ ((push (pullback.snd f₁ f₂)).obj
      (tensorObj E ((pull (pullback.fst f₁ f₂)).obj (qcObj G₁)))) :=
    RingedSite.IsPerfect.of_iso _ (h _ hG₁p) (transformObjIso f₁ f₂ E _)
  have hM : Dqc (pullback f₁ f₂) (tensorObj E ((pull (pullback.fst f₁ f₂)).obj (qcObj G₁))) :=
    h08F5 (pullback f₁ f₂) E _ hE (hPq (pullback f₁ f₂) _ (hpp (pullback.fst f₁ f₂) _ hG₁p))
  have hproj := h08IN (pullback.snd f₁ f₂) hp₂qc hp₂qs _ hM (qcObj G₂) (hPq Y₂ _ hG₂p)
  have hbox : Perf Y₂ ((push (pullback.snd f₁ f₂)).obj
      (tensorObj E (boxObj f₁ f₂ (qcObj G₁) (qcObj G₂)))) := by
    refine RingedSite.IsPerfect.of_iso _ (QuasiPerfect.perf_tensorObj h09JB hΦ hG₂p)
      (@asIso _ _ _ _ _ hproj ≪≫ (push (pullback.snd f₁ f₂)).mapIso ?_)
    exact QuasiPerfect.tensorAssocIso E _ _
  -- hence every perfect object of `D_qc(Y₁ ×_{S'} Y₂)` (`isQuasiPerfect_of_compactGenerator`)
  exact isQuasiPerfect_of_compactGenerator hZ h06 h08F5 h08FA h09M8 hPq hsuppT h08F3 h0AED h0GFD
    (pullback.snd f₁ f₂) hWqc hWqs hY₂qc hY₂qs hp₂qc hp₂qs hE ⟨_, hGq⟩ hG hbox

end Proposition

end RelativeFM.Spaces.QuasiPerfectRest
