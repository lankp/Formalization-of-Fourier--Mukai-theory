/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.Converse
import Spaces.Perfectness.Affine

/-!
# GL26 Lemma 5.13: zero objects are detected by `Rf_*(- ⊗^L P)`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`):

* **Lemma 5.13** (`lem:zero_iff_pushforward_zero`): let `f : Y ⟶ X` be a morphism of quasi-compact
  quasi-separated algebraic spaces and `P` a compact generator of `D_qc(Y)`.  Then `E ∈ D_qc(Y)` is
  zero iff `Rf_*(E ⊗^L P) ≅ 0` (`isZero_iff_isZero_push_tensorObj`).  Proved, as stated.

## Proof

The objects `Q` of `D_qc(Y)` with `Rf_*(E ⊗^L Q) ≅ 0` form a triangulated subcategory
(`pushTensorKernel`, the kernel of `Rf_*(E ⊗^L -)`; `Rf_*` and `E ⊗^L -` are exact), closed under
direct summands.  If it contains `P`, it contains the thick envelope of `P`, which is the whole of
`Perf(Y)` (GL26 Lemma A.9 in its classical-generation form,
`Supported.triangEnvelope_singleton_eq_isCompactObject`: Stacks 0GFD with 0AED), in particular the
dual `P^∨`.  Then `Rf_* R𝓗om(P, E) ≅ Rf_*(E ⊗^L P^∨) ≅ 0` (Stacks 08JJ,
`sheafHomIsoTensorDualRight`), so every morphism `P[n] ⟶ E` vanishes
(`BoxGeneration.subsingleton_hom_of_isZero_push_sheafHom`: the unit of `⊗^L`, tensor/hom,
`Lf^*𝒪_X ≅ 𝒪_Y`, `Lf^* ⊣ Rf_*`), and `E ≅ 0` because `P` is a generator.

GL26 argues with `Hom(𝒪_X, Rf_*(E ⊗^L P)[n]) ≅ Hom(P^∨, E[n])` and the assertion that `P^∨` is
a compact generator; the thick-envelope step above is the reason why `P^∨` is one, so the two
proofs use the same facts.

## Rendering

`P` is an object of AxiomMath's `D_QCoh(𝒪_Y)` with `BoxGeneration.IsCompactGeneratorQc P`;
`Rf_*` is `Spaces.push f` on `D(𝒪_Y)`, and `f` satisfies the hypotheses of Stacks 0E55
(`Duality.IsQcqsHom`; only that `Y` is quasi-compact and quasi-separated is used).

## Inputs

`Spaces.Tag06UQInput`, `Supported.SupportTriangulatedInput` (the triangulated structures),
`Supported.Tag0AEDInput`, `Supported.Tag0GFDInput` (Lemma A.9), `LP26.Tag09M8Input` (compact
objects are perfect) and `LP26.PerfectQcohInput` (perfect objects are in `D_qc`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space Opposite RelativeWeakApprox ZeroObject

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Supported

universe w v u

/-! ### Lemma 5.13 -/

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The kernel of `Rf_*(E ⊗^L -)` -/

section Kernel

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y)

/-- The objects `Q` of `D(𝒪_Y)` with `Rf_*(E ⊗^L Q) ≅ 0`. -/
def pushTensorKernel : ObjectProperty (D B S hS Y) :=
  fun Q => IsZero ((push f).obj (tensorObj E Q))

instance : (pushTensorKernel f E).IsClosedUnderIsomorphisms where
  of_iso e h := IsZero.of_iso h ((push f).mapIso (((tensor Y).obj E).mapIso e)).symm

instance : (pushTensorKernel f E).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, isZero_push_obj f (isZero_tensorObj_right E (isZero_zero _))⟩

instance : (pushTensorKernel f E).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun Q (h : IsZero ((push f).obj (tensorObj E Q))) => by
    let _ := (smallEtaleDerivedTensorProduct B S hS Y).commShift_right E
    let _ : (push f).CommShift ℤ := Perfectness.push_commShift' f
    change IsZero ((push f).obj (tensorObj E (Q⟦a⟧)))
    refine IsZero.of_iso ((shiftFunctor _ a).map_isZero h)
      ((push f).mapIso
        ((((smallEtaleDerivedTensorProduct B S hS Y).tensor.obj E).commShiftIso a).app Q) ≪≫
        ((push f).commShiftIso a).app _)⟩

instance : (pushTensorKernel f E).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ => by
    let _ := (smallEtaleDerivedTensorProduct B S hS Y).commShift_right E
    have := (smallEtaleDerivedTensorProduct B S hS Y).exact_right E
    let _ : (push f).CommShift ℤ := Perfectness.push_commShift' f
    have := Perfectness.push_isTriangulated' f
    have hT₁ := ((smallEtaleDerivedTensorProduct B S hS Y).exact_right E).map_distinguished T hT
    have hT₂ := (Perfectness.push_isTriangulated' f).map_distinguished _ hT₁
    exact Triangle.isZero₂_of_isZero₁₃ _ hT₂ h₁ h₃)

instance : (pushTensorKernel f E).IsStableUnderRetracts where
  of_retract {Q Q'} r (h : IsZero ((push f).obj (tensorObj E Q'))) := by
    let F := ((tensor Y).obj E) ⋙ push f
    change IsZero (F.obj Q)
    rw [IsZero.iff_id_eq_zero]
    have e : 𝟙 (F.obj Q) = F.map r.i ≫ F.map r.r := by rw [← F.map_comp, r.retract, F.map_id]
    rw [e, h.eq_of_tgt (F.map r.i) 0, zero_comp]

instance : (pushTensorKernel f E).IsTriangulated where

/-- The objects `Q` of `D_{qc,|Y|}(Y)` with `Rf_*(E ⊗^L Q) ≅ 0`. -/
def pushTensorKernelZ [(qcohDerived Y).IsTriangulated]
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 Set.univ)] :
    ObjectProperty (DqcZ Y Set.univ) :=
  fun Q => pushTensorKernel f E ((ιZ Y Set.univ).obj Q)

variable [(qcohDerived Y).IsTriangulated]
  [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 Set.univ)]

instance : (pushTensorKernelZ f E).IsClosedUnderIsomorphisms where
  of_iso e h := (pushTensorKernel f E).prop_of_iso ((ιZ Y Set.univ).mapIso e) h

instance : (pushTensorKernelZ f E).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (pushTensorKernel f E).prop_of_isZero
    ((ιZ Y Set.univ).map_isZero (isZero_zero _))⟩

instance : (pushTensorKernelZ f E).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun Q h => (pushTensorKernel f E).prop_of_iso
    (((ιZ Y Set.univ).commShiftIso a).app Q).symm ((pushTensorKernel f E).le_shift a _ h)⟩

instance : (pushTensorKernelZ f E).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ =>
    (pushTensorKernel f E).ext_of_isTriangulatedClosed₂ _
      ((ιZ Y Set.univ).map_distinguished T hT) h₁ h₃)

instance : (pushTensorKernelZ f E).IsStableUnderRetracts where
  of_retract r h := (pushTensorKernel f E).prop_of_retract (r.map (ιZ Y Set.univ)) h

instance : (pushTensorKernelZ f E).IsTriangulated where

end Kernel

variable (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)

include h06 hsuppT h0AED h0GFD h09M8 hPq in
/-- **Lemma 5.13** (`lem:zero_iff_pushforward_zero`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces and `P` a compact generator of `D_qc(Y)`.  Then
`E ∈ D_qc(Y)` is zero iff `Rf_*(E ⊗^L P) ≅ 0`. -/
theorem isZero_iff_isZero_push_tensorObj (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B
    S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) (hP : IsCompactGeneratorQc P)
    (E : D B S hS Y) (hE : Dqc Y E) :
    IsZero E ↔ IsZero ((push f).obj (tensorObj E (qcObj P))) := by
  constructor
  · intro h
    exact isZero_push_obj f (isZero_tensorObj_left h _)
  intro h
  have := isTriangulated_qcohDerived h06 Y
  have := isTriangulated_support hsuppT Y Set.univ
  have hT : IsClosed (Set.univ : Set (points B S hS Y.1)) := isClosed_univ
  have hTc : _root_.IsCompact (Set.univ : Set (points B S hS Y.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  -- `P` as an object of `D_{qc,|Y|}(Y)`, a perfect generator
  let P' : DqcZ Y Set.univ := ⟨P, fun _ => Set.subset_univ _⟩
  have hPp : Perf Y (qcObj P) := (h09M8 hZ Y hf.srcQc hf.srcQs P).1 hP.1
  have hPg : IsPaperGenerator P' := by
    intro F hF
    have h0 : IsZero ((ιZ Y Set.univ).obj F) :=
      hP.2 _ F.obj.property fun n g =>
        (Dbcoh.forall_shift_hom_eq_zero_iff Y Set.univ P' F n).1 (hF n) g
    exact IsZero.of_full_of_faithful_of_isZero (ιZ Y Set.univ) F h0
  -- the kernel of `Rf_*(E ⊗^L -)` contains the thick envelope of `P`, hence `P^∨`
  have henv := triangEnvelope_singleton_eq_isCompactObject h0AED h0GFD Y hf.srcQc hZ hf.srcQs
    Set.univ hT hTc P' hPp hPg
  have hle : (ObjectProperty.singleton P').triangEnvelope ≤
      pushTensorKernelZ f E := by
    rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
    exact h
  let Pd : DqcZ Y Set.univ :=
    ⟨⟨dual (qcObj P), hPq Y _ (perf_dual hPp)⟩, fun _ => Set.subset_univ _⟩
  have hPd : IsCompactObject.{u} Pd :=
    (isCompactObject_iff_isPerfect h0AED Y hf.srcQc hZ hf.srcQs Set.univ hT hTc Pd).2
      (perf_dual hPp)
  have hzd : IsZero ((push f).obj (tensorObj E (dual (qcObj P)))) :=
    hle Pd (by rw [henv]; exact hPd)
  -- `Rf_* R𝓗om(P, E) ≅ 0`, so every map `P[n] ⟶ E` vanishes
  have hz : IsZero ((push f).obj (sheafHomObj (qcObj P) E)) :=
    hzd.of_iso ((push f).mapIso ((sheafHomIsoTensorDualRight (qcObj P) hPp).app E))
  refine hP.2 E hE fun n g => ?_
  have := subsingleton_hom_of_isZero_push_sheafHom f (qcObj P) E hz n
  exact Subsingleton.elim _ _

end RelativeFM.Spaces.QuasiPerfectRest
