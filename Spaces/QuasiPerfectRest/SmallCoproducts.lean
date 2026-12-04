/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.Preservation
import Spaces.BoxGeneration.NonVacuity
import Spaces.Stacks.Bridges
import FourierMukai.Prelim.Neeman51

/-!
# GL26 Lemma 5.11: `f`-quasi-perfectness via small coproducts

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`):

* **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`): let `f : Y ⟶ X` be a morphism of
  quasi-compact quasi-separated algebraic spaces.  For `E ∈ D_qc(Y)`, `E` is `f`-quasi-perfect iff
  `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)` preserves small coproducts
  (`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom`).  Proved, as stated.

## Proof (GL26's)

There is an adjunction `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` on `D_qc` (`pushTensorQcHomAdj`, the
composite of Lemma 2.11's `(- ⊗^L E) ⊣ 𝐑𝓗om(E, -)` and of `Rf_* ⊣ f^×`, Stacks 0E55), and the claim
is Neeman 1996, Theorem 5.1 (`RelativeFM.Adjunction.preservesColimitsOfShape_iff`,
`FourierMukai/Prelim/Neeman51.lean`, proved there): the right adjoint preserves coproducts iff the
left adjoint preserves compact objects, `D_qc(Y)` being compactly generated (Stacks 09IY, through
`BoxGeneration.exists_isCompactGeneratorQc`).  The compact objects of `D_qc` are the perfect ones
(Stacks 09M8), and `Rf_*(P ⊗^L E) ≅ Rf_*(E ⊗^L P)` (symmetry of `⊗^L`), so "the left adjoint
preserves compact objects" is Definition 5.1.

## Rendering

* "Small coproducts" are `Type u`-indexed coproducts, where `u` is the universe of the site
  (`D_qc` has these, Stacks 08F3, and no larger ones); compactness is against them
  (AxiomMath's `IsCompactObject.{u}`, the repository's `SumUniverse.IsCompactAb.{u}`).
* `𝐑𝓗om(E, -)` on `D_qc(Y)` is `qcHom adjY E` for any coherator `adjY : i ⊣ Q` of `Y` (GL26
  Lemma 2.11); `f^×` is `Duality.upperTimes`.
* `f` satisfies the hypotheses of Stacks 0E55 (`IsQcqsHom`: `Y` quasi-compact quasi-separated, `X`
  quasi-separated, `f` quasi-compact and quasi-separated) and `X` is quasi-compact, as in
  `isQuasiPerfect_sheafHomObj_upperTimes_of_perf`.

## Inputs

AxiomMath inputs: `Spaces.Tag06UQInput`, `Spaces.Tag08F5Input`, `Spaces.Tag08FAInput`,
`Duality.Tag0E55Input`, `Supported.Tag08F3Input`, `LP26.Tag09M8Input`,
`Supported.SupportTriangulatedInput`, `Supported.Tag0AECInput`, `Supported.Tag0AEDInput`,
`LP26.PerfectQcohInput`.  Neeman's theorem is proved in `FourierMukai/Prelim/Neeman51.lean`, not
assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space Opposite RelativeWeakApprox

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h06 : Tag06UQInput B S hS) (h08F3 : Tag08F3Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (hsuppT : SupportTriangulatedInput B S hS) (h0AEC : Tag0AECInput B S hS)
  (h0AED : Tag0AEDInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)

/-! ### The adjunction `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` -/

variable {hZ} in
/-- **`Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` on `D_qc`** (GL26, proof of Lemma 5.11): the composite of
`(- ⊗^L E) ⊣ 𝐑𝓗om(E, -)` on `D_qc(Y)` (Lemma 2.11, `tensorQcRightQcHomAdj`) and
`Rf_* ⊣ f^×` (Stacks 0E55, `upperTimesAdj`). -/
def pushTensorQcHomAdj {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) :
    tensorQcRight h08F5 E ⋙ pushQc h08FA f hf.qc hf.qs ⊣
      upperTimes h08FA h0E55 f hf ⋙ qcHom adjY E :=
  (tensorQcRightQcHomAdj h08F5 adjY E).comp (upperTimesAdj h08FA h0E55 f hf)

/-! ### Compact objects of `D_qc` -/

variable {hZ} in
include h09M8 in
/-- **Stacks 09M8**, in the form used here: for `X` quasi-compact and quasi-separated, an object
of `D_qc(X)` is compact against `Type u`-indexed direct sums iff it is perfect.  AxiomMath's
compactness `IsCompactObject.{u}` is `SumUniverse.IsCompactAb.{u}` (Stacks 07LS,
`Stacks.isCompactObject_iff_sumUniverse_isCompactAb`). -/
theorem isCompactAb_iff_perf {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (P : (Dqc X).FullSubcategory) :
    SumUniverse.IsCompactAb.{u} P ↔ Perf X P.obj :=
  (Stacks.isCompactObject_iff_sumUniverse_isCompactAb P).symm.trans (h09M8 hZ X hXqc hXqs P)

/-! ### Lemma 5.11 -/

variable {hZ} in
include h06 h08F3 h08F5 h09M8 hsuppT h0AEC h0AED hPq in
/-- **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces (`IsQcqsHom hZ f`, `X` quasi-compact) and
`E ∈ D_qc(Y)`.  Then `E` is `f`-quasi-perfect
iff `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)` preserves small (`Type u`-indexed) coproducts.  Here
`𝐑𝓗om(E, -) = qcHom adjY E` for any coherator `adjY` of `Y` (Lemma 2.11). -/
theorem isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hXqc : IsQuasiCompactSpace B S hS X.1) :
    IsQuasiPerfect f E.obj ↔ ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (upperTimes h08FA h0E55 f hf ⋙ qcHom adjY E) := by
  have := Dqc_isTriangulated h06 Y
  have := Dqc_isTriangulated h06 X
  have : HasCoproducts.{u} (Dqc Y).FullSubcategory := h08F3 Y.1 Y.2
  have : HasCoproducts.{u} (Dqc X).FullSubcategory := h08F3 X.1 X.2
  let adj := pushTensorQcHomAdj h08F5 h08FA h0E55 f hf adjY E
  -- `D_qc(Y)` is compactly generated (Stacks 09IY).
  obtain ⟨G, hG⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y hf.srcQc hZ
    hf.srcQs
  let G' : (Dqc Y).FullSubcategory := G
  have hGc : ∀ n : ℤ, SumUniverse.IsCompactAb.{u} (G'⟦n⟧) := fun n =>
    sumUniverse_isCompactAb_shift ((Stacks.isCompactObject_iff_sumUniverse_isCompactAb G').1 hG.1) n
  have hgen : ∀ M : (Dqc Y).FullSubcategory,
      (∀ A : (Dqc Y).FullSubcategory, SumUniverse.IsCompactAb.{u} A → ∀ g : A ⟶ M, g = 0) →
        IsZero M := by
    intro M hM
    refine IsZero.of_full_of_faithful_of_isZero (Dqc Y).ι M (hG.2 M.obj M.property fun n g => ?_)
    have h := congrArg (fun φ => φ.hom)
      (hM _ (hGc n) (ObjectProperty.homMk (((Dqc Y).ι.commShiftIso n).hom.app G' ≫ g)))
    change ((Dqc Y).ι.commShiftIso n).hom.app G' ≫ g = 0 at h
    calc g = ((Dqc Y).ι.commShiftIso n).inv.app G' ≫
          (((Dqc Y).ι.commShiftIso n).hom.app G' ≫ g) := by
          rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      _ = 0 := by rw [h, comp_zero]
  refine Iff.trans ?_ (RelativeFM.Adjunction.preservesColimitsOfShape_iff.{u} adj hgen).symm
  constructor
  · intro hE A hA
    rw [isCompactAb_iff_perf h09M8 hf.srcQc hf.srcQs] at hA
    rw [isCompactAb_iff_perf h09M8 hXqc hf.tgtQs]
    exact RingedSite.IsPerfect.of_iso _ (hE.2 A.obj hA)
      ((push f).mapIso (((tensorBraiding Y).app E.obj).app A.obj))
  · intro hF
    refine ⟨E.property, fun P hP => ?_⟩
    let P' : (Dqc Y).FullSubcategory := ⟨P, hPq Y P hP⟩
    have h := (isCompactAb_iff_perf h09M8 hXqc hf.tgtQs _).1
      (hF P' ((isCompactAb_iff_perf h09M8 hf.srcQc hf.srcQs P').2 hP))
    exact RingedSite.IsPerfect.of_iso _ h
      ((push f).mapIso (((tensorBraiding Y).app E.obj).app P).symm)

end RelativeFM.Spaces.QuasiPerfectRest
