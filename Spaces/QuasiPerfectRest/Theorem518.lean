/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.Proposition516
import Spaces.QuasiPerfectRest.Ballard
import Spaces.QuasiPerfectRest.TensorUnit
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.StructureSheafPerfect

/-!
# GL26 Theorem 5.18: the adjunction `Rf_*(- ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`), **Theorem 5.18** (`thm:adjoint_dqc_for_f-quasi-perfect`): let
`f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces.  If `E ∈ D_qc(Y)` is
`f`-quasi-perfect and pseudo-coherent, then there is an adjunction

`Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) : D_qc(Y) ⇄ D_qc(X) : E ⊗^L Lf^*(-)`.

## What is proved

* `pushTensorQcHomDualizingAdjPullTensor`: **Theorem 5.18**, from tagged AxiomMath inputs only, as
  an adjunction of functors `D_qc(Y) ⇄ D_qc(X)`:
  `tensorQcRight K₀ ⋙ pushQc f ⊣ pullQc f ⋙ tensorQc E`, `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`
  (`(qcHom adjY E).obj (dualizingQc f)`, the internal Hom of `D_qc(Y)` for a coherator `adjY`).
  This is the shape of the premise `adj518` of `Spaces/BaseChangeAdjoints/Transform.lean`
  (`transformLeftAdjOfPushTensorAdj`, `baseChangeTransformLeftAdjOfPushTensorAdj`), which it
  discharges there.
* `rhomUpperDualIso`: `𝐑𝓗om(K₀, f^×(-)) ≅ E ⊗^L Lf^*(-)`.
* `isQuasiPerfect_qcHom_dualizing`: `𝐑𝓗om(E, f^×𝒪_X)` is `f`-quasi-perfect (Lemma 5.10,
  `lem:Ballard_relative_perf_implies_dual_is_such`, at `P = 𝒪_X`, read through Lemma 2.11).
* `perf_structureObj`: `𝒪_X` is a perfect object of `D(𝒪_X)` (AxiomMath's
  `isPerfect_derivedStructureSheaf`); `isQuasiPerfect_of_iso`.

## Proof (GL26's)

GL26 writes natural isomorphisms `Hom(A, E ⊗^L Lf^*G) ≅ Hom(Rf_*(A ⊗^L K₀), G)`.  Here the same
four steps are isomorphisms of right adjoints: with `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`,

`Rf_*(- ⊗^L K₀) ⊣ 𝐑𝓗om(K₀, f^×(-))`           (tensor/hom and `Rf_* ⊣ f^×`, `pushTensorQcHomAdj`)
`𝐑𝓗om(K₀, f^×G) ≅ 𝐑𝓗om(K₀, f^×𝒪_X) ⊗^L Lf^*G`  (Proposition 5.12 for `K₀`, which is
                                                `f`-quasi-perfect by Lemma 5.10)
`≅ E ⊗^L Lf^*G`                                 (Proposition 5.16: `ν : E ≅ 𝐑𝓗om(K₀, f^×𝒪_X)`).

## Rendering

"Morphism of quasi-compact quasi-separated algebraic spaces" is `IsQcqsHom hZ f` (the hypotheses
of Stacks 0E55: `Y` quasi-compact quasi-separated, `X` quasi-separated, `f` quasi-compact and
quasi-separated) together with `X` quasi-compact.  `𝐑𝓗om` is the internal Hom of `D_qc(Y)` for a
coherator `adjY` of `Y` (Lemma 2.11).

## Inputs

AxiomMath theorems only: the tagged inputs of Proposition 5.12, Proposition 5.16 and Lemma 5.10,
and `RingedSite.isPerfect_derivedStructureSheaf` (in the import closure).

## Non-vacuity

The hypotheses are those of Lemma 5.10 together with a coherator of `Y`:
`isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`,
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`
(`Spaces/QuasiPerfectRest/NonVacuity.lean`; an affine space, `f = 𝟙`, `E = 0`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.QuasiPerfect
  RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Preliminaries -/

/-- **`𝒪_X` is a perfect object of `D(𝒪_X)`** (Stacks 08G5; AxiomMath's
`RingedSite.isPerfect_derivedStructureSheaf` on the small étale site of `X`). -/
theorem perf_structureObj (X : AlgebraicSpaces B S hS) : Perf X (Kernels.structureObj X) := by
  have h := RingedSite.isPerfect_derivedStructureSheaf (smallEtaleRingedSite B S hS X.1 X.2)
  rwa [RingedSite.derivedStructureSheaf_eq_singleFunctor_obj] at h

/-- `f`-quasi-perfectness (Definition 5.1) is invariant under isomorphism. -/
theorem isQuasiPerfect_of_iso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} {E F : D B S hS Y}
    (e : E ≅ F) (h : IsQuasiPerfect f E) : IsQuasiPerfect f F :=
  ⟨fun n => SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e) (h.1 n),
    fun P hP => RingedSite.IsPerfect.of_iso _ (h.2 P hP)
      ((push f).mapIso (((tensor Y).mapIso e).app P))⟩

/-! ### `𝐑𝓗om(E, f^×𝒪_X)` is `f`-quasi-perfect -/

section Main

variable (hassoc : Mates.PullTensorAssocInput B S hS)
  (hbraid : Mates.PullTensorBraidingInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h0E55 : Tag0E55Input B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (h0A8A : Tag0A8AInput B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (htr : QcohTruncLEInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h09JB : Tag09JBInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (hT : Mates.TensorHomDiagonalPerfectInput B S hS)
  (h06 : Tag06UQInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  {hZ : B.Contains (⊤_ Scheme.{u})}

include h08F4 h08F5 h08IN h0CR4 h0A8A h08FAb htr hPq h09JB hGEt hpt in
/-- **`𝐑𝓗om(E, f^×𝒪_X)` is `f`-quasi-perfect** (GL26 Lemma 5.10,
`lem:Ballard_relative_perf_implies_dual_is_such`, at `P = 𝒪_X`), for the internal Hom of
`D_qc(Y)`: let `f : Y ⟶ X` be as in Stacks 0E55 with `X` quasi-compact and `E ∈ D_qc(Y)`
`f`-quasi-perfect and pseudo-coherent.  Lemma 5.10 is stated for the derived sheaf Hom; the two
agree by Lemma 2.11, `f^×𝒪_X` being bounded below. -/
theorem isQuasiPerfect_qcHom_dualizing {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom hZ f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    (hEpc : IsPseudoCoherent Y E.obj) :
    IsQuasiPerfect f ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf)).obj := by
  have hP : Perf X (structureQcObj X).obj := perf_structureObj X
  have hplus : DplusQc Y (dualizingQc h08FA h0E55 f hf).obj :=
    dplusQc_upperTimes_obj_of_perf h08FA h0E55 h08FAb htr hGEt f hf hXqc (structureQcObj X) hP
  exact isQuasiPerfect_of_iso
    (tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent h08F5 h0A8A adjY E
        (tensorQcRightQcHomAdj h08F5 adjY E) hEpc
      (dualizingQc h08FA h0E55 f hf) hplus).symm
    (isQuasiPerfect_sheafHomObj_upperTimes_of_perf h08F4 h08F5 h08FA h0E55 h08IN h0CR4 h0A8A h08FAb
        htr hPq h09JB hGEt hpt f hf hXqc
      hE hEpc (structureQcObj X) hP)

/-! ### Theorem 5.18 -/

include h08F4 h08IN h0CR4 h0A8A h08FAb htr hPq h09JB hGEt hpt hT h06 h08F3 h09M8 hsuppT h0AEC
  h0AED h0GFD hassoc hbraid in
/-- **`𝐑𝓗om(K₀, f^×(-)) ≅ E ⊗^L Lf^*(-)` on `D_qc`**, for `K₀ = 𝐑𝓗om(E, f^×𝒪_X)` and `E`
`f`-quasi-perfect and pseudo-coherent: Proposition 5.12 for the `f`-quasi-perfect `K₀` at
`G = 𝒪_X`, then the inverse of `ν : E ≅ 𝐑𝓗om(K₀, f^×𝒪_X)` (Proposition 5.16).  The second and
third isomorphisms of GL26's proof of Theorem 5.18. -/
def rhomUpperDualIso {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    (hEpc : IsPseudoCoherent Y E.obj) :
    upperTimes h08FA h0E55 f hf ⋙
        qcHom adjY ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf)) ≅
      pullQc h08F4 f ⋙ tensorQc h08F5 E :=
  have h512 := isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect (h08F4 := h08F4) (h08F5 := h08F5)
      (h08FA := h08FA)
    (h0E55 := h0E55) (hassoc := hassoc) (hbraid := hbraid) (h08IN := h08IN) (hT := hT)
    (h0A8A := h0A8A) (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8) (hsuppT := hsuppT)
    (h0AEC := h0AEC) (h0AED := h0AED) (hPq := hPq) f hf hXqc adjY
    (coheratorAdj h0CR4 hZ X hXqc hf.tgtQs)
    ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf))
    (isQuasiPerfect_qcHom_dualizing h08F4 h08F5 h08FA h0E55 h08IN h0CR4 h0A8A h08FAb htr hPq
      h09JB hGEt hpt f hf hXqc adjY E hE hEpc) (structureQcObj X)
  have hν := isIso_bidualNu_of_isQuasiPerfect h08F5 h08FA h0E55 h08F4 h08IN hassoc hbraid hT h0A8A
      h06 hsuppT
    h0AEC h0AED h0GFD h09M8 hPq f hf adjY E hE
  (qcHomUpperTimesIso hassoc hbraid h08F4 h08F5 h08FA h08IN h0E55 f adjY
      ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf))
      (fun A => @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ h512 A)).symm ≪≫
    isoWhiskerLeft (pullQc h08F4 f) (tensorQcMapIso h08F5 (@asIso _ _ _ _ _ hν).symm)

include h08F4 h08IN h0CR4 h0A8A h08FAb htr hPq h09JB hGEt hpt hT h06 h08F3 h09M8 hsuppT h0AEC
  h0AED h0GFD hassoc hbraid in
/-- **Theorem 5.18** (`thm:adjoint_dqc_for_f-quasi-perfect`).  Let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces (`IsQcqsHom`, `X` quasi-compact) and `E ∈ D_qc(Y)`
`f`-quasi-perfect and pseudo-coherent.  Then

`Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)`

as functors `D_qc(Y) ⇄ D_qc(X)`.  `𝐑𝓗om` is the internal Hom of `D_qc(Y)` for a coherator `adjY`
of `Y`.  GL26's proof: `pushTensorQcHomAdj` for `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`, with its right adjoint
`𝐑𝓗om(K₀, f^×(-))` replaced by `E ⊗^L Lf^*(-)` (`rhomUpperDualIso`: Propositions 5.12, 5.16,
Lemma 5.10). -/
def pushTensorQcHomDualizingAdjPullTensor {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom
    hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    (hEpc : IsPseudoCoherent Y E.obj) :
    tensorQcRight h08F5 ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf)) ⋙
        pushQc h08FA f hf.qc hf.qs ⊣ pullQc h08F4 f ⋙ tensorQc h08F5 E :=
  (pushTensorQcHomAdj h08F5 h08FA h0E55 f hf adjY
      ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf))).ofNatIsoRight
    (rhomUpperDualIso hassoc hbraid h08F4 h08F5 h08FA h0E55 h08IN h0CR4 h0A8A h08FAb htr hPq h09JB
      hGEt hpt hT h06 h08F3 h09M8 hsuppT h0AEC h0AED h0GFD f hf hXqc adjY E hE hEpc)

end Main

end RelativeFM.Spaces.QuasiPerfectRest
