/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfect.Neeman53
import Spaces.QuasiPerfect.Bounded
import Spaces.Properness.Inputs
import Spaces.BoxGeneration.Lemma54

/-!
# GL26 Lemma 5.10: `R𝓗om(E, f^× P)` is `f`-quasi-perfect

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`):

* **Stacks 08J9** on an algebraic space: `R𝓗om(A, R𝓗om(B, C)) ≅ R𝓗om(A ⊗^L B, C)`, naturally in
  `C` (`sheafHomTensorIso`).  Proved here: both sides are right adjoints of
  `(- ⊗^L A) ⊗^L B ≅ - ⊗^L (A ⊗^L B)` (the associator of `⊗^L`, Stacks 0FPT), and Mathlib's
  `conjugateIsoEquiv` turns the isomorphism of left adjoints into one of right adjoints.
* **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`): let `f : Y ⟶ X` be a morphism
  of quasi-compact quasi-separated algebraic spaces and `E` an `f`-quasi-perfect pseudo-coherent
  complex on `Y`.  Then `R𝓗om(E, f^× P)` is `f`-quasi-perfect for every `P ∈ Perf(X)`
  (`isQuasiPerfect_sheafHomObj_upperTimes_of_perf`).  Proved, as stated.

## Proof (GL26's)

`f^× P ∈ D^+_qc(Y)` (Stacks 0E56; `P` is bounded below, a perfect object on a quasi-compact space),
so `R𝓗om(E, f^× P) ∈ D_qc(Y)` (Stacks 0A8A).  For `Q ∈ Perf(Y)`:

`R𝓗om(E, f^× P) ⊗^L Q ≅ R𝓗om(Q^∨, R𝓗om(E, f^× P))` (08JJ, `Q^∨∨ ≅ Q`)
`≅ R𝓗om(Q^∨ ⊗^L E, f^× P)` (08J9, `sheafHomTensorIso`),

and `Q^∨ ⊗^L E` is pseudo-coherent (Stacks 09J9), so this is the `D_qc` internal Hom
`𝐑𝓗om(Q^∨ ⊗^L E, f^× P)` (Lemma 2.11).  By Lemma 5.9,
`Rf_* 𝐑𝓗om(Q^∨ ⊗^L E, f^× P) ≅ 𝐑𝓗om(Rf_*(Q^∨ ⊗^L E), P)`, and `Rf_*(Q^∨ ⊗^L E)` is perfect
(`E` is `f`-quasi-perfect, `Q^∨` perfect), so the right side is `R𝓗om` of two perfect objects
(Lemma 2.11 again), `≅ P ⊗^L Rf_*(Q^∨ ⊗^L E)^∨` (08JJ), perfect (09JB).

## Rendering

`R𝓗om(E, f^× P)` is the derived sheaf Hom `sheafHomObj E (f^× P)` (GL26 identifies it with the
`D_qc` internal Hom by Lemma 2.11, as here).  `f^×` is `Duality.upperTimes`; `f` satisfies the
hypotheses of Stacks 0E55 (`IsQcqsHom`) and `X` is quasi-compact; the coherators of `X` and `Y`
(Stacks 0CR4) enter only through Lemmas 2.11 and 5.9.

## Inputs

AxiomMath theorems tagged elsewhere: `Spaces.Tag08F4Input`, `Spaces.Tag08F5Input`,
`Spaces.Tag08FAInput`, `Duality.Tag0E55Input`, `BaseChange.Tag08INInput`, `Tag0CR4Input`,
`Tag0A8AInput`, `LP26.Tag08FABoundInput`, `QuasiPerfect.QcohTruncLEInput` (0E56),
`LP26.PerfectQcohInput`, `QuasiPerfect.Tag09JBInput`, `Perfectness.PerfectTensorGEInput`,
`Properness.PerfectTensorPseudoCoherentInput`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.QuasiPerfect
  RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Stacks 08J9 -/

/-- **Stacks 08J9** on an algebraic space: `R𝓗om(A, R𝓗om(B, -)) ≅ R𝓗om(A ⊗^L B, -)`, by
uniqueness of right adjoints of `(- ⊗^L A) ⊗^L B ≅ - ⊗^L (A ⊗^L B)`. -/
def sheafHomTensorIso {X : AlgebraicSpaces B S hS} (A B' : D B S hS X) :
    (sheafHom X).obj (op B') ⋙ (sheafHom X).obj (op A) ≅
      (sheafHom X).obj (op (tensorObj A B')) :=
  conjugateIsoEquiv ((tensorSheafHomAdj A).comp (tensorSheafHomAdj B'))
    (tensorSheafHomAdj (tensorObj A B')) (tensorAssoc A B').symm

/-- **Stacks 08J9** at an object: `R𝓗om(A, R𝓗om(B, C)) ≅ R𝓗om(A ⊗^L B, C)`. -/
def sheafHomTensorIsoApp {X : AlgebraicSpaces B S hS} (A B' C : D B S hS X) :
    sheafHomObj A (sheafHomObj B' C) ≅ sheafHomObj (tensorObj A B') C :=
  (sheafHomTensorIso A B').app C

/-! ### Lemma 5.10 -/

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h0E55 : Tag0E55Input B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (h0A8A : Tag0A8AInput B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (htr : QcohTruncLEInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h09JB : Tag09JBInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)

include hGEt in
/-- A perfect object on a quasi-compact space is bounded below: `P ≅ P ⊗^L 𝒪` and `P ⊗^L -` shifts
lower bounds by a constant (`Perfectness.PerfectTensorGEInput`). -/
theorem exists_isGE_of_perf {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    {P : D B S hS X} (hP : Perf X P) : ∃ a : ℤ, P.IsGE a := by
  obtain ⟨c, hc⟩ := hGEt hXqc P hP
  have h0 : (unitD X).IsGE 0 := by
    unfold unitD
    exact inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsGE 0)
  have h : (tensorObj P (unitD X)).IsGE (0 + c) := hc (unitD X) 0 h0
  refine ⟨0 + c, (DerivedCategory.isGE_iff P (0 + c)).2 fun i hi => ?_⟩
  exact (DerivedCategory.isZero_of_isGE _ (0 + c) i hi (hX := h)).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso
      ((smallEtaleDerivedTensorProduct B S hS X).unitIso P).symm)

variable {hZ} in
include h08FAb htr hGEt in
/-- **`f^× P ∈ D^+_qc(Y)` for `P` perfect** (Stacks 0E56): `P` is bounded below
(`exists_isGE_of_perf`) and `f^×` shifts lower bounds by a constant
(`QuasiPerfect.upperTimes_isGE`), for `f` as in Stacks 0E55 with quasi-compact target. -/
theorem dplusQc_upperTimes_obj_of_perf {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom hZ f) (hXqc : IsQuasiCompactSpace B S hS X.1) (P : (Dqc X).FullSubcategory)
    (hP : Perf X P.obj) : DplusQc Y ((upperTimes h08FA h0E55 f hf).obj P).obj := by
  obtain ⟨N, hN⟩ := upperTimes_isGE h08FA h0E55 h08FAb htr f hf hXqc
  obtain ⟨a, ha⟩ := exists_isGE_of_perf hGEt hXqc hP
  exact ⟨⟨a - N, fun i hi => DerivedCategory.isZero_of_isGE _ (a - N) i hi (hX := hN P a ha)⟩,
    ((upperTimes h08FA h0E55 f hf).obj P).property⟩

variable {hZ} in
include h08F4 h08F5 h08IN h0CR4 h0A8A h08FAb htr hPq h09JB hGEt hpt in
/-- **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`): let `f : Y ⟶ X` be a
morphism of quasi-compact quasi-separated algebraic spaces (`IsQcqsHom hZ f`, `X`
quasi-compact) and `E` an `f`-quasi-perfect pseudo-coherent complex on `Y`.  Then
`R𝓗om(E, f^× P)` is `f`-quasi-perfect for every `P ∈ Perf(X)`. -/
theorem isQuasiPerfect_sheafHomObj_upperTimes_of_perf {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf
    : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : IsQuasiPerfect f E)
    (hpc : IsPseudoCoherent Y E) (P : (Dqc X).FullSubcategory) (hP : Perf X P.obj) :
    IsQuasiPerfect f (sheafHomObj E ((upperTimes h08FA h0E55 f hf).obj P).obj) := by
  set L := ((upperTimes h08FA h0E55 f hf).obj P).obj with hLdef
  -- `f^× P ∈ D^+_qc(Y)`
  have hLplus : DplusQc Y L :=
    dplusQc_upperTimes_obj_of_perf h08FA h0E55 h08FAb htr hGEt f hf hXqc P hP
  refine ⟨sheafHomObj_mem_Dqc_of_isPseudoCoherent h0A8A hpc hLplus, fun Q hQ => ?_⟩
  -- coherators of `X` and `Y`
  let adjX := coheratorAdj h0CR4 hZ X hXqc hf.tgtQs
  let adjY := coheratorAdj h0CR4 hZ Y hf.srcQc hf.srcQs
  -- `M = Q^∨ ⊗^L E ∈ D_qc(Y)`, pseudo-coherent, with `Rf_* M` perfect
  have hQd : Perf Y (dual Q) := perf_dual hQ
  let M : (Dqc Y).FullSubcategory := ⟨tensorObj (dual Q) E, h08F5 Y _ E (hPq Y _ hQd) hE.1⟩
  have hMpc : IsPseudoCoherent Y M.obj := hpt _ E hQd hpc
  have hK : Perf X ((push f).obj M.obj) :=
    RingedSite.IsPerfect.of_iso _ (hE.2 _ hQd)
      ((push f).mapIso (((tensorBraiding Y).app E).app (dual Q)))
  let K : (Dqc X).FullSubcategory := (pushQc h08FA f hf.qc hf.qs).obj M
  -- the chain of isomorphisms
  have e₁ : (push f).obj (tensorObj (sheafHomObj E L) Q) ≅
      (push f).obj (sheafHomObj M.obj L) :=
    (push f).mapIso (((sheafHomDualIsoTensorRight Q hQ).app _).symm ≪≫
      sheafHomTensorIsoApp (dual Q) E L)
  have e₂ : (Dqc Y).ι.obj ((qcHom adjY M).obj ((upperTimes h08FA h0E55 f hf).obj P)) ≅
      sheafHomObj M.obj L :=
    tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent h08F5 h0A8A adjY M
        (tensorQcRightQcHomAdj h08F5 adjY M) hMpc
      ((upperTimes h08FA h0E55 f hf).obj P) hLplus
  have e₃ := (Dqc X).ι.mapIso
    (pushQcQcHomUpperTimesIsoApp h08IN h08F4 h08F5 h08FA h0E55 f hf adjX adjY M P)
  have e₄ : (Dqc X).ι.obj ((qcHom adjX K).obj P) ≅ sheafHomObj K.obj P.obj :=
    tensorQcRightAdjointObjIsoSheafHomObjOfDqc h08F5 adjX K (tensorQcRightQcHomAdj h08F5 adjX K) P
      (sheafHomObj_mem_Dqc_of_perfect h0A8A hK P.property)
  have hfin : Perf X (sheafHomObj K.obj P.obj) :=
    RingedSite.IsPerfect.of_iso _ (perf_tensorObj h09JB hP (perf_dual hK))
      ((sheafHomIsoTensorDualRight K.obj hK).app P.obj).symm
  exact RingedSite.IsPerfect.of_iso _ hfin
    (e₄.symm ≪≫ e₃.symm ≪≫ (push f).mapIso e₂ ≪≫ e₁.symm)

end RelativeFM.Spaces.QuasiPerfectRest
