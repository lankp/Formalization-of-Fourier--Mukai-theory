/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.Conservative
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.PerfectFibres
import SpacesVerified.QuasiPerfect
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardQuasicoherentCohomology
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardUpperBound
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.SingleDegreeFreeFieldPoints

/-!
# Perfectness over algebraic spaces, unconditional: GL26 Lemmas 3.1, 3.3 and Proposition 3.12

Guisado Villalgordo–Lank (GL26), §3 (`sec:perfectness`).  The five tagged inputs of
`Spaces/Perfectness/Inputs.lean` are proved here by the AxiomMath/Stacks declarations they name
(commit `f56a316`).

Then, with every input proved (the others from `SpacesVerified/Discharge.lean`,
`BaseChange.lean`, `Conservative.lean`, `LP26Inputs.lean`, `QuasiPerfect.lean`): **Lemma 3.1**
(`lem:23`), **Lemma 3.3** (`lem:34`), the proved implications of **Proposition 3.12**
(`prop:perfectness`): (1) ⇒ (2) ⇒ (3) ⇒ (4), (1) ⇒ (8) ⇒ (9) in GL26's numbering, and
(1) ⟺ (4u) (`isPerfect_iff_fibreUniformlyBoundedBelow_unconditional`), and Lemma 3.4 for a
uniform bound.

Then, by Stacks 068W on `X` (`SpacesVerified/PerfectFibres.lean`), Proposition 3.12 **(4) ⇒ (1)**
as stated (pointwise bounds), hence **(1) ⟺ (4)** and **(3) ⇒ (1)**, and **Lemma 3.4**
(`lem:45`) as stated.

## Main results

* `affinePushforwardLE`, `pushforwardGE`, `tag068V`, `perfectTensorGE`, `perfectTensorLE`: the
  five inputs, proved (list below).
* `dbqc_push_representative_unconditional` (and `dbqc_push_representative_unitD_unconditional`
  at `𝒪_{Spec k}`): **Lemma 3.1**.
* `dbqc_pull_representative_of_dbqc_tensorObj_push_unconditional`: **Lemma 3.3**.
* `hasFiniteFlatDimension_of_perf_unconditional`,
  `tensorPointBounded_of_hasFiniteFlatDimension_unconditional`,
  `fibreBounded_of_tensorPointBounded_unconditional`: Proposition 3.12, (1) ⇒ (2) ⇒ (3) ⇒ (4).
* `homBounded_of_perf_unconditional`, `homPointBounded_of_homBounded_unconditional`:
  Proposition 3.12, (1) ⇒ (8) ⇒ (9).
* `isPerfect_iff_fibreUniformlyBoundedBelow_unconditional`: Proposition 3.12, (1) ⟺ (4u).
* `homBounded_of_fibreUniformlyBoundedBelow_unconditional`: Lemma 3.4 for a uniform bound.
* `perf_of_fibreBounded`: Proposition 3.12, (4) ⇒ (1), as stated (also its "Moreover" clause,
  for `X` quasi-compact).
* `perf_iff_fibreBounded`, `perf_of_tensorPointBounded`: Proposition 3.12, (1) ⟺ (4) and
  (3) ⇒ (1).
* `homBounded_of_fibreBounded`: **Lemma 3.4** as stated (and
  `homBounded_of_fibreBounded_unconditional`, without quasi-separatedness).

## Implementation notes

The inputs and the AxiomMath/Stacks declarations (in `AlgebraicGeometry.Space.`) that prove them:

* `AffinePushforwardLEInput` (Stacks 08D5 (2), 073H):
  `isLE_derivedModulePushforward_obj_of_isAffineHom`;
* `PushforwardGEInput`: `isGE_obj_of_isRightDerivedFunctor_modulePushforward`;
* `Tag068VInput` (Stacks 068V):
  `isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology`;
* `PerfectTensorGEInput`: `exists_isGE_smallEtaleDerivedTensor_of_isPerfect`;
* `PerfectTensorLEInput`: `exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE`.

The statements are those of `Spaces/Perfectness/` with the inputs filled in.

## References

* GL26 §3; Stacks Project, Tags 068V, 068W, 073H, 08D5.

## Tags

perfect complex, derived fibre, finite flat dimension, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `Spaces/Perfectness/Inputs.lean` -/

/-- **Stacks 08D5 (2)** for an affine morphism, proved. -/
theorem affinePushforwardLE : Perfectness.AffinePushforwardLEInput B S hS := by
  intro X Y f hf Rf α _ E hcoh b hE
  exact AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom B S hS f hf Rf α
    E hcoh b hE

/-- `Rf_*` is left t-exact, proved. -/
theorem pushforwardGE : Perfectness.PushforwardGEInput B S hS := by
  intro X Y f Rf α _ E a hE
  exact AlgebraicGeometry.Space.isGE_obj_of_isRightDerivedFunctor_modulePushforward B S hS f Rf α
    E a hE

/-- **Stacks 068V** on a quasi-compact space, proved. -/
theorem tag068V : Perfectness.Tag068VInput B S hS := by
  intro Y hqc E hE a b h
  exact isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology Y hqc E hE a b
    h

/-- A perfect object shifts lower bounds under `⊗^L` by a constant, proved. -/
theorem perfectTensorGE : Perfectness.PerfectTensorGEInput B S hS := by
  intro X hX P hP
  exact AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect hX P hP

/-- `⊗^L` with a perfect object preserves bounded-above objects, proved. -/
theorem perfectTensorLE : Perfectness.PerfectTensorLEInput B S hS := by
  intro X hX P hP E a hE
  exact AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE hX P hP
    E a hE

variable {B S hS} {X : AlgebraicSpaces B S hS} {E : D B S hS X}

/-! ### Lemmas 3.1 and 3.3 -/

/-- **Lemma 3.1** (`lem:23`), unconditional: for `X` quasi-separated
and a representative `x : Spec k ⟶ X` of a point, `Rx_*` carries `D^b_qc(Spec k)` into
`D^b_qc(X)` (`Spaces.Perfectness.dbqc_push_representative` with 08FA, 08D5 (2) and the left
t-exactness proved). -/
@[paper GL26 "lem:23"]
theorem dbqc_push_representative_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (x : Representative X)
    {F : D B S hS x.space} (hF : Dbqc x.space F) : Dbqc X ((push x.hom).obj F) :=
  Perfectness.dbqc_push_representative (tag08FA B S hS) (affinePushforwardLE B S hS) (pushforwardGE
      B S hS) hZ
    hXqs x hF

/-- **Lemma 3.1** (`lem:23`) at `𝒪_{Spec k}`, unconditional. -/
theorem dbqc_push_representative_unitD_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (x : Representative X) :
    Dbqc X ((push x.hom).obj (BoxGeneration.unitD x.space)) :=
  Perfectness.dbqc_push_representative_unitD (tag08FA B S hS) (affinePushforwardLE B S hS)
    (pushforwardGE B S hS) (structureSheafQcoh B S hS) hZ hXqs x

/-- **Lemma 3.3** (`lem:34`), unconditional: for `E ∈ D_qc(X)` and a
representative `x : Spec k ⟶ X`, if `E ⊗^L Rx_*𝒪_{Spec k} ∈ D^b_qc(X)` then `Lx^*E ∈ D^b_qc(Spec k)`
(`Spaces.Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push` with its inputs proved). -/
@[paper GL26 "lem:34"]
theorem dbqc_pull_representative_of_dbqc_tensorObj_push_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (x : Representative X)
    (hE : Spaces.Dqc X E)
    (h : Dbqc X (tensorObj E ((push x.hom).obj (BoxGeneration.unitD x.space)))) :
    Dbqc x.space ((pull x.hom).obj E) :=
  Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push (tag08F4 B S hS) (tag08IN B S hS)
      (affinePushforwardConservative B S hS)
    (affinePushforwardLE B S hS) (pushforwardGE B S hS) (structureSheafQcoh B S hS) hZ hXqs x hE h

/-! ### Proposition 3.12 -/

/-- **Proposition 3.12**, (1) ⇒ (2) (`prop:perfectness1` ⇒ `prop:perfectness2`), unconditional:
a perfect object on a quasi-compact space has finite flat dimension. -/
theorem hasFiniteFlatDimension_of_perf_unconditional (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hE : Spaces.Perf X E) : HasFiniteFlatDimension X E :=
  Perfectness.hasFiniteFlatDimension_of_perf (perfectQcoh B S hS) (tag08F5 B S hS) (perfectTensorGE
      B S hS)
    (perfectTensorLE B S hS) hXqc hE

/-- **Proposition 3.12**, (2) ⇒ (3) (`prop:perfectness2` ⇒ `prop:perfectness3`), unconditional. -/
theorem tensorPointBounded_of_hasFiniteFlatDimension_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (h : HasFiniteFlatDimension X E) :
    TensorPointBounded X E :=
  Perfectness.tensorPointBounded_of_hasFiniteFlatDimension (tag08FA B S hS) (affinePushforwardLE B S
      hS)
    (pushforwardGE B S hS) (structureSheafQcoh B S hS) hZ hXqs h

/-- **Proposition 3.12**, (3) ⇒ (4) (`prop:perfectness3` ⇒ `prop:perfectness4`), unconditional. -/
theorem fibreBounded_of_tensorPointBounded_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hE : Spaces.Dqc X E)
    (h : TensorPointBounded X E) : FibreBounded X E :=
  Perfectness.fibreBounded_of_tensorPointBounded (tag08F4 B S hS) (tag08IN B S hS)
    (affinePushforwardConservative B S hS) (affinePushforwardLE B S hS) (pushforwardGE B S hS)
    (structureSheafQcoh B S hS) hZ hXqs hE h

/-- **Proposition 3.12**, (1) ⇒ (8) (`prop:perfectness1` ⇒ `prop:perfectness5`), unconditional:
for `E` perfect, `R𝓗om(E, A) ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`. -/
theorem homBounded_of_perf_unconditional (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hE : Spaces.Perf X E) : HomBounded X E :=
  Perfectness.homBounded_of_perf (perfectQcoh B S hS) (tag08F5 B S hS) (perfectTensorGE B S hS)
    (perfectTensorLE B S hS) hXqc hE

/-- **Proposition 3.12**, (8) ⇒ (9) (`prop:perfectness5` ⇒ `prop:perfectness6`), unconditional. -/
theorem homPointBounded_of_homBounded_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (h : HomBounded X E) :
    HomPointBounded X E :=
  Perfectness.homPointBounded_of_homBounded (tag08FA B S hS) (affinePushforwardLE B S hS)
    (pushforwardGE B S hS) (structureSheafQcoh B S hS) hZ hXqs h

/-- **Proposition 3.12** (`prop:perfectness`), (1) ⟺ (4u), unconditional: for `X` quasi-compact
quasi-separated and `E ∈ D^b_qc(X)` pseudo-coherent, `E` is perfect iff the derived fibres `Lx^*E`
at all representatives are bounded, with a lower bound independent of the point
(`Spaces.Perfectness.isPerfect_iff_fibreUniformlyBoundedBelow` with its inputs proved, 068V
among them). -/
theorem isPerfect_iff_fibreUniformlyBoundedBelow_unconditional
    (hZ : B.Contains (⊤_ Scheme.{u})) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hE : Dbqc X E)
    (hpc : IsPseudoCoherent X E) : Spaces.Perf X E ↔ FibreUniformlyBoundedBelow X E :=
  Perfectness.isPerfect_iff_fibreUniformlyBoundedBelow (perfectQcoh B S hS) (tag08F4 B S hS)
    (tag08IN B S hS) (affinePushforwardConservative B S hS) (affinePushforwardLE B S hS)
    (pushforwardGE B S hS) (structureSheafQcoh B S hS) (perfectTensorGE B S hS) (tag068V B S hS)
    hZ hXqc hXqs hE hpc

/-- **Lemma 3.4** (`lem:45`) for a uniform lower bound on the derived fibres, unconditional
(`Spaces.Perfectness.homBounded_of_fibreUniformlyBoundedBelow` with its inputs proved). -/
theorem homBounded_of_fibreUniformlyBoundedBelow_unconditional
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Dbqc X E) (hpc : IsPseudoCoherent X E)
    (h : FibreUniformlyBoundedBelow X E) : HomBounded X E :=
  Perfectness.homBounded_of_fibreUniformlyBoundedBelow (tag068V B S hS) (perfectQcoh B S hS)
    (tag08F5 B S hS) (perfectTensorGE B S hS) (perfectTensorLE B S hS) hXqc hE hpc h

/-! ### Proposition 3.12, (4) ⇒ (1), and Lemma 3.4 as stated -/

/-- **Proposition 3.12** (`prop:perfectness`), (4) ⇒ (1) (`prop:perfectness4` ⇒
`prop:perfectness1`), unconditional, as stated: on a quasi-compact `X`, a pseudo-coherent
`E ∈ D^b_qc(X)` with `Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every point is
perfect.  The bounds may depend on `i`; the proof is Stacks 068W on `X`
(`isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint`,
`SpacesVerified/PerfectFibres.lean`).  This is also the "Moreover" clause of Proposition 3.12,
for `X` quasi-compact only. -/
@[paper GL26 "prop:perfectness" "(moreover)"]
theorem perf_of_fibreBounded (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hE : Dbqc X E) (hpc : IsPseudoCoherent X E) (h : FibreBounded X E) : Spaces.Perf X E := by
  obtain ⟨⟨a, -, ha, -⟩, -⟩ := (dbqc_iff E).1 hE
  refine isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint X hXqc E hpc a ha
    fun p => ?_
  obtain ⟨⟨c, -, hc, -⟩, -⟩ := (dbqc_iff _).1 (h p)
  exact ⟨c, fun i hi => DerivedCategory.isZero_of_isGE _ c i hi (hX := hc)⟩

/-- **Proposition 3.12, (1) ⟺ (4)** (`prop:perfectness1` ⟺ `prop:perfectness4`), unconditional,
as stated: for `X` quasi-compact and quasi-separated and `E ∈ D^b_qc(X)` pseudo-coherent, `E` is
perfect iff `Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every point. -/
theorem perf_iff_fibreBounded (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hE : Dbqc X E) (hpc : IsPseudoCoherent X E) : Spaces.Perf X E ↔ FibreBounded X E :=
  ⟨fun hP => fibreBounded_of_tensorPointBounded_unconditional hZ hXqs ((dbqc_iff E).1 hE).2
      (tensorPointBounded_of_hasFiniteFlatDimension_unconditional hZ hXqs
          (hasFiniteFlatDimension_of_perf_unconditional hXqc hP)),
    perf_of_fibreBounded hXqc hE hpc⟩

/-- **Proposition 3.12, (3) ⇒ (1)** (`prop:perfectness3` ⇒ `prop:perfectness1`), unconditional,
as stated: for `X` quasi-compact and quasi-separated and `E ∈ D^b_qc(X)` pseudo-coherent with
`E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` for every representative `i` of every point, `E` is perfect
((3) ⇒ (4) by Lemma 3.3, then (4) ⇒ (1)).  This is the step GL26 Lemma 5.7 uses. -/
theorem perf_of_tensorPointBounded (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hE : Dbqc X E) (hpc : IsPseudoCoherent X E) (h : TensorPointBounded X E) :
    Spaces.Perf X E :=
  perf_of_fibreBounded hXqc hE hpc
    (fibreBounded_of_tensorPointBounded_unconditional hZ hXqs ((dbqc_iff E).1 hE).2 h)

/-- **Lemma 3.4** (`lem:45`), unconditional, as stated: on a quasi-compact quasi-separated `X`, a
pseudo-coherent `E ∈ D^b_qc(X)` with `Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every
point satisfies `R𝓗om(E, A) ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`.  The proof is GL26's: `E` is
perfect (Proposition 3.12, `prop:perfectness`, (4) ⇒ (1), by Stacks 068W), then (1) ⇒ (8).

More general than the manuscript: `X` is not assumed quasi-separated; the statement as printed
is `homBounded_of_fibreBounded`. -/
@[paper GL26 "lem:45" "without quasi-separatedness"]
theorem homBounded_of_fibreBounded_unconditional (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Dbqc
    X E)
    (hpc : IsPseudoCoherent X E) (h : FibreBounded X E) : HomBounded X E :=
  homBounded_of_perf_unconditional hXqc (perf_of_fibreBounded hXqc hE hpc h)

/-- **Lemma 3.4** (`lem:45`), unconditional, as stated: on a quasi-compact quasi-separated `X`, a
pseudo-coherent `E ∈ D^b_qc(X)` with `Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every
point satisfies `R𝓗om(E, A) ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`.  A corollary of
`homBounded_of_fibreBounded_unconditional`, which does not need `X` quasi-separated. -/
@[paper GL26 "lem:45"]
theorem homBounded_of_fibreBounded (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqc : IsQuasiCompactSpace B S hS X.1) (_hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hE : Dbqc X E) (hpc : IsPseudoCoherent X E) (h : FibreBounded X E) : HomBounded X E :=
  homBounded_of_fibreBounded_unconditional hXqc hE hpc h

end RelativeFM.SpacesVerified
