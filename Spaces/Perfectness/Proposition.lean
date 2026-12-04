/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Perfectness.Affine
import FourierMukai.Tags.Attribute

/-!
# GL26 Proposition 3.12 over algebraic spaces: what is proved

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §3
(`sec:perfectness`): **Definition 3.10** (`def:finite_flat_dimension`), finite flat dimension, and
**Proposition 3.12** (`prop:perfectness`), the pointwise characterization of perfectness.  Let
`X` be a quasi-compact quasi-separated algebraic space and `E ∈ D^b_qc(X)` pseudo-coherent.
GL26 states that the following are equivalent:

1. `E` is perfect;
2. `E` has finite flat dimension (`HasFiniteFlatDimension`);
3. `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` for every representative `i` of every point
   (`TensorPointBounded`);
4. `Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every point (`FibreBounded`);
5. (4) for *some* representative of every point (`FibreBoundedSome`);
6. (4) for every representative of every closed point (`FibreBoundedClosed`);
7. (4) for some representative of every closed point (`FibreBoundedSomeClosed`);
8. `R𝓗om(E, A) ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)` (`HomBounded`);
9. `R𝓗om(E, Ri_*𝒪_{Spec k}) ∈ D^b_qc(X)` for every representative `i` of every point
   (`HomPointBounded`).

(GL26's item labels are `prop:perfectness1`, …, `prop:perfectness4`, `prop:perfectness4_some`,
`prop:perfectness4_any_closed`, `prop:perfectness4_some_closed`, `prop:perfectness5`,
`prop:perfectness6`, in the order above.  The declaration names below keep an older numbering:
`4some`, `4closed`, `4someclosed`, `5`, `6` stand for (5), (6), (7), (8), (9).)

## What is proved here

* (1) ⇒ (2) ⇒ (3) ⇒ (4), (1) ⇒ (8) ⇒ (9) (`hasFiniteFlatDimension_of_perf`, `…_2_3`, `…_3_4`,
  `…_1_5`, `…_5_6`, following GL26's proof: Lemmas 3.1, 3.3 and the perfect-object bounds of
  AxiomMath);
* (4) ⇒ (5), (4) ⇒ (6), (5) ⇒ (7), (6) ⇒ (7) (the trivial directions; every point has a
  representative);
* Lemma 3.4 (`lem:45`) with its hypothesis made uniform in the point
  (`homBounded_of_fibreUniformlyBoundedBelow`);
* **(1) ⟺ (4u)**, where (4u) (`FibreUniformlyBoundedBelow`) is (4) with a lower bound for
  `Li^*E` that does not depend on the representative (`isPerfect_iff_fibreUniformlyBoundedBelow`).
  The converse direction is Stacks 068V on a quasi-compact space (`Tag068VInput`).

## Proved in `SpacesVerified`

(4) ⇒ (1) as stated (pointwise bounds that may depend on the point), hence also (3) ⇒ (1), Lemma
3.4 (`lem:45`) and (9) ⇒ (1) (Lemma 3.6, `lem:61`), are proved in `SpacesVerified/Perfectness.lean`
(`perf_of_fibreBounded`): the uniformity step is the quasi-compactness argument of
Stacks 068W carried to `X` through an affine étale chart, whose chart model is defined in modules
whose closure contains `MilnorPatching.Relative`, outside `Spaces`.  The closed-point variants,
through Lemma 3.9 and Remark 3.11 (`rmk:topological_fact_for_stacks`), are in
`SpacesVerified/Lemma39.lean`.

## Inputs

Those of `Spaces/Perfectness/Affine.lean`, and `LP26.PerfectQcohInput`, `Spaces.Tag08F5Input`,
`PerfectTensorGEInput`, `PerfectTensorLEInput`, `Tag068VInput`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Perfectness

open RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The conditions -/

section Conditions

variable (X : AlgebraicSpaces B S hS) (E : D B S hS X)

/-- **Definition 3.10** (`def:finite_flat_dimension`): an object `E ∈ D_qc(X)` has
**finite flat dimension** if `E ⊗^L A ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`. -/
@[paper GL26 "def:finite_flat_dimension"]
def HasFiniteFlatDimension : Prop :=
  Dqc X E ∧ ∀ A : D B S hS X, Dbqc X A → Dbqc X (tensorObj E A)

/-- Condition (3) of Proposition 3.12 (`prop:perfectness3`): `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`
for every representative `i : Spec k ⟶ X` of every point. -/
def TensorPointBounded : Prop :=
  ∀ x : Representative X, Dbqc X (tensorObj E ((push x.hom).obj (unitD x.space)))

/-- Condition (4) of Proposition 3.12 (`prop:perfectness4`): `Li^*E ∈ D^b_qc(Spec k)` for every
representative `i : Spec k ⟶ X` of every point. -/
def FibreBounded : Prop :=
  ∀ x : Representative X, Dbqc x.space ((pull x.hom).obj E)

/-- Condition `prop:perfectness4_some` of Proposition 3.12: every point `p ∈ |X|` has a
representative `i` with `Li^*E ∈ D^b_qc(Spec k)`. -/
def FibreBoundedSome : Prop :=
  ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧ Dbqc x.space ((pull x.hom).obj E)

/-- Condition `prop:perfectness4_any_closed` of Proposition 3.12: `Li^*E ∈ D^b_qc(Spec k)` for
every representative `i` of every closed point. -/
def FibreBoundedClosed : Prop :=
  ∀ x : Representative X, IsClosedPt x.point → Dbqc x.space ((pull x.hom).obj E)

/-- Condition `prop:perfectness4_some_closed` of Proposition 3.12: every closed point has a
representative `i` with `Li^*E ∈ D^b_qc(Spec k)`. -/
def FibreBoundedSomeClosed : Prop :=
  ∀ p : Pts X, IsClosedPt p →
    ∃ x : Representative X, x.Represents p ∧ Dbqc x.space ((pull x.hom).obj E)

/-- Condition (5) of Proposition 3.12 (`prop:perfectness5`): `R𝓗om(E, A) ∈ D^b_qc(X)` for every
`A ∈ D^b_qc(X)`.  `R𝓗om` is the internal Hom of `D(𝒪_X)` (`sheafHomObj`); for `E` pseudo-coherent
and `A ∈ D^+_qc(X)` it agrees with GL26's internal Hom of `D_qc(X)` (GL26 Lemma 2.11,
`lem:internal_hom`: `tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`). -/
def HomBounded : Prop :=
  ∀ A : D B S hS X, Dbqc X A → Dbqc X (sheafHomObj E A)

/-- Condition (6) of Proposition 3.12 (`prop:perfectness6`): `R𝓗om(E, Ri_*𝒪_{Spec k}) ∈
D^b_qc(X)` for every representative `i` of every point. -/
def HomPointBounded : Prop :=
  ∀ x : Representative X, Dbqc X (sheafHomObj E ((push x.hom).obj (unitD x.space)))

/-- Condition (4) with a **uniform** lower bound: there is `a` with `Li^*E ∈ D^{≥ a}` for every
representative `i` of every point.  Not one of GL26's conditions; it is the form in which
Stacks 068V applies (`isPerfect_iff_fibreUniformlyBoundedBelow`). -/
def FibreUniformlyBoundedBelow : Prop :=
  ∃ a : ℤ, ∀ x : Representative X, ((pull x.hom).obj E).IsGE a

end Conditions

/-! ### The implications -/

section Implications

variable {X : AlgebraicSpaces B S hS} {E : D B S hS X}

/-- Every point of `|X|` has a representative. -/
theorem exists_represents (p : Pts X) : ∃ x : Representative X, x.Represents p :=
  Quot.exists_rep p

/-- **Proposition 3.12, (1) ⇒ (2)** (`prop:perfectness1` ⇒ `prop:perfectness2`): on a
quasi-compact algebraic space a perfect object has finite flat dimension.  GL26 argues on an
étale presentation; here the two bounds are AxiomMath's uniform bounds for `P ⊗^L -`, `P`
perfect. -/
theorem hasFiniteFlatDimension_of_perf (hPq : LP26.PerfectQcohInput B S hS) (h08F5 : Tag08F5Input B
    S hS)
    (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Perf X E) : HasFiniteFlatDimension X E := by
  have hEq : Dqc X E := hPq X E hE
  refine ⟨hEq, fun A hA => ?_⟩
  obtain ⟨⟨a, b, ha, hb⟩, hAq⟩ := (dbqc_iff A).1 hA
  obtain ⟨c, hc⟩ := hGEt hXqc E hE
  obtain ⟨m, hm⟩ := hLEt hXqc E hE A b hb
  exact (dbqc_iff _).2 ⟨⟨a + c, m, hc A a ha, hm⟩, h08F5 X E A hEq hAq⟩

/-- **Proposition 3.12, (2) ⇒ (3)** (`prop:perfectness2` ⇒ `prop:perfectness3`), by Lemma 3.1:
`Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`. -/
theorem tensorPointBounded_of_hasFiniteFlatDimension (h08FA : Tag08FAInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (h : HasFiniteFlatDimension X E) :
    TensorPointBounded X E := fun x =>
  h.2 _ (dbqc_push_representative_unitD h08FA hLE hGE hO hZ hXqs x)

/-- **Proposition 3.12, (3) ⇒ (4)** (`prop:perfectness3` ⇒ `prop:perfectness4`), by
Lemma 3.3. -/
theorem fibreBounded_of_tensorPointBounded (h08F4 : Tag08F4Input B S hS)
    (h08IN : BaseChange.Tag08INInput B S hS)
    (hcons : Conservative.AffinePushforwardConservativeInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hE : Dqc X E)
    (h : TensorPointBounded X E) : FibreBounded X E := fun x =>
  dbqc_pull_representative_of_dbqc_tensorObj_push h08F4 h08IN hcons hLE hGE hO hZ hXqs x hE (h x)

/-- **Proposition 3.12, (4) ⇒ (4')** (`prop:perfectness4` ⇒ `prop:perfectness4_some`). -/
theorem fibreBoundedSome_of_fibreBounded (h : FibreBounded X E) : FibreBoundedSome X E := fun p =>
  let ⟨x, hx⟩ := exists_represents p
  ⟨x, hx, h x⟩

/-- **Proposition 3.12, (4) ⇒ (4'')** (`prop:perfectness4` ⇒ `prop:perfectness4_any_closed`). -/
theorem fibreBoundedClosed_of_fibreBounded (h : FibreBounded X E) : FibreBoundedClosed X E :=
  fun x _ => h x

/-- **Proposition 3.12, (4') ⇒ (4''')** (`prop:perfectness4_some` ⇒
`prop:perfectness4_some_closed`). -/
theorem fibreBoundedSomeClosed_of_fibreBoundedSome (h : FibreBoundedSome X E) :
    FibreBoundedSomeClosed X E := fun p _ => h p

/-- **Proposition 3.12, (4'') ⇒ (4''')** (`prop:perfectness4_any_closed` ⇒
`prop:perfectness4_some_closed`). -/
theorem fibreBoundedSomeClosed_of_fibreBoundedClosed (h : FibreBoundedClosed X E) :
    FibreBoundedSomeClosed X E := fun p hp =>
  let ⟨x, hx⟩ := exists_represents p
  ⟨x, hx, h x (hx ▸ hp)⟩

/-- **Proposition 3.12, (1) ⇒ (5)** (`prop:perfectness1` ⇒ `prop:perfectness5`): for `E`
perfect, `R𝓗om(E, A) ≅ E^∨ ⊗^L A` (Stacks 08JJ) with `E^∨` perfect, and (1) ⇒ (2) for `E^∨`.
(This is the second paragraph of GL26's proof of Lemma 3.4, `lem:45`.) -/
theorem homBounded_of_perf (hPq : LP26.PerfectQcohInput B S hS) (h08F5 : Tag08F5Input B S hS)
    (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Perf X E) : HomBounded X E := fun A hA =>
  dbqc_of_iso ((sheafHomIsoTensorDualLeft E hE).app A).symm
    ((hasFiniteFlatDimension_of_perf hPq h08F5 hGEt hLEt hXqc (perf_dual hE)).2 A hA)

/-- **Proposition 3.12, (5) ⇒ (6)** (`prop:perfectness5` ⇒ `prop:perfectness6`), by Lemma 3.1. -/
theorem homPointBounded_of_homBounded (h08FA : Tag08FAInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (h : HomBounded X E) :
    HomPointBounded X E := fun x =>
  h _ (dbqc_push_representative_unitD h08FA hLE hGE hO hZ hXqs x)

/-- **A perfect object has uniformly bounded derived fibres**: on a quasi-compact
quasi-separated `X`, a perfect `E` has a lower bound for `Li^*E` independent of the
representative `i` (the uniform bound `c` of `P ⊗^L -`, the projection formula, and the
reflection of lower bounds by `Ri_*`). -/
theorem fibreUniformlyBoundedBelow_of_perf (hPq : LP26.PerfectQcohInput B S hS)
    (h08F4 : Tag08F4Input B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
    (hcons : Conservative.AffinePushforwardConservativeInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (hGEt : PerfectTensorGEInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hE : Perf X E) :
    FibreUniformlyBoundedBelow X E := by
  have hEq : Dqc X E := hPq X E hE
  obtain ⟨c, hc⟩ := hGEt hXqc E hE
  refine ⟨0 + c, fun x => ?_⟩
  have h0 : ((push x.hom).obj (unitD x.space)).IsGE 0 := isGE_push hGE x.hom _ 0 inferInstance
  have h1 : (tensorObj E ((push x.hom).obj (unitD x.space))).IsGE (0 + c) := hc _ 0 h0
  have h2 : ((push x.hom).obj ((pull x.hom).obj E)).IsGE (0 + c) :=
    DerivedCategory.TStructure.t.isGE_of_iso (projectionIso h08IN hO hZ hXqs x E hEq) (0 + c)
  exact isGE_of_isGE_push hcons hLE hGE x.hom (isAffineHom_representative hZ hXqs x)
    (h08F4 x.hom E hEq) (0 + c) h2

/-- **Stacks 068V on `X` in terms of representatives**: a pseudo-coherent `E ∈ D^b_qc(X)` on a
quasi-compact `X` whose derived fibres `Li^*E` are bounded below uniformly in the
representative `i` is perfect.  The upper bound is automatic (`E ∈ D^{≤ b}` gives
`Li^*E ∈ D^{≤ b}`, `Lf^*` being right t-exact). -/
theorem perf_of_fibreUniformlyBoundedBelow (h068V : Tag068VInput B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Dbqc X E) (hpc : IsPseudoCoherent X E)
    (h : FibreUniformlyBoundedBelow X E) : Perf X E := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨⟨-, b, -, hb⟩, -⟩ := (dbqc_iff E).1 hE
  refine h068V X hXqc E hpc a b fun p i hi => ?_
  rcases hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE _ a i hi (hX := ha p)
  · exact DerivedCategory.isZero_of_isLE _ b i hi
      (hX := isLE_smallEtaleDerivedModulePullback_obj (Representative.hom p) E b hb)

/-- **Proposition 3.12, (1) ⟺ (4u)**: for `X` quasi-compact and quasi-separated and
`E ∈ D^b_qc(X)` pseudo-coherent, `E` is perfect iff the derived fibres `Li^*E` at all
representatives of all points are bounded below by a common bound.  This is GL26's (1) ⟺ (4)
with the bound in (4) taken uniform in the point; that the pointwise bounds of GL26's (4) can be
made uniform is the open step (module docstring). -/
theorem isPerfect_iff_fibreUniformlyBoundedBelow (hPq : LP26.PerfectQcohInput B S hS)
    (h08F4 : Tag08F4Input B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
    (hcons : Conservative.AffinePushforwardConservativeInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (hGEt : PerfectTensorGEInput B S hS)
    (h068V : Tag068VInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hE : Dbqc X E) (hpc : IsPseudoCoherent X E) :
    Perf X E ↔ FibreUniformlyBoundedBelow X E :=
  ⟨fibreUniformlyBoundedBelow_of_perf hPq h08F4 h08IN hcons hLE hGE hO hGEt hZ hXqc hXqs,
    perf_of_fibreUniformlyBoundedBelow h068V hXqc hE hpc⟩

/-- **Lemma 3.4** (`lem:45`) **with a uniform bound**: on a quasi-compact `X`, a pseudo-coherent
`E ∈ D^b_qc(X)` whose derived fibres `Li^*E` are bounded below uniformly in the representative
`i` satisfies `R𝓗om(E, A) ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`.  **Weaker than GL26's
Lemma 3.4**, whose hypothesis is only `Li^*E ∈ D^b_qc(Spec k)` for each `i` (bounds depending on
`i`); the gap is the uniformity step of the module docstring.  The proof goes through perfectness,
as GL26's does, with Stacks 068V (uniform bound) in place of 068W. -/
theorem homBounded_of_fibreUniformlyBoundedBelow (h068V : Tag068VInput B S hS)
    (hPq : LP26.PerfectQcohInput B S hS) (h08F5 : Tag08F5Input B S hS)
    (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Dbqc X E) (hpc : IsPseudoCoherent X E)
    (h : FibreUniformlyBoundedBelow X E) : HomBounded X E :=
  homBounded_of_perf hPq h08F5 hGEt hLEt hXqc
    (perf_of_fibreUniformlyBoundedBelow h068V hXqc hE hpc h)

end Implications

end RelativeFM.Spaces.Perfectness
