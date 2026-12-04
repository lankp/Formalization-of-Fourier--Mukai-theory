/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Properness.Inputs
import Spaces.RelPerfect.Bounded

/-!
# GL26 Lemma 5.7 (`lem:f_perf_implies_perf_preserved`) over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`), **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`): for a proper
morphism `f : Y ⟶ X` of Noetherian algebraic spaces and a pseudo-coherent `E ∈ D_qc(Y)`, if `E`
is `f`-perfect then `E` is `f`-quasi-perfect.

## What is proved

* `isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded`: Lemma 5.7 **from GL26
  Proposition 3.12, (3) ⇒ (1)** (`prop:perfectness`), taken as the hypothesis
  `PerfOfTensorPointBoundedStatement` (the paper's implication, for a quasi-compact quasi-separated
  `X` and a pseudo-coherent `E ∈ D^b_qc(X)`).  That implication is open in `Spaces`
  (`Spaces/Perfectness/Proposition.lean`, "What is not proved here"); it is proved unconditionally
  in `SpacesVerified` (`SpacesVerified.perf_of_tensorPointBounded`, whose statement this
  `Prop` is), so the `SpacesVerified` form of Lemma 5.7 is `isQuasiPerfect_of_isRelativelyPerfect`
  applied to it and to the discharged inputs.
* `IsQuasiPerfectOfIsRelativelyPerfectStatement`: the paper's statement, as a `Prop`;
  `isQuasiPerfect_of_isRelativelyPerfect` derives it from `PerfOfTensorPointBoundedStatement` and
  the tagged inputs.
* The tools: pseudo-coherence is invariant under isomorphism (`isPseudoCoherent_of_iso`); on a
  Noetherian space `D^b_qc ∩ pseudo-coherent = D^b_Coh` (`DbCohC`,
  `derivedCategoryBBounded_isCoherent_iff`, Stacks 08IK); `Rf_*` of a bounded pseudo-coherent object
  along a proper morphism of Noetherian spaces is bounded and pseudo-coherent
  (`dbCoh_push_of_isProper`, Stacks 08GK).

## The proof (GL26's)

Let `P ∈ Perf(Y)` and `M = E ⊗^L P`.

1. `E ∈ D^b_qc(Y)` (Remark 4.2 (1), `E` is `f`-perfect), so `M ∈ D^b_qc(Y)` (Proposition 3.12,
   (1) ⇒ (2), for `P`), and `M` is pseudo-coherent (Stacks 09J9 (2)).
2. `f` is proper and `X` Noetherian: `Rf_*M` is bounded with coherent cohomology (Stacks 08GK; the
   cohomology sheaves of `M` are coherent (08IK), hence of finite type, hence have support proper
   over `X`), so `Rf_*M ∈ D^b_qc(X)` and pseudo-coherent (08IK).
3. For every representative `i : Spec k ⟶ X` of a point, with `A = Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`
   (Lemma 3.1): the projection formula (Stacks 08IN) gives
   `Rf_*M ⊗^L A ≅ Rf_*(M ⊗^L Lf^*A)`, and `M ⊗^L Lf^*A ≅ P ⊗^L (E ⊗^L Lf^*A)` is bounded (`E` is
   `f`-perfect; Proposition 3.12, (1) ⇒ (2), for `P`), so `Rf_*M ⊗^L A ∈ D^b_qc(X)` by Lemma 4.3.
   This is condition (3) of Proposition 3.12 for `Rf_*M`.
4. Proposition 3.12, (3) ⇒ (1): `Rf_*M` is perfect.

GL26 says "`D^b_coh`" in step 1–2 and "freely appeal to Lemma 4.3"; the Lean proof makes each
step explicit.  The order `E ⊗^L P` of GL26's Definition 5.1 is kept.

## Hypotheses

* The statement is GL26's, with GL26's hypotheses: `f` proper (`IsProperHom`), `X`, `Y` Noetherian
  (`IsNoetherianSpace`, Stacks 03EA), `E` pseudo-coherent; `IsRelativelyPerfect` and
  `IsQuasiPerfect` include `E ∈ D_qc(Y)`.
* It is **conditional on Proposition 3.12, (3) ⇒ (1)** (`PerfOfTensorPointBoundedStatement`),
  exactly the result GL26 invokes, proved in `SpacesVerified`
  (`perf_of_tensorPointBounded`), which gives Lemma 5.7 as printed
  (`isQuasiPerfect_of_isRelativelyPerfect_unconditional`).

## Assumptions

`PerfOfTensorPointBoundedStatement` (open; see above), and tagged AxiomMath inputs only:
`Tag08IKInput`, `Tag08GKInput`, `ProperFiniteTypeSupportInput`, `CoherentFiniteTypeInput`,
`PerfectTensorPseudoCoherentInput` (`Spaces/Properness/Inputs.lean`); `Tag08FAInput`,
`Tag08F5Input`, `LP26.Tag08FABoundInput`, `LP26.PerfectQcohInput`, `BaseChange.Tag08INInput`,
`QuasiPerfect.StructureSheafQcohInput`, and `Perfectness.AffinePushforwardLEInput`,
`Perfectness.PushforwardGEInput`, `Perfectness.PerfectTensorGEInput`,
`Perfectness.PerfectTensorLEInput` (Lemma 3.1 and Proposition 3.12 (1) ⇒ (2)).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DerivedCategoryB

namespace RelativeFM.Spaces.Properness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness
open RelativeFM.Spaces.RelPerfect RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Pseudo-coherence and `D^b_Coh` -/

/-- Pseudo-coherence (Stacks 08FT) is invariant under isomorphism in `D(𝒪_X)` (the proof of
AxiomMath's `RingedSite.isPseudoCoherentObject_isClosedUnderIsomorphisms`, whose module is outside
the import list). -/
theorem isPseudoCoherent_of_iso {X : AlgebraicSpaces B S hS} {E F : D B S hS X} (e : E ≅ F)
    (h : IsPseudoCoherent X E) : IsPseudoCoherent X F := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := h
  exact ⟨K, hK, ⟨@Iso.trans (D B S hS X) _ _ _ _ eK e⟩⟩

/-- **`D^b_Coh(X)`** in AxiomMath's sense: bounded objects of `D(𝒪_X)` all of whose cohomology
sheaves are coherent (`derivedCategoryBBounded` of AxiomMath's `isCoherent`, Stacks 07UA).  On a
Noetherian space it is `DbCoh X` (`derivedCategoryBBounded_isCoherent_iff`, Stacks 08IK). -/
abbrev DbCohC (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2)

/-- **Stacks 08IK, bounded form**: on a Noetherian algebraic space, an object of `D(𝒪_X)` lies in
`D^b_Coh` (bounded, all cohomology sheaves coherent) iff it lies in `D^b_qc(X)` and is
pseudo-coherent (`DbCoh X`). -/
theorem derivedCategoryBBounded_isCoherent_iff (h08IK : Tag08IKInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X)
    (E : D B S hS X) : DbCohC X E ↔ DbCoh X E := by
  constructor
  · intro h
    have hq : Dqc X E := fun i => (h.2 i).toIsQuasicoherentOnSite
    exact ⟨⟨h.1, hq⟩, (h08IK hZ X hX ⟨E, hq⟩).2 ⟨h.1.2, h.2⟩⟩
  · rintro ⟨hb, hpc⟩
    exact ⟨hb.1, ((h08IK hZ X hX ⟨E, hb.2⟩).1 hpc).2⟩

section Pushforward

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance 5000] modulePushforward_additive

/-- **`Rf_*` preserves `D^b_Coh` along a proper morphism to a Noetherian space** (Stacks 08GK,
with 08IK on both sides): for `f : Y ⟶ X` proper, `Y`, `X` Noetherian and `M ∈ D^b_qc(Y)`
pseudo-coherent, `Rf_*M ∈ D^b_qc(X)` is pseudo-coherent.  The cohomology sheaves of `M` are
coherent (08IK), hence of finite type, hence have support proper over `X` (`f` proper). -/
theorem dbCoh_push_of_isProper (h08IK : Tag08IKInput B S hS) (h08GK : Tag08GKInput B S hS)
    (hsupp : ProperFiniteTypeSupportInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hY : IsNoetherianSpace hZ Y) (hX : IsNoetherianSpace hZ X) (hf : IsProperHom f)
    {M : D B S hS Y} (hM : DbCoh Y M) : DbCoh X ((push f).obj M) := by
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have hMc := (derivedCategoryBBounded_isCoherent_iff h08IK hZ hY M).2 hM
  have hR := h08GK hZ f hf.2.1.1 hX M hMc fun i => by
    have : SheafOfModules.IsCoherentOnSite
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj M) :=
      (hMc.2 i).toIsCoherentOnSite
    have := hft Y ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj M)
    exact hsupp Y.2 X.2 f.hom hf.2.1.1 hf _
  have hD := (derivedCategoryBBounded_isCoherent_iff h08IK hZ hX _).1 hR
  have e := ((smallEtaleDerivedModulePushforwardIso B S hS f).app M).symm
  exact ⟨Perfectness.dbqc_of_iso e hD.1, isPseudoCoherent_of_iso e hD.2⟩

end Pushforward

/-! ### Lemma 5.7 -/

/-- **Proposition 3.12, (3) ⇒ (1)** (`prop:perfectness3` ⇒ `prop:perfectness1`), the paper's
statement: for a quasi-compact quasi-separated algebraic space `X` and a pseudo-coherent
`E ∈ D^b_qc(X)` with `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` for every representative
`i : Spec k ⟶ X` of every point (`TensorPointBounded`), `E` is perfect.  Proved in
`SpacesVerified` (its chart model is outside the `Spaces` closure); it is the hypothesis of Lemma
5.7 here.  Its
binders are those of `RelativeFM.SpacesVerified.perf_of_tensorPointBounded`
(`SpacesVerified/Perfectness.lean`, unconditional), which therefore discharges it verbatim:
`@SpacesVerified.perf_of_tensorPointBounded B S hS`. -/
def PerfOfTensorPointBoundedStatement : Prop :=
  ∀ {X : AlgebraicSpaces B S hS} {E : D B S hS X} (hZ : B.Contains (⊤_ Scheme.{u})),
    IsQuasiCompactSpace B S hS X.1 → IsAbsolutelyQuasiSeparated B S hS hZ X.1 →
    Dbqc X E → IsPseudoCoherent X E → TensorPointBounded X E → Perf X E

/-- **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`), the paper's statement: for a proper
morphism `f : Y ⟶ X` of Noetherian algebraic spaces and a pseudo-coherent `E ∈ D_qc(Y)`, if `E` is
`f`-perfect then `E` is `f`-quasi-perfect.  Proved from Proposition 3.12, (3) ⇒ (1) in
`isQuasiPerfect_of_isRelativelyPerfect`. -/
def IsQuasiPerfectOfIsRelativelyPerfectStatement : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X),
    IsNoetherianSpace hZ X → IsNoetherianSpace hZ Y → IsProperHom f →
    ∀ E : D B S hS Y, IsPseudoCoherent Y E → IsRelativelyPerfect f E → IsQuasiPerfect f E

variable (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h08IK : Tag08IKInput B S hS) (h08GK : Tag08GKInput B S hS)
  (hsupp : ProperFiniteTypeSupportInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hpct : PerfectTensorPseudoCoherentInput B S hS)
  (h08FA : Tag08FAInput B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)

include h08IK h08GK hsupp hft hpct h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt in
/-- **The core of Lemma 5.7**: under its hypotheses, for every `P ∈ Perf(Y)`, `Rf_*(E ⊗^L P)`
lies in `D^b_qc(X)`, is pseudo-coherent, and satisfies condition (3) of Proposition 3.12
(`TensorPointBounded`).  Unconditional (tagged inputs only). -/
theorem dbCoh_push_tensorObj_and_tensorPointBounded (hZ : B.Contains (⊤_ Scheme.{u})) {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f)
    {E : D B S hS Y} (hpc : IsPseudoCoherent Y E) (hE : IsRelativelyPerfect f E)
    {P : D B S hS Y} (hP : Perf Y P) :
    DbCoh X ((push f).obj (tensorObj E P)) ∧
      TensorPointBounded X ((push f).obj (tensorObj E P)) := by
  have hfqc : IsQuasiCompact B S hS f.hom := hf.2.1.2
  have hfqs : IsQuasiSeparated B S hS f.hom := isQuasiSeparated_of_isSeparated B S hS hf.1
  -- Step 1: `M = E ⊗^L P` is bounded and pseudo-coherent.
  have hEb : Dbqc Y E := dbqc_of_isRelativelyPerfect hO f hE
  have hPf := hasFiniteFlatDimension_of_perf hPq h08F5 hGEt hLEt hY.1 hP
  let bE : tensorObj P E ≅ tensorObj E P := ((tensorBraiding Y).app E).app P |>.symm
  have hMb : Dbqc Y (tensorObj E P) := Perfectness.dbqc_of_iso bE (hPf.2 E hEb)
  have hMpc : IsPseudoCoherent Y (tensorObj E P) :=
    isPseudoCoherent_of_iso bE (hpct (Z := Y) P E hP hpc)
  -- Step 2: `Rf_* M ∈ D^b_Coh(X)`.
  refine ⟨dbCoh_push_of_isProper h08IK h08GK hsupp hft hZ f hY hX hf ⟨hMb, hMpc⟩, fun x => ?_⟩
  -- Step 3: condition (3) of Proposition 3.12 for `Rf_* M`.
  have hA : Dbqc X ((push x.hom).obj (unitD x.space)) :=
    dbqc_push_representative_unitD h08FA hLE hGE hO hZ hX.2.1 x
  let L := (pull f).obj ((push x.hom).obj (unitD x.space))
  have h1 : Dbqc Y (tensorObj E L) := hE.2 _ hA
  have h2 : Dbqc Y (tensorObj P (tensorObj E L)) := hPf.2 _ h1
  let e1 : tensorObj (tensorObj E P) L ≅ tensorObj P (tensorObj E L) :=
    ((tensor Y).flip.obj L).mapIso (((tensorBraiding Y).app E).app P) ≪≫
      (tensorAssoc E L).app P
  have h3 : Dbqc Y (tensorObj (tensorObj E P) L) := Perfectness.dbqc_of_iso e1.symm h2
  have h4 := dbqc_push_of_isQuasiCompact_of_isQuasiSeparated h08FA h08FAb f hfqc hfqs hX.1 h3
  have := h08IN f hfqc hfqs (tensorObj E P) hMb.2 _ hA.2
  exact Perfectness.dbqc_of_iso
      (asIso (BaseChange.projectionFormulaMap f (tensorObj E P) _)).symm h4

include h312 h08IK h08GK hsupp hft hpct h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt in
/-- **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`) **from Proposition 3.12, (3) ⇒ (1)**:
for a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces and a pseudo-coherent
`E ∈ D_qc(Y)`, if `E` is `f`-perfect then `E` is `f`-quasi-perfect.  Conditional on
`PerfOfTensorPointBoundedStatement` (GL26 Proposition 3.12, (3) ⇒ (1), open in `Spaces`); otherwise
tagged AxiomMath inputs only.  GL26's proof (module docstring). -/
theorem isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded (hZ : B.Contains (⊤_
    Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X)
    (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f) {E : D B S hS Y}
    (hpc : IsPseudoCoherent Y E) (hE : IsRelativelyPerfect f E) : IsQuasiPerfect f E := by
  refine ⟨hE.1, fun P hP => ?_⟩
  obtain ⟨⟨hb, hpcM⟩, ht⟩ := dbCoh_push_tensorObj_and_tensorPointBounded h08IK h08GK hsupp hft hpct
      h08FA h08F5 h08FAb hPq
    h08IN hO hLE hGE hGEt hLEt hZ f hX hY hf hpc hE hP
  exact h312 hZ hX.1 hX.2.1 hb hpcM ht

include h312 h08IK h08GK hsupp hft hpct h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt in
/-- **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`), the paper's statement
(`IsQuasiPerfectOfIsRelativelyPerfectStatement`), from Proposition 3.12, (3) ⇒ (1) and tagged
AxiomMath inputs. -/
theorem isQuasiPerfect_of_isRelativelyPerfect : IsQuasiPerfectOfIsRelativelyPerfectStatement
    (B := B) (S := S) (hS := hS) := by
  intro hZ Y X f hX hY hf E hpc hE
  exact isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded h312 h08IK h08GK hsupp hft
      hpct h08FA h08F5 h08FAb hPq h08IN hO
      hLE hGE hGEt hLEt hZ f hX hY hf hpc hE

end RelativeFM.Spaces.Properness
