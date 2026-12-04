/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Reflexive.QcBridge
import Spaces.Coherence.EtaleLocal
import Spaces.Duality.ProperShriek
import Spaces.QuasiPerfect.Bounded
import Spaces.Properness.Lemma57
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentStructureSheaf

/-!
# GL26 Lemma 8.5 (`lem:involution_for_f_perfect`), with Lemma 5.15 as a premise

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §8,
**Lemma 8.5** (`lem:involution_for_f_perfect`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces.  If `E` is an `f`-perfect pseudo-coherent complex on `Y`, there is a
canonical isomorphism `E ⟶ R𝓗om(R𝓗om(E, f^!𝒪_X), f^!𝒪_X)`; in fact `E` is derived
`f^!𝒪_X`-reflexive.

## What is proved

`isIso_reflexMap_and_isDerivedReflexive_upperShriek`: the lemma, **given** the statement of **Lemma
5.15** (`lem:upper_shriek_coherent_cohomology`, `UpperShriekPreservesDplusCohStatement`: `f^!`
preserves `D^+_coh` for `f` separated of finite presentation between Noetherian spaces; proved in
`SpacesVerified`, `SpacesVerified.Duality.upperShriekPreservesDplusCohStatement_holds`), and of two
results of the tree proved in
`SpacesVerified` but not in `Spaces`, stated with the binders of their unconditional versions, which
therefore discharge them verbatim:
* **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`,
  `Properness.IsQuasiPerfectOfIsRelativelyPerfectStatement`; the part of Proposition 6.2, ⇒, that
  GL26's proof uses): `SpacesVerified.isQuasiPerfect_of_isRelativelyPerfect_unconditional`;
* **Lemma 5.3, claim (3)** (`lem:quasi-perfect_bounded`,
  `IsPseudoCoherentSheafHomObjUpperTimesStatement`):
  `SpacesVerified.isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`.

**Proposition 5.16** (`prop:ballard_quasi_perfect_involution`) is used as proved in `Spaces`
(`QuasiPerfectRest.isIso_bidualNu_of_isQuasiPerfect`, with its tagged inputs).

## Proof

GL26's.  `E` is `f`-quasi-perfect (Lemma 5.7, the forward implication of Proposition 6.2) and
bounded (Remark 4.2 (1)).  By Lemma 2.22 there is an isomorphism `f^×𝒪_X ≅ f^!𝒪_X`; by Lemma 5.15,
`f^!𝒪_X`, hence `f^×𝒪_X`, lies in `D^+_coh(Y)` (`𝒪_X` is coherent on a Noetherian space: AxiomMath's
`isCoherent_structureSheaf`, Stacks 07UB).  Lemma 5.3 (claims (2) and (3)) gives
`R𝓗om(E, f^×𝒪_X) ∈ D^b_coh(Y)`, and Stacks 0A8A gives quasi-coherent cohomology for
`R𝓗om(R𝓗om(E, f^×𝒪_X), f^×𝒪_X)`.  Proposition 5.16 makes the canonical morphism `ν` of `D_qc(Y)`
invertible; under Lemma 2.11 it corresponds to the canonical morphism of `D(Y)`
(`isIso_qcReflexMap_iff`, `bidualNu_eq_qcReflexMap`, `Spaces/Reflexive/QcBridge.lean`).  So `E` is
derived `f^×𝒪_X`-reflexive, hence derived `f^!𝒪_X`-reflexive (Lemma 8.3, last claim,
`isDerivedReflexive_iff_of_iso`).

## Rendering

* `f^!` is `Duality.upperShriek c` for a Nagata compactification `c` of `f`; the statement is made
  for every `c` (it does not depend on `c`: `nonempty_upperShriek_iso` in `SpacesVerified`).
  `f^!` is defined on `(Sp/S)_{Noeth,sep,fp}` (GL26 §2.4), so `f` is taken separated of finite
  presentation (`Duality.IsNoethSepFpHom`), as GL26's use of `f^!` requires.  This follows from
  `f` proper between Noetherian spaces: a proper morphism is separated and of finite type, and a
  morphism of finite type to a Noetherian space is of finite presentation.
* `𝒪_X` is `QuasiPerfectRest.structureQcObj X` (`𝒪_X[0]` in `D_qc(X)`).
* `D^+_coh` is `Coherence.DplusCoh`.

## Assumptions

The premises above; tagged AxiomMath inputs otherwise (those of Lemmas 2.11, 2.22, 5.3, 5.16, of
Stacks 0A8A and 0CR4, and `LP26.CoherentOfIsoInput`, `LP26.CoherentOfIsZeroInput`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Coherence

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Statements

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h08FA : Tag08FAInput B S hS) (h08F4 : Tag08F4Input B S hS) (h0E55 : Tag0E55Input B S hS)
  (hqcs : LP26.QuasiCompactSourceInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)

/-- **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`), the statement: for a separated
morphism of finite presentation `f : Y ⟶ X` of Noetherian algebraic spaces,
`f^!(D^+_coh(X)) ⊆ D^+_coh(Y)`, for `f^! = Lj^* ∘ p^×` defined by any Nagata compactification
`c : f = p ∘ j`.  Proved in `SpacesVerified`
(`Duality.upperShriekPreservesDplusCohStatement_holds`); a premise of
`isIso_reflexMap_and_isDerivedReflexive_upperShriek`. -/
def UpperShriekPreservesDplusCohStatement : Prop :=
  ∀ {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsNoethSepFpHom hZ f)
    (c : Compactification f) (E : (Dqc X).FullSubcategory), DplusCoh X E.obj →
      DplusCoh Y ((upperShriek h08FA h08F4 h0E55 hqcs c hf.noetherian_target.1
        hf.noetherian_target.2.1).obj E).obj

/-- **Lemma 5.3, claim (3)** (`lem:quasi-perfect_bounded`), the statement: for a morphism
`f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces and `E` `f`-quasi-perfect and
pseudo-coherent, if `f^×𝒪_X` has coherent cohomology and `Y` is Noetherian then
`R𝓗om(E, f^×𝒪_X)` is pseudo-coherent.  Proved in `SpacesVerified`
(`isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`, whose binders these are), not in
`Spaces`. -/
def IsPseudoCoherentSheafHomObjUpperTimesStatement : Prop :=
  ∀ {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f),
    IsQuasiCompactSpace B S hS X.1 → ∀ {E : D B S hS Y}, IsQuasiPerfect f E →
      IsPseudoCoherent Y E → IsNoetherianSpace hZ Y →
        DerivedCategoryB.derivedCategoryB (coh Y)
          ((upperTimes h08FA h0E55 f hf).obj (QuasiPerfect.structureSheafQc hO X)).obj →
        IsPseudoCoherent Y (sheafHomObj E
          ((upperTimes h08FA h0E55 f hf).obj (QuasiPerfect.structureSheafQc hO X)).obj)

end Statements

variable (hcoi : LP26.CoherentOfIsoInput B S hS) (hcoz : LP26.CoherentOfIsZeroInput B S hS)

include hcoi in
/-- `D^+_coh(X)` is closed under isomorphism. -/
theorem dplusCoh_of_iso {X : AlgebraicSpaces B S hS} {E F : D B S hS X} (e : E ≅ F)
    (h : DplusCoh X E) : DplusCoh X F := by
  obtain ⟨⟨a, ha⟩, hc⟩ := h
  refine ⟨⟨a, fun i hi => (ha i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)⟩,
    fun n => ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e) (hc n).1,
      hcoi X ((DerivedCategory.homologyFunctor _ n).mapIso e) (hc n).2⟩⟩

include hcoi hcoz in
/-- `𝒪_X[0]` lies in `D^+_coh(X)` on a Noetherian algebraic space (AxiomMath's
`isCoherent_structureSheaf`, Stacks 07UB, for `H⁰`; the other cohomology sheaves vanish). -/
theorem structureQcObj_mem_dplusCoh (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) :
    DplusCoh X (QuasiPerfectRest.structureQcObj X).obj := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} => IsLocallyNoetherian V)) :=
    ⟨hX.2.2⟩
  refine ⟨⟨0, fun n hn => DerivedCategory.isZero_of_isGE _ 0 n hn
    (hX := DerivedCategory.instIsGEObjSingleFunctor _ _)⟩,
    fun n => ⟨(QuasiPerfectRest.structureQcObj X).property n, ?_⟩⟩
  by_cases hn : n = 0
  · subst hn
    exact hcoi X ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
      (isCoherent_structureSheaf B S hS X.1 X.2).toIsCoherentOnSite
  · rcases lt_or_gt_of_ne hn with h | h
    · exact hcoz X (DerivedCategory.isZero_of_isGE _ 0 n h
        (hX := DerivedCategory.instIsGEObjSingleFunctor _ _))
    · exact hcoz X (DerivedCategory.isZero_of_isLE _ 0 n h
        (hX := DerivedCategory.instIsLEObjSingleFunctor _ _))

/-! ### Lemma 8.5 -/

section Lemma85

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h08FA : Tag08FAInput B S hS) (h08F4 : Tag08F4Input B S hS) (h0E55 : Tag0E55Input B S hS)
  (hqcs : LP26.QuasiCompactSourceInput B S hS) (h08F5 : Tag08F5Input B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (h0A8A : Tag0A8AInput B S hS) (h0CR4 : Tag0CR4Input B S hS)
  -- Lemma 5.3 (2)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (htr : QuasiPerfect.QcohTruncLEInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (h09MB : LP26.Tag09MBInput B S hS) (hbd : LP26.PerfectBoundedAboveInput B S hS)
  (h0GFH : QuasiPerfect.Tag0GFHInput B S hS) (h0GFI : QuasiPerfect.Tag0GFIInput B S hS)
  -- Lemma 2.22
  (h04NX : Duality.Tag04NXInput B S hS) (h073B : LP26.Tag073BInput B S hS)
  (hcounit : LP26.OpenImmersionCounitInput B S hS)
  (hres : LP26.EtaleRestrictionSupportInput B S hS)
  (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (hEDS : LP26.EDSOfComplSubsetInput B S hS) (h08GGu : LP26.Tag08GGUnitInput B S hS)
  (hdisj : LP26.PullbackDisjointInput B S hS) (h0AFJ : LP26.Tag0AFJInput B S hS)
  -- Proposition 5.16
  (h08IN : BaseChange.Tag08INInput B S hS) (hassoc : Mates.PullTensorAssocInput B S hS)
  (hbraid : Mates.PullTensorBraidingInput B S hS) (hT : Mates.TensorHomDiagonalPerfectInput B S hS)
  (h06 : Tag06UQInput B S hS) (h0AEC : Supported.Tag0AECInput B S hS)
  (h0AED : Supported.Tag0AEDInput B S hS) (h0GFD : Supported.Tag0GFDInput B S hS)

include hcoi hcoz h08F5 h0A8A h0CR4 h08FAb htr hPq h09M8 h09MB hbd h0GFH h0GFI h04NX h073B hcounit
  hres hsuppT hEDS h08GGu hdisj h0AFJ h08IN hassoc hbraid hT h06 h0AEC h0AED h0GFD in
/-- **Lemma 8.5** (`lem:involution_for_f_perfect`).  Let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces, taken separated of finite presentation (`IsNoethSepFpHom`, which
follows; module docstring, "Rendering"), and `f = p ∘ j` a Nagata compactification defining `f^!`.
If `E` is an `f`-perfect pseudo-coherent complex on `Y`, then the canonical morphism
`E ⟶ R𝓗om(R𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism; in fact `E` is derived `f^!𝒪_X`-reflexive.

Premises: Lemma 5.15, Lemma 5.7 and Lemma 5.3 (3), proved in `SpacesVerified`; see the module
docstring. -/
theorem isIso_reflexMap_and_isDerivedReflexive_upperShriek
    (h57 : Properness.IsQuasiPerfectOfIsRelativelyPerfectStatement (B :=
    B) (S := S) (hS := hS))
    (h515 : UpperShriekPreservesDplusCohStatement hZ h08FA h08F4 h0E55 hqcs)
    (h53 : IsPseudoCoherentSheafHomObjUpperTimesStatement hZ h08FA h0E55 hO)
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsNoethSepFpHom hZ f)
    (hfp : IsProperHom f) (c : Compactification f) {E : D B S hS Y}
    (hrp : IsRelativelyPerfect f E) (hpc : IsPseudoCoherent Y E) :
    IsIso (reflexMap E ((upperShriek h08FA h08F4 h0E55 hqcs c hf.noetherian_target.1
        hf.noetherian_target.2.1).obj (QuasiPerfectRest.structureQcObj X)).obj) ∧
      IsDerivedReflexive E ((upperShriek h08FA h08F4 h0E55 hqcs c hf.noetherian_target.1
        hf.noetherian_target.2.1).obj (QuasiPerfectRest.structureQcObj X)).obj := by
  have hX := hf.noetherian_target
  have hY := hf.noetherian_source
  -- `f^× ≅ f^!` (Lemma 2.22)
  obtain ⟨e⟩ := nonempty_upperTimes_iso_upperShriek_of_isProperHom h08FA h08F4 h0E55 hqcs h04NX
      h073B hcounit hres hsuppT hEDS h08GGu
    hdisj h0AFJ hf hfp c
  let ωt := QuasiPerfectRest.dualizingQc h08FA h0E55 f hf.isQcqsHom
  let α : ωt.obj ≅ ((upperShriek h08FA h08F4 h0E55 hqcs c hX.1 hX.2.1).obj
      (QuasiPerfectRest.structureQcObj X)).obj :=
    (Dqc Y).ι.mapIso (e.app (QuasiPerfectRest.structureQcObj X))
  -- `E` (Lemma 5.7, Remark 4.2 (1))
  have hqp : IsQuasiPerfect f E := h57 hZ f hX hY hfp E hpc hrp
  have hEb : IsBoundedPseudoCoherent E := ⟨(RelPerfect.dbqc_of_isRelativelyPerfect hO f hrp).1, hpc⟩
  -- `f^×𝒪_X ∈ D^+_coh(Y)` (Lemma 5.15)
  have hωt : DplusCoh Y ωt.obj := dplusCoh_of_iso hcoi α.symm
    (h515 hf c _ (structureQcObj_mem_dplusCoh hcoi hcoz hZ hX))
  have hωqc : DplusQc Y ωt.obj := ⟨hωt.1, fun n => (hωt.2 n).1⟩
  -- `R𝓗om(E, f^×𝒪_X) ∈ D^b_coh(Y)` (Lemma 5.3)
  have hDb : Dbqc Y (sheafHomObj E ωt.obj) :=
    QuasiPerfect.dbqc_sheafHomObj_upperTimes_structureSheafQc h08FA h0E55 h08F5 h0A8A h08FAb htr hPq
        h09M8 h09MB hbd h0GFH
      h0GFI hO f hf.isQcqsHom hX.1 hqp hpc
  have hDpc : IsPseudoCoherent Y (sheafHomObj E ωt.obj) :=
    h53 f hf.isQcqsHom hX.1 hqp hpc hY hωt.2
  -- Proposition 5.16 and Lemma 2.11
  let adj := coheratorAdj h0CR4 hZ Y hY.1 hY.2.1
  have hν := QuasiPerfectRest.isIso_bidualNu_of_isQuasiPerfect h08F5 h08FA h0E55 h08F4 h08IN hassoc
      hbraid hT h0A8A
    h06 hsuppT h0AEC h0AED h0GFD h09M8 hPq f hf.isQcqsHom adj ⟨E, hqp.1⟩ hqp
  rw [bidualNu_eq_qcReflexMap] at hν
  have := isIso_counit_app_of_mem adj hDb.2
  have hDD : Dqc Y (sheafHomObj ((Dqc Y).ι.obj ((qcHom adj ⟨E, hqp.1⟩).obj ωt)) ωt.obj) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent h0A8A
      (Properness.isPseudoCoherent_of_iso (asIso (adj.counit.app (sheafHomObj E ωt.obj))).symm
        hDpc) hωqc
  have hδ : IsIso (reflexMap E ωt.obj) :=
    (isIso_qcReflexMap_iff h08F5 adj ⟨E, hqp.1⟩ ωt hDb.2 hDD).1 hν
  -- from `f^×𝒪_X` to `f^!𝒪_X` (Lemma 8.3, last claim)
  have h := (isDerivedReflexive_iff_of_iso E α).1 ⟨hδ, hEb, ⟨hDb.1, hDpc⟩⟩
  exact ⟨h.isIso_reflexMap, h⟩

end Lemma85

end RelativeFM.Spaces.Reflexive
