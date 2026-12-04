/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Generation
import Spaces.BaseChangeAdjoints.Corollary94
import Spaces.BaseChangeAdjoints.Transform
import Spaces.Dbcoh.Proposition68
import Spaces.Dbcoh.Reflecting
import Spaces.QuasiPerfectRest.Proposition512
import Spaces.Kernels.Basic
import Spaces.Supported.Detecting

/-!
# GL26 Lemma 10.9: full faithfulness and equivalences on `D_qc`, `D^b_coh` and `Perf`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.

**Lemma 10.9** (`lem:equivalences_induced`): let `f_i : Y_i ⟶ S` be proper flat morphisms of
Noetherian algebraic spaces and `K ∈ D^b_coh(Y₁ ×_S Y₂)` relatively perfect over each `Y_i`.  The
following are equivalent: (1) `Φ_K` is fully faithful (resp. an equivalence) on `D_qc`; (2) `Φ_K`
restricts to a fully faithful functor (resp. an equivalence) on `D^b_coh`; (3) the same on `Perf`.
In particular these conditions can be tested on a single compact generator.

## What is proved

* `FFOrEquivOnDqcDbCohPerfTFAEStatement`: the statement, with `Φ_K = transformOver f₁ f₂ K` on
  `D(𝒪_{Y₁})` and the
  restrictions of `Statements/Notions.lean` (`FFOrEquivOn`).
* `tfae_fFOrEquivOn_dqc_dbCoh_perf_core`: the fully faithful case, the implication (2) ⇒ (1) for
  equivalences, and
  the equivalence case from Corollary 9.4, for `K ∈ D_qc` pseudo-coherent (boundedness of `K` is
  not used), from tagged AxiomMath inputs and `h312` (Proposition 3.12 (3) ⇒ (1), proved in
  `SpacesVerified`).
* `tfae_fFOrEquivOn_dqc_dbCoh_perf_fullyFaithful`: **the fully faithful case**, as stated.
* `tfae_fFOrEquivOn_dqc_dbCoh_perf_of_rightAdjoint_dbCoh`: **the statement**, both cases, from
  Corollary 9.4
  (`BaseChangeAdjoints.RightAdjointPreservesDbCohStatement`, proved in `SpacesVerified`,
  `rightAdjointPreservesDbCoh_unconditional`) for the equivalence case; the statement as printed
  is `SpacesVerified.tfae_fFOrEquivOn_dqc_dbCoh_perf_unconditional`.
* `tfae_fFOrEquivOn_dqc_dbCoh_perf_generator`: **the "in particular" clause** (GL26's precise
  statement at the end of
  the proof): with `η`, `ε` the unit and counit of `Φ_K ⊣ R` on `D_qc` (`transformAdj`), and
  compact generators `G_i` of `D_qc(Y_i)`, `Φ_K` is fully faithful iff `η_{G₁}` is invertible, and
  an equivalence iff `η_{G₁}` and `ε_{G₂}` are invertible.  Unconditional up to the inputs
  (no Corollary 9.4).

## Proof

The categorical part is `Spaces/DescentAscent/Generation.lean` (`fullyFaithful_tfae`,
`isEquivalence_tfae`), applied to `Φ_K` on `D_qc` (`BaseChangeAdjoints.transform`, which is
`transformOver` restricted to `D_qc`, `transformDqcIso`) and its right adjoint `transformAdj`:
* compact objects of `D_qc(Y_i)` are the perfect ones (Stacks 09M8), and `D_qc(Y_i)` has a compact
  generator (Stacks 09IY, `BoxGeneration.exists_isCompactGeneratorQc`);
* `Perf ⊆ D^b_coh` (Proposition 3.12 (1) ⇒ (2) and Stacks 08G8);
* `Φ_K(D^b_coh) ⊆ D^b_coh` because `K` is relatively perfect over `Y₁` (Proposition 6.8,
  (1) ⇒ (2)), and `Φ_K(Perf) ⊆ Perf` because `K` is relatively perfect over `Y₂` (Lemma 5.7 and
  Proposition 5.6, (1) ⇒ (2)); together, Corollary 1.4 (1) ⇒ (2), as in GL26;
* for equivalences, the right adjoint maps `D^b_coh` into `D^b_coh` (Corollary 9.4).

## Hypotheses

"Fully faithful on `Perf` ⇒ fully faithful on `D_qc`" uses the right adjoint `R` of `Φ_K` (the
unit at a perfect `P` is invertible because `Hom(A, P) → Hom(A, RΦ_K P)` is `Φ_K` on morphisms for
every perfect `A`, and `R` preserves coproducts by Neeman 1996, Theorem 5.1), as in GL26.

The statements carry the hypotheses of Setup 2.20; flatness of `f₁`, `f₂` is not used in the
fully faithful case (GL26 needs it for Proposition 9.3, `prop:right_adjoint_pullback`; here
`t = 1`).

## Inputs

Tagged AxiomMath inputs (all of `Spaces/AxiomMathInputs.lean` conventions); `h312`
(`Properness.PerfOfTensorPointBoundedStatement`, proved in `SpacesVerified`); for the equivalence
case `BaseChangeAdjoints.RightAdjointPreservesDbCohStatement`.

## Non-vacuity

The hypotheses on `K` are satisfied by the zero kernel (`Dbcoh/NonVacuity.lean`,
`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`); compact generators exist
(`BoxGeneration.exists_isCompactGeneratorQc`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeWeakApprox

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Duality RelativeFM.Spaces.BaseChangeAdjoints RelativeFM.Spaces.Supported
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The statement -/

/-- **Lemma 10.9** (`lem:equivalences_induced`).  Let `S'` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S'` proper flat morphisms from Noetherian algebraic spaces and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over each `Y_i`.  The following are equivalent,
for "fully faithful" (`equiv = false`) and for "an equivalence" (`equiv = true`):
1. `Φ_K` is so on `D_qc`;
2. `Φ_K` restricts to such a functor on `D^b_coh`;
3. `Φ_K` restricts to such a functor on `Perf`.
The "in particular" clause is `tfae_fFOrEquivOn_dqc_dbCoh_perf_generator`. -/
def FFOrEquivOnDqcDbCohPerfTFAEStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' → IsNoetherianSpace hZ Y₁ → IsNoetherianSpace hZ Y₂ →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : D B S hS (pullback f₁ f₂), DbCoh _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
      ∀ equiv : Bool,
        List.TFAE
          [FFOrEquivOn equiv (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
            FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
            FFOrEquivOn equiv (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)]

/-! ### `D^b_coh` and `Perf` -/

section Subcategories

variable {X : AlgebraicSpaces B S hS}

/-- `Perf(X)` is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_perf : (Perf X).IsClosedUnderIsomorphisms :=
  ⟨fun e h => RingedSite.IsPerfect.of_iso _ h e⟩

/-- `Perf(X) ⊆ D_qc(X)` (Stacks 08DQ via `PerfectQcohInput`). -/
theorem perf_le_dqc (hPq : LP26.PerfectQcohInput B S hS) : Perf X ≤ Dqc X := fun E h => hPq X E h

/-- On a quasi-compact space, `Perf(X) ⊆ D^b_coh(X)`: perfect objects are bounded (Proposition 3.12,
(1) ⇒ (2), `dbqc_of_perf`) and pseudo-coherent (Stacks 08G8). -/
theorem perf_le_dbCoh (hPq : LP26.PerfectQcohInput B S hS) (h08F5 : Tag08F5Input B S hS)
    (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) :
    Perf X ≤ DbCoh X := fun _ h =>
  ⟨dbqc_of_perf hPq h08F5 hGEt hLEt hO hXqc h, LP26.perfectPseudoCoherent X h⟩

/-- **The compact objects of `D_qc(X)` are the perfect ones** (Stacks 09M8), as properties of
`D_qc(X)`. -/
theorem sumCompactObjects_eq (h09M8 : LP26.Tag09M8Input B S hS) {hZ : B.Contains (⊤_ Scheme.{u})}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    sumCompactObjects.{u} (Dqc X).FullSubcategory = fun A => Perf X A.obj := by
  funext A
  exact propext (isCompactAb_iff_perf h09M8 hXqc hXqs A)

/-- A compact generator of `D_qc(X)` (`BoxGeneration.IsCompactGeneratorQc`) is compact
(`SumUniverse.IsCompactAb`) and a generator in the sense of `IsPaperGenerator` (GL26 §2.1), as an
object of the triangulated category `D_qc(X)`. -/
theorem isCompactAb_and_isPaperGenerator [(Dqc X).IsTriangulated]
    {P : (Dqc X).FullSubcategory} (hP : IsCompactGeneratorQc P) :
    SumUniverse.IsCompactAb.{u} P ∧ IsPaperGenerator P := by
  refine ⟨(Stacks.isCompactObject_iff_sumUniverse_isCompactAb P).1 hP.1, fun {K} hK => ?_⟩
  refine IsZero.of_full_of_faithful_of_isZero (Dqc X).ι K (hP.2 K.obj K.property fun n g => ?_)
  have h := congrArg (fun φ => φ.hom)
    (hK n (ObjectProperty.homMk (((Dqc X).ι.commShiftIso n).hom.app P ≫ g)))
  change ((Dqc X).ι.commShiftIso n).hom.app P ≫ g = 0 at h
  calc g = ((Dqc X).ι.commShiftIso n).inv.app P ≫
        (((Dqc X).ι.commShiftIso n).hom.app P ≫ g) := by
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    _ = 0 := by rw [h, comp_zero]

/-- **`D_qc(X)` has a compact generator** (Stacks 09IY), in the paper's sense
(`IsPaperGenerator`, GL26 §2.1). -/
theorem exists_compactGenerator [(Dqc X).IsTriangulated] (h06 : Tag06UQInput B S hS)
    (hsuppT : SupportTriangulatedInput B S hS) (h0AEC : Tag0AECInput B S hS)
    (h0AED : Tag0AEDInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
    {hZ : B.Contains (⊤_ Scheme.{u})} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    ∃ G : (Dqc X).FullSubcategory, SumUniverse.IsCompactAb.{u} G ∧ IsPaperGenerator G := by
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 X hXqc hZ hXqs
  exact ⟨P, isCompactAb_and_isPaperGenerator hP⟩

end Subcategories

/-! ### `Φ_K` on `D_qc` -/

section Transform

variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hqc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
  (hqs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
  (K : (Dqc (pullback f₁ f₂)).FullSubcategory)

/-- `Φ_K` on `D_qc` (`BaseChangeAdjoints.transform`) is `transformOver f₁ f₂ K` restricted to
`D_qc` (definitionally). -/
def transformDqcIso :
    BaseChangeAdjoints.transform h08F4 h08F5 h08FA (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hqc hqs
        K ⋙
        (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K.obj :=
  Iso.refl _

end Transform

/-! ### Lemma 10.9 -/

section Main

variable (h06 : Tag06UQInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0E55 : Tag0E55Input B S hS)
  (h0CR4 : Tag0CR4Input B S hS)
  (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h08GK : Tag08GKInput B S hS) (hps : ProperFiniteTypeSupportInput B S hS)
  (hft : CoherentFiniteTypeInput B S hS)
  (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h09M8 h312 h08F4 h08F5 hPq h08IKp hpt h08GK hps hft h08FA h08FAb h08IN hO hLE hGE hGEt
  hLEt hpp in
/-- **`Φ_K` maps compact objects of `D_qc` to compact objects**: the compact objects are the
perfect ones (Stacks 09M8) and `Φ_K(Perf) ⊆ Perf` for `K` relatively perfect over `Y₂` (Lemma 5.7
and Proposition 5.6, (1) ⇒ (2)). -/
theorem transform_isCompactAb (hY₁ : IsNoetherianSpace hZ Y₁) (hY₂ : IsNoetherianSpace hZ Y₂)
    (hW : IsNoetherianSpace hZ (pullback f₁ f₂)) (hf₁ : IsProperHom f₁)
    (hqc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hqs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (h2 : IsRelPerfOverSnd f₁ f₂ K.obj) (A : (Dqc Y₁).FullSubcategory)
    (hA : SumUniverse.IsCompactAb.{u} A) :
    SumUniverse.IsCompactAb.{u}
      ((BaseChangeAdjoints.transform h08F4 h08F5 h08FA (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hqc hqs K).obj A) := by
  rw [isCompactAb_iff_perf h09M8 hY₁.1 hY₁.2.1] at hA
  rw [isCompactAb_iff_perf h09M8 hY₂.1 hY₂.2.1]
  exact perf_transformOver_obj_of_isQuasiPerfect_snd f₁ f₂ hpp
      (isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded h312 h08IKp h08GK hps hft
      hpt
    h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hZ (pullback.snd f₁ f₂) hY₂ hW
    (isProperHom_snd hf₁) hKpc h2) A.obj hA

set_option synthInstance.maxHeartbeats 400000 in
-- instances on the triangulated subcategories `D_qc` of the fibre products
include h08F3 h09M8 h312 h08F4 h08F5 hPq h08IKp hpt hN h08GK hps hft h08FA h08FAb h08IN hO hLE
  hGE hGEt hLEt hpp h0E55 in
/-- **Lemma 10.9, the "in particular" clause** (GL26's precise statement at the end of the proof of
`lem:equivalences_induced`).  Let `Y₁`, `Y₂` be Noetherian, `f₁` proper, and
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over `Y₂`.  Let `η`, `ε` be the unit
and counit of `Φ_K ⊣ R(p₁)_*𝐑𝓗om(K, p₂^×(-))` on `D_qc` (`transformAdj`, for any coherator `adjZ`
of `Y₁ ×_{S'} Y₂`; it is `Φ_K ⊣ Φ_{K'}` by Proposition 9.3), and `G_i` compact generators of
`D_qc(Y_i)`.  Then `Φ_K` is fully faithful on `D_qc` iff `η_{G₁}` is invertible, and an
equivalence iff `η_{G₁}` and `ε_{G₂}` are invertible.

GL26 assumes the hypotheses of Lemma 10.9 (`S'` Noetherian, `f_i` proper flat, `K ∈ D^b_coh`
relatively perfect over both `Y_i`); only those stated are used (the projections are assumed
quasi-compact quasi-separated morphisms of qcqs spaces, `isQcqsHom_fst`, `isQcqsHom_snd`). -/
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf_generator [(Dqc Y₁).IsTriangulated] [(Dqc
    Y₂).IsTriangulated]
    [(Dqc (pullback f₁ f₂)).IsTriangulated] (hY₁ : IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂) (hf₁ : IsProperHom f₁)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : IsPseudoCoherent _ K.obj) (h2 : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp₁ : IsQcqsHom hZ (pullback.fst f₁ f₂)) (hp₂ : IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) {G₁ : (Dqc Y₁).FullSubcategory}
    (hG₁c : SumUniverse.IsCompactAb.{u} G₁) (hG₁ : IsPaperGenerator G₁)
    {G₂ : (Dqc Y₂).FullSubcategory} (hG₂c : SumUniverse.IsCompactAb.{u} G₂)
    (hG₂ : IsPaperGenerator G₂) :
    ((BaseChangeAdjoints.transform h08F4 h08F5 h08FA (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hp₂.qc hp₂.qs K).Full ∧
      (BaseChangeAdjoints.transform h08F4 h08F5 h08FA (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hp₂.qc hp₂.qs K).Faithful ↔
      IsIso ((transformAdj h08F4 h08F5 h08FA h0E55 (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hp₁.qc hp₁.qs hp₂ adjZ K).unit.app G₁)) ∧
    ((BaseChangeAdjoints.transform h08F4 h08F5 h08FA (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hp₂.qc hp₂.qs K).IsEquivalence ↔
      IsIso ((transformAdj h08F4 h08F5 h08FA h0E55 (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₁.qc hp₁.qs hp₂ adjZ K).unit.app G₁) ∧
        IsIso ((transformAdj h08F4 h08F5 h08FA h0E55 (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₁.qc hp₁.qs hp₂ adjZ K).counit.app G₂)) := by
  have : HasCoproducts.{u} (Dqc Y₁).FullSubcategory := h08F3 Y₁.1 Y₁.2
  have : HasCoproducts.{u} (Dqc Y₂).FullSubcategory := h08F3 Y₂.1 Y₂.2
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hFc := transform_isCompactAb h09M8 h312 h08F4 h08F5 h08IKp hPq hpt h08GK hps hft h08FA
    h08FAb h08IN hO hLE hGE hGEt hLEt hpp hZ f₁ f₂ hY₁ hY₂ hW hf₁ hp₂.qc hp₂.qs K hKpc h2
  let F := pullQc h08F4 (pullback.fst f₁ f₂) ⋙ tensorQcRight h08F5 K ⋙
    pushQc h08FA (pullback.snd f₁ f₂) hp₂.qc hp₂.qs
  let adj : F ⊣ _ := transformAdj h08F4 h08F5 h08FA h0E55 (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) hp₁.qc hp₁.qs hp₂ adjZ K
  exact ⟨(fullyFaithful_tfae adj hFc ⊤ ⊤ le_top (fun _ _ => trivial) hG₁c hG₁).out 1 4,
    (isEquivalence_tfae adj hFc ⊤ ⊤ le_top le_top (fun _ _ => trivial) (fun _ _ => trivial) hG₁c
      hG₁ hG₂c hG₂).out 1 4⟩

set_option synthInstance.maxHeartbeats 400000 in
-- instances on the triangulated subcategories `D_qc` of the fibre products
include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h08F4 h08F5 h08H4 h08IK h08IKp
  hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft h08FA h08FAb h08IN hO hLE hGE hGEt hLEt
  hpp in
/-- **Lemma 10.9** (`lem:equivalences_induced`), the three parts proved here (module docstring):
the fully faithful case; (2) ⇒ (1) for equivalences, which needs no Corollary 9.4; and the
equivalence case from Corollary 9.4.  `K` is only assumed in `D_qc` and pseudo-coherent (GL26:
`K ∈ D^b_coh`; boundedness is not used). -/
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf_core (hS' : IsNoetherianSpace hZ S') (hY₁ :
    IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K) (h1 : IsRelPerfOverFst f₁ f₂ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] ∧
    (IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
      IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) ∧
    (RightAdjointPreservesDbCohStatement B S hS →
      List.TFAE
        [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
          IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
          IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)]) := by
  have := Dqc_isTriangulated h06 Y₁
  have := Dqc_isTriangulated h06 Y₂
  have := Dqc_isTriangulated h06 (pullback f₁ f₂)
  have : HasCoproducts.{u} (Dqc Y₁).FullSubcategory := h08F3 Y₁.1 Y₁.2
  have : HasCoproducts.{u} (Dqc Y₂).FullSubcategory := h08F3 Y₂.1 Y₂.2
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hp₁ := isQcqsHom_fst hZ f₁ f₂ hY₁ hW hf₂
  have hp₂ := isQcqsHom_snd hZ f₁ f₂ hY₂ hW hf₁
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  let F := pullQc h08F4 (pullback.fst f₁ f₂) ⋙ tensorQcRight h08F5 Kq ⋙
    pushQc h08FA (pullback.snd f₁ f₂) hp₂.qc hp₂.qs
  let R := upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp₂ ⋙
    qcHom (coheratorAdj h0CR4 hZ _ hW.1 hW.2.1) Kq ⋙ pushQc h08FA (pullback.fst f₁ f₂) hp₁.qc hp₁.qs
  let adj : F ⊣ R := transformAdj h08F4 h08F5 h08FA h0E55 (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) hp₁.qc hp₁.qs hp₂ (coheratorAdj h0CR4 hZ _ hW.1 hW.2.1) Kq
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y₂
  have hFc := transform_isCompactAb h09M8 h312 h08F4 h08F5 h08IKp hPq hpt h08GK hps hft h08FA
    h08FAb h08IN hO hLE hGE hGEt hLEt hpp hZ f₁ f₂ hY₁ hY₂ hW hf₁ hp₂.qc hp₂.qs Kq hKpc h2
  have hDb : ∀ A, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ K).obj A) :=
    transformOver_preserves_dbCoh_of_isRelativelyPerfect h08F4 h08F5 h08H4 h08IK hPq h08HP h073B
        hqcs hiso hle hpt hN h08GK hps
      hft hZ f₁ f₂ hS' hf₁ hf₂ hKq hKpc h1
  obtain ⟨G₁, hG₁c, hG₁⟩ := exists_compactGenerator h06 hsuppT h0AEC h0AED h09M8 hY₁.1 hY₁.2.1
  obtain ⟨G₂, hG₂c, hG₂⟩ := exists_compactGenerator h06 hsuppT h0AEC h0AED h09M8 hY₂.1 hY₂.2.1
  have hc₁ := sumCompactObjects_eq h09M8 hY₁.1 hY₁.2.1
  have hc₂ := sumCompactObjects_eq h09M8 hY₂.1 hY₂.2.1
  let Q₁ : ObjectProperty (Dqc Y₁).FullSubcategory := fun A => DbCoh Y₁ A.obj
  let Q₂ : ObjectProperty (Dqc Y₂).FullSubcategory := fun A => DbCoh Y₂ A.obj
  have hQ₁ : sumCompactObjects.{u} (Dqc Y₁).FullSubcategory ≤ Q₁ := by
    rw [hc₁]
    exact fun A h => perf_le_dbCoh hPq h08F5 hGEt hLEt hO hY₁.1 _ h
  have hQ₂ : sumCompactObjects.{u} (Dqc Y₂).FullSubcategory ≤ Q₂ := by
    rw [hc₂]
    exact fun A h => perf_le_dbCoh hPq h08F5 hGEt hLEt hO hY₂.1 _ h
  have hFQ : ∀ A, Q₁ A → Q₂ (F.obj A) := fun A h => hDb A.obj h
  let e := transformDqcIso h08F4 h08F5 h08FA f₁ f₂ hp₂.qc hp₂.qs Kq
  have e1 : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) ↔ F.IsEquivalence :=
    (isEquivalenceOn_iff_of_iso e le_rfl le_rfl).trans
      (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property))
  have e2 : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      IsEquivalenceOn Q₁ Q₂ F :=
    isEquivalenceOn_iff_of_iso e dbCoh_le_dqc dbCoh_le_dqc
  refine ⟨?_, fun h => e1.2 (isEquivalence_of_isEquivalenceOn adj hFc hQ₁ hQ₂ (e2.1 h) hG₁c hG₁
    hG₂c hG₂), fun h94 => ?_⟩
  · have hcat := fullyFaithful_tfae adj hFc Q₁ Q₂ hQ₁ hFQ hG₁c hG₁
    have i1 : FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) ↔ F.Full ∧ F.Faithful :=
      (fullyFaithfulOn_iff_of_iso e le_rfl).trans
        (fullyFaithfulOn_iff_of_forall (fun X => X.property) (fun Y => Y.property))
    have i2 : FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
        FullyFaithfulOn Q₁ Q₂ F :=
      fullyFaithfulOn_iff_of_iso e dbCoh_le_dqc
    have i3 : FullyFaithfulOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K) ↔
        FullyFaithfulOn (sumCompactObjects.{u} (Dqc Y₁).FullSubcategory)
          (sumCompactObjects.{u} (Dqc Y₂).FullSubcategory) F := by
      rw [hc₁, hc₂]
      exact fullyFaithfulOn_iff_of_iso e (perf_le_dqc hPq)
    tfae_have 1 ↔ 2 := i1.trans ((hcat.out 1 2).trans i2.symm)
    tfae_have 1 ↔ 3 := i1.trans ((hcat.out 1 3).trans i3.symm)
    tfae_finish
  · have hRQ : ∀ A, Q₂ A → Q₁ (R.obj A) := fun A hA =>
      h94 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2 F e _ adj A hA
    have hcat := isEquivalence_tfae adj hFc Q₁ Q₂ hQ₁ hQ₂ hFQ hRQ hG₁c hG₁ hG₂c hG₂
    have i3 : IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K) ↔
        IsEquivalenceOn (sumCompactObjects.{u} (Dqc Y₁).FullSubcategory)
          (sumCompactObjects.{u} (Dqc Y₂).FullSubcategory) F := by
      rw [hc₁, hc₂]
      exact isEquivalenceOn_iff_of_iso e (perf_le_dqc hPq) (perf_le_dqc hPq)
    tfae_have 1 ↔ 2 := e1.trans ((hcat.out 1 2).trans e2.symm)
    tfae_have 1 ↔ 3 := e1.trans ((hcat.out 1 3).trans i3.symm)
    tfae_finish

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h08F4 h08F5 h08H4 h08IK h08IKp
  hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft h08FA h08FAb h08IN hO hLE hGE hGEt hLEt
  hpp in
/-- **Lemma 10.9** (`lem:equivalences_induced`), **fully faithful case**: in the setting of
`FFOrEquivOnDqcDbCohPerfTFAEStatement`, `Φ_K` is fully faithful on `D_qc` iff it restricts to a
fully faithful functor
on `D^b_coh` iff it restricts to a fully faithful functor on `Perf`.  From tagged AxiomMath inputs
and `h312` (Proposition 3.12 (3) ⇒ (1), proved in `SpacesVerified`). -/
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf_fullyFaithful (hS' : IsNoetherianSpace hZ S') (hY₁ :
    IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] :=
  (tfae_fFOrEquivOn_dqc_dbCoh_perf_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h08F4
      h08F5 h08H4
    h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft h08FA h08FAb h08IN hO hLE
    hGE hGEt hLEt hpp hZ f₁ f₂ hS' hY₁ hY₂ hf₁ hfl₁ hf₂ hfl₂ (dbCoh_le_dqc K hK) hK.2 h1 h2).1

end Main

variable (h06 : Tag06UQInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0E55 : Tag0E55Input B S hS)
  (h0CR4 : Tag0CR4Input B S hS)
  (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h08GK : Tag08GKInput B S hS) (hps : ProperFiniteTypeSupportInput B S hS)
  (hft : CoherentFiniteTypeInput B S hS)
  (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h312 h08F4 h08F5 h08H4 h08IK h08IKp
  hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft h08FA h08FAb h08IN hO hLE hGE hGEt hLEt
  hpp in
/-- **Lemma 10.9** (`lem:equivalences_induced`), as stated, from Corollary 9.4 (`h94`, used only for
"an equivalence": the right adjoint of `Φ_K` maps `D^b_coh` into `D^b_coh`; proved in
`SpacesVerified`, `rightAdjointPreservesDbCoh_unconditional`). The fully faithful case is
`tfae_fFOrEquivOn_dqc_dbCoh_perf_fullyFaithful`. -/
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf_of_rightAdjoint_dbCoh (h94 :
    RightAdjointPreservesDbCohStatement B S hS) :
    FFOrEquivOnDqcDbCohPerfTFAEStatement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hY₁ hY₂ hf₁ hfl₁ hf₂ hfl₂ K hK h1 h2 equiv => by
    have h := tfae_fFOrEquivOn_dqc_dbCoh_perf_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4
        h312 h08F4 h08F5
      h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft h08FA h08FAb h08IN
      hO hLE hGE hGEt hLEt hpp hZ f₁ f₂ hS' hY₁ hY₂ hf₁ hfl₁ hf₂ hfl₂ (dbCoh_le_dqc K hK) hK.2 h1 h2
    cases equiv
    · exact h.1
    · exact h.2.2 h94

end RelativeFM.Spaces.DescentAscent
