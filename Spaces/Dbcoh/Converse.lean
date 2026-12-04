/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.Proposition68
import Spaces.BoxGeneration.NonVacuity
import Spaces.InternalHom.Pullback
import Spaces.Perfectness.Proposition
import Spaces.Statements.Main
import Spaces.Properness.Coaisle

/-!
# GL26 Proposition 6.8, (2) ⇒ (1), from Theorem 1.3 and Lemmas 5.4 and 6.1

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Proposition 6.8** (`prop:preservation_of_dbcoh`), (2) ⇒ (1): for `S` Noetherian, `f_i : Y_i ⟶ S`
proper and `E ∈ D_qc(Y₁ ×_S Y₂)` pseudo-coherent, if `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` then `E` is
`p₁`-perfect.

## What is proved

`isRelativelyPerfect_of_transformOver_preserves_dbCoh` is GL26's proof, **conditional on two results
of the paper**, each taken as a hypothesis in the form of its statement:

* `h13 : Statements.IsRelativelyPerfectTFAEStatement` — Theorem 1.3 (`thm:stacky_all_coincide`),
  used for
  (2) ⇒ (1): `p₁`-perfectness may be tested on `A ∈ D^b_coh(Y₁)`;
* `h54 : BoxGeneration.BoxObjIsCompactGeneratorQcStatement` — Lemma 5.4 (`lem:neeman2023cor5_10`):
  the box product of compact generators is a compact generator.

Lemma 5.4 as stated is proved in `SpacesVerified`.  Lemma 6.1 (`lem:boundedness_via_coaisle`) for
`Z = |X|`, used on `Y₂` and on `Y₁ ×_S Y₂`, is not a hypothesis: its statement
`ExistsIsGEIffHomShiftEqZeroStatement` is proved from `Properness.exists_isGE_iff_hom_shift_eq_zero`
(`exists_isGE_iff_forall_shift_hom_eq_zero`), and
`isRelativelyPerfect_of_transformOver_preserves_dbCoh` takes the tagged inputs of that lemma
instead.  `isRelativelyPerfect_iff_transformOver_preserves_dbCoh` assembles
`IsRelativelyPerfectFstIffPreservesDbCohStatement` from
`transformOver_preserves_dbCoh_of_isRelativelyPerfect` and
`isRelativelyPerfect_of_transformOver_preserves_dbCoh`.  **These two are not the paper's result
until the two hypotheses are discharged**; (1) ⇒ (2)
(`transformOver_preserves_dbCoh_of_isRelativelyPerfect`) is unconditional.

## The proof (GL26)

Let `G_i` be compact generators of `D_qc(Y_i)` and `A ∈ D^b_coh(Y₁)`; put `K = Lp₁^*G₁` and
`M = E ⊗^L Lp₁^*A`, which is pseudo-coherent (`isPseudoCoherent_tensorObj`), hence bounded above.
For every `t`,
`Hom((Lp₁^*G₁ ⊗^L Lp₂^*G₂)[t], M) ≅ Hom(G₂[t], R(p₂)_* R𝓗om(K, M))` (`boxHomEquiv`: symmetry of
`⊗^L`, tensor/hom, `Lp₂^* ⊣ R(p₂)_*`), and
`R𝓗om(K, M) ≅ M ⊗^L K^∨ ≅ Lp₁^*(G₁^∨ ⊗^L A) ⊗^L E` (`sheafHomPullIso`: Stacks 08JJ, Lemma 2.16
(1) in the form `Lp₁^*(G₁^∨) ≅ (Lp₁^*G₁)^∨`, `dualPullIso`, and 07A4), so that
`R(p₂)_* R𝓗om(K, M) ≅ Φ_E(G₁^∨ ⊗^L A)`.  As `G₁^∨ ⊗^L A ∈ D^b_coh(Y₁)`, the right side is in
`D^b_coh(Y₂) ⊆ D^+`; Lemma 6.1 on `Y₂` gives the vanishing of `Hom(G₂[t], -)` for `t ≫ 0`, and
Lemma 6.1 on `Y₁ ×_S Y₂` for the generator `Lp₁^*G₁ ⊗^L Lp₂^*G₂` (Lemma 5.4) gives `M ∈ D^+`.

## `ExistsIsGEIffHomShiftEqZeroStatement`

GL26 Lemma 6.1 for `Z = |X|`: for `X` quasi-compact and quasi-separated, `G` a compact generator
of `D_qc(X)` and `E ∈ D_qc(X)`, `E ∈ D^+_qc(X)` iff there is `i ≥ 0` with `Hom(G[t], E) = 0` for
`t ≥ i`.  "`E ∈ D^+`" is `∃ a, E.IsGE a` (Mathlib's `DerivedCategory.isGE_iff`), "compact
generator" is `BoxGeneration.IsCompactGeneratorQc`.  The paper's general case (`E` supported on a
closed `Z` with quasi-compact complement) is not needed here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **Lemma 6.1** (`lem:boundedness_via_coaisle`) for `Z = |X|`, the statement of the paper: for a
quasi-compact quasi-separated algebraic space `X`, a compact generator `G` of `D_qc(X)` and
`E ∈ D_qc(X)`, `E ∈ D^+_qc(X)` iff there is `i ≥ 0` such that `Hom(G[t], E) = 0` for all `t ≥ i`.
Proved, from `Properness.exists_isGE_iff_hom_shift_eq_zero`, by
`exists_isGE_iff_forall_shift_hom_eq_zero`. -/
def ExistsIsGEIffHomShiftEqZeroStatement (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS),
    IsQuasiCompactSpace B S hS X.1 → IsAbsolutelyQuasiSeparated B S hS hZ X.1 →
    ∀ G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactGeneratorQc G →
    ∀ E : D B S hS X, Dqc X E →
      ((∃ a : ℤ, E.IsGE a) ↔
        ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ g : (qcObj G)⟦t⟧ ⟶ E, g = 0)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 6.1 for `Z = |X|`, from `Properness.exists_isGE_iff_hom_shift_eq_zero` -/

section Lemma61

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

open RelativeFM.Spaces.Supported RelativeWeakApprox

/-- Maps out of a shift, read through the inclusion `ιZ : D_{qc,T}(X) ⥤ D(𝒪_X)`: every map
`H[n] ⟶ Y` in `D_{qc,T}(X)` is zero iff every map `(ιZ H)[n] ⟶ ιZ Y` in `D(𝒪_X)` is zero. -/
theorem forall_shift_hom_eq_zero_iff (X : AlgebraicSpaces B S hS) [(qcohDerived X).IsTriangulated]
    (T : Set (points B S hS X.1))
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    (H Y : DqcZ X T) (n : ℤ) :
    (∀ f : H⟦n⟧ ⟶ Y, f = 0) ↔ ∀ g : ((ιZ X T).obj H)⟦n⟧ ⟶ (ιZ X T).obj Y, g = 0 := by
  let ι := ιZ X T
  have hι := fullyFaithfulιZ X T
  constructor
  · intro h g
    have h1 := congrArg ι.map (h (hι.preimage ((ι.commShiftIso n).hom.app H ≫ g)))
    rw [hι.map_preimage, Functor.map_zero] at h1
    rw [← cancel_epi ((ι.commShiftIso n).hom.app H), h1, comp_zero]
  · intro h f
    apply ι.map_injective
    rw [Functor.map_zero, ← cancel_epi ((ι.commShiftIso n).inv.app H), comp_zero]
    exact h _

/-- **`ExistsIsGEIffHomShiftEqZeroStatement` holds**: it is
`Properness.exists_isGE_iff_hom_shift_eq_zero` (GL26 Lemma 6.1, `lem:boundedness_via_coaisle`,
proved for every closed `Z` with quasi-compact complement) at `Z = |X|`, read through the
equivalence `D_{qc,|X|}(X) ≃ D_qc(X)`.  Inputs: those of
`Properness.exists_isGE_iff_hom_shift_eq_zero` and `Supported.SupportTriangulatedInput`. -/
theorem exists_isGE_iff_forall_shift_hom_eq_zero (h08F3 : Tag08F3Input B S hS)
    (hsum : SupportedDirectSumsInput B S hS) (h0GFD : Tag0GFDInput B S hS)
    (I : StepInputs B S hS) (hPQ : Supported.PerfectQcohInput B S hS)
    (hsuppT : SupportTriangulatedInput B S hS) : ExistsIsGEIffHomShiftEqZeroStatement B S hS := by
  intro hZ X hXqc hXqs G hG E hE
  have := isTriangulated_qcohDerived I.h06 X
  have := isTriangulated_support hsuppT X Set.univ
  let G' : DqcZ X Set.univ := ⟨G, fun _ => Set.subset_univ _⟩
  let E' : DqcZ X Set.univ := ⟨⟨E, hE⟩, fun _ => Set.subset_univ _⟩
  have hGc : IsCompactObject.{u} G' :=
    (isCompactObject_iff_isCompactObject_obj (qcSupportedOn X Set.univ).ι G').2 hG.1
  have hGg : IsPaperGenerator G' := by
    intro F hF
    have h0 : IsZero ((ιZ X Set.univ).obj F) :=
      hG.2 _ F.obj.property fun n g => (forall_shift_hom_eq_zero_iff X Set.univ G' F n).1 (hF n) g
    exact IsZero.of_full_of_faithful_of_isZero (ιZ X Set.univ) F h0
  have key := Properness.exists_isGE_iff_hom_shift_eq_zero X Set.univ h08F3 hsum h0GFD I hPQ hXqc hZ
      hXqs isClosed_univ
    (by rw [Set.compl_univ]; exact isCompact_empty) G' hGc hGg E'
  have hge : (∃ a : ℤ, E.IsGE a) ↔ ∃ a : ℤ, (stdT X Set.univ).IsGE E' a :=
    exists_congr fun a => (stdT_isGE_iff X Set.univ E' a).symm
  rw [hge, key]
  exact exists_congr fun i => and_congr Iff.rfl (forall_congr' fun t =>
    imp_congr Iff.rfl (forall_shift_hom_eq_zero_iff X Set.univ G' E' t))

end Lemma61

/-! ### The dual of a perfect object and derived pullback -/

section Dual

variable {X Y : AlgebraicSpaces B S hS}

/-- `R𝓗om(G, 𝒪_X) ≅ G^∨` for `G` perfect (Stacks 08JJ at the unit, and `𝒪_X ⊗^L - ≅ id`). -/
def sheafHomUnitIsoDual (G : D B S hS X) (hG : Perf X G) : sheafHomObj G (unitD X) ≅ dual G :=
  (sheafHomIsoTensorDualRight G hG).app (unitD X) ≪≫ leftUnitIso (dual G)

/-- **`Lf^*(G^∨) ≅ (Lf^*G)^∨`** for `G` perfect: Lemma 2.16 (1)
(`lem:gortz_wedhorn_internal_hom`, Stacks 08I3 for a perfect first argument) at `𝒪`, with
`Lf^*𝒪 ≅ 𝒪`. -/
def dualPullIso (h08I3 : Tag08I3PerfectInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
    (f : Y ⟶ X) (G : D B S hS X) (hG : Perf X G) :
    (pull f).obj (dual G) ≅ dual ((pull f).obj G) :=
  haveI : IsIso (sheafHomPullbackMap f G (unitD X)) := h08I3 f G hG (unitD X)
  (pull f).mapIso (sheafHomUnitIsoDual G hG).symm ≪≫
    asIso (sheafHomPullbackMap f G (unitD X)) ≪≫
    ((sheafHom Y).obj (op ((pull f).obj G))).mapIso (pullUnitIso f) ≪≫
    sheafHomUnitIsoDual ((pull f).obj G) (hpp f G hG)

/-- **`R𝓗om(Lf^*G, E ⊗^L Lf^*A) ≅ Lf^*(G^∨ ⊗^L A) ⊗^L E`** for `G` perfect: Stacks 08JJ,
associativity and symmetry of `⊗^L`, `dualPullIso` and Stacks 07A4. -/
def sheafHomPullIso (h08I3 : Tag08I3PerfectInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
    (f : Y ⟶ X) (G A : D B S hS X) (hG : Perf X G) (E : D B S hS Y) :
    sheafHomObj ((pull f).obj G) (tensorObj E ((pull f).obj A)) ≅
      tensorObj ((pull f).obj (tensorObj (dual G) A)) E :=
  (sheafHomIsoTensorDualRight ((pull f).obj G) (hpp f G hG)).app
      (tensorObj E ((pull f).obj A)) ≪≫
    QuasiPerfect.tensorAssocIso E ((pull f).obj A) (dual ((pull f).obj G)) ≪≫
    ((tensorBraiding Y).app E).app _ ≪≫
    ((tensor Y).flip.obj E).mapIso
      (((tensorBraiding Y).app ((pull f).obj A)).app (dual ((pull f).obj G)) ≪≫
        ((tensor Y).flip.obj ((pull f).obj A)).mapIso (dualPullIso h08I3 hpp f G hG).symm ≪≫
        (RelPerfect.pullTensorIso f (dual G) A).symm)

end Dual

/-! ### Maps out of a box product -/

section Box

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- `Hom(G₂[t], R(p₂)_* R𝓗om(Lp₁^*G₁, M)) ≅ Hom((Lp₁^*G₁ ⊗^L Lp₂^*G₂)[t], M)`: the symmetry of
`⊗^L`, tensor/hom (Stacks 08J8) and `Lp₂^* ⊣ R(p₂)_*` (`BoxGeneration.homEquivPushSheafHom`). -/
def boxHomEquiv (G₁ : D B S hS Y₁) (G₂ : D B S hS Y₂) (M : D B S hS (pullback f₁ f₂)) (t : ℤ) :
    (G₂⟦t⟧ ⟶ (push (pullback.snd f₁ f₂)).obj
        (sheafHomObj ((pull (pullback.fst f₁ f₂)).obj G₁) M)) ≃
      ((boxObj f₁ f₂ G₁ G₂)⟦t⟧ ⟶ M) :=
  (homEquivPushSheafHom (pullback.snd f₁ f₂) G₂ ((pull (pullback.fst f₁ f₂)).obj G₁) M t).trans
    (((shiftFunctor (D B S hS (pullback f₁ f₂)) t).mapIso
      (((tensorBraiding _).app ((pull (pullback.fst f₁ f₂)).obj G₁)).app
        ((pull (pullback.snd f₁ f₂)).obj G₂))).symm.homCongr (Iso.refl M))

end Box

/-! ### Proposition 6.8, (2) ⇒ (1) -/

/-- **Proposition 6.8, (2) ⇒ (1)** (`prop:preservation_of_dbcoh`), **GL26's proof, conditional on
Theorem 1.3 and Lemma 5.4** (hypotheses `h13`, `h54`; module docstring); Lemma 6.1 is
`exists_isGE_iff_forall_shift_hom_eq_zero`.  Let `S'` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S'` proper and `E ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent.  If
`Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, then `E` is `p₁`-perfect. -/
theorem isRelativelyPerfect_of_transformOver_preserves_dbCoh (hZ : B.Contains (⊤_ Scheme.{u}))
    (h13 : IsRelativelyPerfectTFAEStatement B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
    (hsum : Supported.SupportedDirectSumsInput B S hS) (h0GFD : Supported.Tag0GFDInput B S hS)
    (I : Supported.StepInputs B S hS) (hPQs : Supported.PerfectQcohInput B S hS)
    (h54 : BoxObjIsCompactGeneratorQcStatement (S := S) (hS := hS) hZ)
    (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
    (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
    (h08IK : LP26.Tag08IKInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
    (h08HP : LP26.Tag08HPInput B S hS)
    (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
    (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
    (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
    (h08I3 : Tag08I3PerfectInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
    (hGEt : Perfectness.PerfectTensorGEInput B S hS)
    (hLEt : Perfectness.PerfectTensorLEInput B S hS)
    (h06 : Tag06UQInput B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
    (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
    (h09M8 : LP26.Tag09M8Input B S hS)
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hEq : Dqc _ E) (hEpc : IsPseudoCoherent _ E)
    (h2 : ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) :
    IsRelativelyPerfect (pullback.fst f₁ f₂) E := by
  have h61 := exists_isGE_iff_forall_shift_hom_eq_zero h08F3 hsum h0GFD I hPQs hsuppT
  have hY₁ : IsNoetherianSpace hZ Y₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ : IsNoetherianSpace hZ Y₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hP : IsNoetherianSpace hZ (pullback f₁ f₂) :=
    isNoetherianSpace_of_isProperHom hN hZ (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  -- Theorem 1.3, (2) ⇒ (1), for `p₁`: test on `A ∈ D^b_coh(Y₁)`
  have h21 : (∀ A : D B S hS Y₁, DbCoh Y₁ A →
      DbCoh (pullback f₁ f₂) (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A))) →
      IsRelativelyPerfect (pullback.fst f₁ f₂) E :=
    ((h13 hZ (pullback.fst f₁ f₂) hY₁ hP (isProperHom_fst hf₂) E hEq hEpc).out 2 1).1
  refine h21 fun A hA => ?_
  set M := tensorObj E ((pull (pullback.fst f₁ f₂)).obj A) with hM
  have hpA : Dqc _ ((pull (pullback.fst f₁ f₂)).obj A) := h08F4 _ A hA.1.2
  have hMq : Dqc _ M := h08F5 _ E _ hEq hpA
  have hMpc : IsPseudoCoherent _ M :=
    isPseudoCoherent_tensorObj h08IK hZ hP h08F5 hPq h08HP h073B hqcs hiso hle hpt hEq hEpc
      hpA (h08H4 _ A hA.2)
  obtain ⟨b, hb⟩ := ((h08IK _ _ hZ hP M hMq).1 hMpc).1
  -- compact generators
  obtain ⟨G₁, hG₁⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y₁ hY₁.1 hZ hY₁.2.1
  obtain ⟨G₂, hG₂⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y₂ hY₂.1 hZ hY₂.2.1
  obtain ⟨hGq, hG⟩ := h54 f₁ f₂ hS'.1 hS'.2.1 hY₁.1 hY₁.2.1 hY₂.1 hY₂.2.1 G₁ G₂ hG₁ hG₂
  have hG₁p : Perf Y₁ (qcObj G₁) := (h09M8 hZ Y₁ hY₁.1 hY₁.2.1 G₁).1 hG₁.1
  -- `G₁^∨ ⊗^L A ∈ D^b_coh(Y₁)`, hence `Φ_E(G₁^∨ ⊗^L A) ∈ D^b_coh(Y₂)`
  have hA' : DbCoh Y₁ (tensorObj (dual (qcObj G₁)) A) :=
    ⟨(Perfectness.hasFiniteFlatDimension_of_perf hPq h08F5 hGEt hLEt hY₁.1 (perf_dual hG₁p)).2 A
        hA.1,
      hpt _ A (perf_dual hG₁p) hA.2⟩
  have hΦ := h2 _ hA'
  -- `R(p₂)_* R𝓗om(Lp₁^*G₁, M) ≅ Φ_E(G₁^∨ ⊗^L A)` is bounded below
  have hN' : Dbqc Y₂ ((push (pullback.snd f₁ f₂)).obj
      (sheafHomObj ((pull (pullback.fst f₁ f₂)).obj (qcObj G₁)) M)) :=
    Perfectness.dbqc_of_iso ((push (pullback.snd f₁ f₂)).mapIso
      (sheafHomPullIso h08I3 hpp (pullback.fst f₁ f₂) (qcObj G₁) A hG₁p E)).symm hΦ.1
  obtain ⟨⟨a', -, ha', -⟩, hN'q⟩ := (Perfectness.dbqc_iff _).1 hN'
  -- Lemma 6.1 on `Y₂`, then on `Y₁ ×_S Y₂`
  obtain ⟨i, hi, hvan⟩ := (h61 hZ Y₂ hY₂.1 hY₂.2.1 G₂ hG₂ _ hN'q).1 ⟨a', ha'⟩
  obtain ⟨a, ha⟩ := (h61 hZ _ hP.1 hP.2.1 ⟨_, hGq⟩ hG M hMq).2 ⟨i, hi, fun t ht g => by
    have : Subsingleton ((qcObj G₂)⟦t⟧ ⟶ (push (pullback.snd f₁ f₂)).obj
        (sheafHomObj ((pull (pullback.fst f₁ f₂)).obj (qcObj G₁)) M)) :=
      ⟨fun x y => (hvan t ht x).trans (hvan t ht y).symm⟩
    have := (boxHomEquiv f₁ f₂ (qcObj G₁) (qcObj G₂) M t).symm.subsingleton
    exact Subsingleton.elim _ _⟩
  exact ⟨(Perfectness.dbqc_iff _).2 ⟨⟨a, b, ha, (DerivedCategory.isLE_iff M b).2 hb⟩, hMq⟩, hMpc⟩

/-- **Proposition 6.8** (`prop:preservation_of_dbcoh`), the statement of the paper, **conditional on
Theorem 1.3 and Lemma 5.4** for the implication (2) ⇒ (1)
(`isRelativelyPerfect_of_transformOver_preserves_dbCoh`); (1) ⇒ (2) is
`transformOver_preserves_dbCoh_of_isRelativelyPerfect`. -/
theorem isRelativelyPerfect_iff_transformOver_preserves_dbCoh
    (h13 : IsRelativelyPerfectTFAEStatement B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
    (hsum : Supported.SupportedDirectSumsInput B S hS) (h0GFD : Supported.Tag0GFDInput B S hS)
    (I : Supported.StepInputs B S hS) (hPQs : Supported.PerfectQcohInput B S hS)
    (h54 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
      BoxObjIsCompactGeneratorQcStatement (S := S) (hS := hS) hZ)
    (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
    (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
    (h08IK : LP26.Tag08IKInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
    (h08HP : LP26.Tag08HPInput B S hS)
    (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
    (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
    (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
    (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
    (hft : Properness.CoherentFiniteTypeInput B S hS)
    (h08I3 : Tag08I3PerfectInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
    (hGEt : Perfectness.PerfectTensorGEInput B S hS)
    (hLEt : Perfectness.PerfectTensorLEInput B S hS)
    (h06 : Tag06UQInput B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
    (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
    (h09M8 : LP26.Tag09M8Input B S hS) :
    IsRelativelyPerfectFstIffPreservesDbCohStatement B S hS := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hf₁ hf₂ E hEq hEpc
  exact ⟨fun hrel => transformOver_preserves_dbCoh_of_isRelativelyPerfect h08F4 h08F5 h08H4 h08IK
      hPq h08HP h073B hqcs hiso
      hle hpt hN h08GK hps hft hZ f₁ f₂ hS' hf₁ hf₂ hEq hEpc hrel,
    isRelativelyPerfect_of_transformOver_preserves_dbCoh hZ h13 h08F3 hsum h0GFD I hPQs (h54 hZ)
        h08F4 h08F5 h08H4 h08IK hPq h08HP
      h073B hqcs hiso hle hpt hN h08I3 hpp hGEt hLEt h06 hsuppT h0AEC h0AED h09M8 f₁ f₂ hS' hf₁ hf₂
      hEq hEpc⟩

end RelativeFM.Spaces.Dbcoh
