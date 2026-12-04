/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.Corollary94
import Spaces.BaseChangeAdjoints.Transform
import Spaces.Reflexive.Involution
import Spaces.Duality.NonVacuity
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FinitePresentation

/-!
# GL26 Propositions 9.3 and 9.6 from Lemma 9.2; the "in particular" clause of 9.3 from Lemma 5.15

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9,
**Proposition 9.3** (`prop:right_adjoint_pullback`), last sentence: the kernel
`K' = 𝐑𝓗om(K, (f'₁)^!𝒪_{Y₂})` of the right adjoint of `Φ_K` is a bounded pseudo-coherent complex.

## What is proved

* `baseChangeTransformAdjOfRelativeDualBaseChange`: **Proposition 9.3**
  (`prop:right_adjoint_pullback`) on the fibered square `(t', g'₁, f'₁, t₂)` of Setup 2.20, from
  **Lemma 9.2** (`RelativeDualBaseChangeStatement`, proved as
  `isIso_relativeDualBaseChange_of_pullbackCompactGenerator` from Lemma A.7 and Lemma 5.7,
  `Lemma92.lean`) and the proved **Proposition 5.12**
  (`QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect`):
  `baseChangeTransformAdjOfIsIso` with both premises discharged.  The geometric hypotheses are those
  under which Lemma 9.2 applies, together with `L(t')^*K` being `g'₁`-quasi-perfect (GL26: from
  Theorem 6.16, `thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`, and Proposition
  6.2, `thm:stacky_all_coincide`), which is a hypothesis here, as in
  `baseChangeTransformLeftAdjOfIsIso`.
* `baseChangeTransformLeftAdjOfRelativeDualBaseChange`: **Proposition 9.6**
  (`prop:left_adjoint_pullback`) from
  Lemma 9.2 (`RelativeDualBaseChangeStatement`): `baseChangeTransformLeftAdjOfIsIso` with `θ_K`
  invertible by Lemma 9.2.
* `rightAdjointPreservesDbCoh_of_upperShriekCoherent`: **Corollary 9.4**
  (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`) from Lemma 5.15 (and
  Lemma 5.3 (3)): `rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel` with
  `rightAdjointKernelBoundedPseudoCoherentStatement_of_upperShriekCoherent`.
* `rightAdjointKernelBoundedPseudoCoherentStatement_of_upperShriekCoherent`: the clause at `t = 1`,
  `RightAdjointKernelBoundedPseudoCoherentStatement`
(`Corollary94.lean`), from
* **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`,
  `Reflexive.UpperShriekPreservesDplusCohStatement`, proved in `SpacesVerified`,
  `Duality.upperShriekPreservesDplusCohStatement_holds`), and
* **Lemma 5.3, claim (3)** (`lem:quasi-perfect_bounded`,
  `Reflexive.IsPseudoCoherentSheafHomObjUpperTimesStatement`), proved in `SpacesVerified`
  (`isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`, whose binders these are) but not in
  `Spaces`.

## Proof

GL26's ("the second claim follows from Lemmas 5.15 and 5.3").  Put `p = f'₁ : Y₁ ×_S Y₂ ⟶ Y₂`,
proper (Stacks 04WP), between Noetherian spaces, hence separated of finite presentation (Stacks
06G4, AxiomMath's `isFinitePresentation_of_isFiniteType`).  `K` is `p`-quasi-perfect (Proposition
6.2, `Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`, and Stacks 08IK).  With the
trivial compactification `p = p ∘ 𝟙`, Lemma 2.22 gives `p^×𝒪 ≅ p^!𝒪`, which lies in `D^+_coh` by
Lemma 5.15 (`𝒪_{Y₂}` is coherent, Stacks 07UB).  Lemma 5.3 (2) and (3) give
`R𝓗om(K, p^×𝒪) ∈ D^b_coh`, and Lemma 2.11 (the counit of the coherator is invertible on `D_qc`)
carries this to `𝐑𝓗om(K, p^×𝒪)`.

## Inputs

Tagged AxiomMath inputs only (those of Lemmas 2.22, 5.3 (2), Proposition 6.2, Stacks 08IK,
`Dbcoh.ProperNoetherianInput`, `LP26.CoherentOfIsoInput`, `LP26.CoherentOfIsZeroInput`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A proper morphism of algebraic spaces with Noetherian target and source is a 1-morphism of
`(Sp/S)_{Noeth,sep,fp}`: proper morphisms are separated and of finite type, and a quasi-separated
morphism of finite type into a locally Noetherian space is of finite presentation (Stacks 06G4,
AxiomMath's `isFinitePresentation_of_isFiniteType`). -/
theorem isNoethSepFpHom_of_isProperHom (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hY : IsNoetherianSpace hZ Y)
    (hX : IsNoetherianSpace hZ X) (hf : IsProperHom f) : IsNoethSepFpHom hZ f :=
  ⟨hY, hX, hf.1, isFinitePresentation_of_isFiniteType B S hS Y.2 X.2 f.hom hX.2.2 hf.2.1
    (isQuasiSeparated_of_isSeparated B S hS hf.1)⟩

variable (h08FA : Tag08FAInput B S hS) (h08F4 : Tag08F4Input B S hS) (h0E55 : Tag0E55Input B S hS)
  (hqcs : LP26.QuasiCompactSourceInput B S hS)
  (hN : ProperNoetherianInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (hcoi : LP26.CoherentOfIsoInput B S hS) (hcoz : LP26.CoherentOfIsZeroInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (h08F5 : Tag08F5Input B S hS)
  (h0A8A : Tag0A8AInput B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (htr : QuasiPerfect.QcohTruncLEInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (h09MB : LP26.Tag09MBInput B S hS) (hbd : LP26.PerfectBoundedAboveInput B S hS)
  (h0GFH : QuasiPerfect.Tag0GFHInput B S hS) (h0GFI : QuasiPerfect.Tag0GFIInput B S hS)
  (h04NX : Duality.Tag04NXInput B S hS) (h073B : LP26.Tag073BInput B S hS)
  (hcounit : LP26.OpenImmersionCounitInput B S hS)
  (hres : LP26.EtaleRestrictionSupportInput B S hS)
  (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (hEDS : LP26.EDSOfComplSubsetInput B S hS) (h08GGu : LP26.Tag08GGUnitInput B S hS)
  (hdisj : LP26.PullbackDisjointInput B S hS) (h0AFJ : LP26.Tag0AFJInput B S hS)

include h08F4 hqcs h08IKp h62 hcoi hcoz hO h08F5 h0A8A h08FAb htr hPq h09M8 h09MB hbd h0GFH
  h0GFI h04NX h073B hcounit hres hsuppT hEDS h08GGu hdisj h0AFJ in
/-- **The relative dual of a relatively perfect pseudo-coherent object is in `D^b_coh`** (GL26,
proofs of Propositions 9.3 and 9.6: "follows from Lemmas 5.15 and 5.3"): for `p : W ⟶ X` proper
between Noetherian algebraic spaces and `E ∈ D_qc(W)` pseudo-coherent and `p`-perfect,
`𝐑𝓗om(E, p^×𝒪_X) ∈ D^b_coh(W)` (`𝐑𝓗om` for any coherator `adjW`, Lemma 2.11).

Proof (module docstring): `p^×𝒪 ≅ p^!𝒪` (Lemma 2.22) lies in `D^+_coh` (Lemma 5.15, `h515`);
`E` is `p`-quasi-perfect (Proposition 6.2); Lemma 5.3 (2) and (3) (`h53`). -/
theorem dbCoh_qcHom_upperTimes_structure
    (h515 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
      Reflexive.UpperShriekPreservesDplusCohStatement hZ h08FA h08F4 h0E55 hqcs)
    (h53 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
      Reflexive.IsPseudoCoherentSheafHomObjUpperTimesStatement hZ h08FA h0E55 hO)
    {hZ : B.Contains (⊤_ Scheme.{u})} {W X : AlgebraicSpaces B S hS} (p : W ⟶ X)
    (hX : IsNoetherianSpace hZ X) (hW : IsNoetherianSpace hZ W) (hpp : IsProperHom p)
    (hp : IsQcqsHom hZ p) {Q : D B S hS W ⥤ (Dqc W).FullSubcategory} (adjW : (Dqc W).ι ⊣ Q)
    (E : (Dqc W).FullSubcategory) (hEpc : IsPseudoCoherent W E.obj)
    (hErp : IsRelativelyPerfect p E.obj) :
    DbCoh W ((qcHom adjW E).obj ((upperTimes h08FA h0E55 p hp).obj
      (QuasiPerfectRest.structureQcObj X))).obj := by
  have hpN := isNoethSepFpHom_of_isProperHom hZ hW hX hpp
  let c := Compactification.ofIsProper p hpp
  -- `p^×𝒪 ≅ p^!𝒪` (Lemma 2.22) lies in `D^+_coh` (Lemma 5.15)
  obtain ⟨e⟩ := nonempty_upperTimes_iso_upperShriek_of_isProperHom h08FA h08F4 h0E55 hqcs h04NX
      h073B hcounit hres hsuppT hEDS h08GGu
    hdisj h0AFJ hpN hpp c
  let O := QuasiPerfectRest.structureQcObj X
  let ω := (upperTimes h08FA h0E55 p hp).obj O
  have hω : Coherence.DplusCoh _ ω.obj :=
    Reflexive.dplusCoh_of_iso hcoi ((Dqc _).ι.mapIso (e.app O)).symm
      (h515 hZ hpN c O (Reflexive.structureQcObj_mem_dplusCoh hcoi hcoz hZ hX))
  -- `E` is `p`-quasi-perfect (Proposition 6.2, Stacks 08IK)
  have hqp : IsQuasiPerfect p E.obj :=
    (h62 hZ _ hX hW hpp E.obj (dminusCoh_of_isPseudoCoherent h08IKp hZ hW E.property hEpc)).1.1 hErp
  -- `R𝓗om(E, p^×𝒪) ∈ D^b_coh` (Lemma 5.3 (2), (3))
  have hDb : Dbqc _ (sheafHomObj E.obj ω.obj) :=
    QuasiPerfect.dbqc_sheafHomObj_upperTimes_structureSheafQc h08FA h0E55 h08F5 h0A8A h08FAb htr hPq
        h09M8 h09MB hbd h0GFH
      h0GFI hO p hp hX.1 hqp hEpc
  have hDpc : IsPseudoCoherent _ (sheafHomObj E.obj ω.obj) := h53 hZ p hp hX.1 hqp hEpc hW hω.2
  -- Lemma 2.11: `i𝐑𝓗om(E, p^×𝒪) ≅ R𝓗om(E, p^×𝒪)`
  let ε := @asIso _ _ _ _ (adjW.counit.app (sheafHomObj E.obj ω.obj))
    (isIso_counit_app_of_mem adjW hDb.2)
  exact ⟨Perfectness.dbqc_of_iso ε.symm hDb, isPseudoCoherent_of_iso ε.symm hDpc⟩

include h08F4 hqcs hN h08IKp h62 hcoi hcoz hO h08F5 h0A8A h08FAb htr hPq h09M8 h09MB hbd h0GFH
  h0GFI h04NX h073B hcounit hres hsuppT hEDS h08GGu hdisj h0AFJ in
/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), **"in particular" clause at `t = 1`**
(`RightAdjointKernelBoundedPseudoCoherentStatement`), from **Lemma 5.15** (`h515`) and Lemma 5.3,
claim (3) (`h53`),
both proved in `SpacesVerified`: for `K ∈ D_qc(Y₁ ×_S Y₂)` pseudo-coherent and relatively perfect
over `Y₂`, `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` is bounded and pseudo-coherent
(`dbCoh_qcHom_upperTimes_structure` for `f'₁`). -/
theorem rightAdjointKernelBoundedPseudoCoherentStatement_of_upperShriekCoherent
    (h515 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
      Reflexive.UpperShriekPreservesDplusCohStatement hZ h08FA h08F4 h0E55 hqcs)
    (h53 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
      Reflexive.IsPseudoCoherentSheafHomObjUpperTimesStatement hZ h08FA h0E55 hO) :
    RightAdjointKernelBoundedPseudoCoherentStatement h08FA h0E55 := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hf₁ _ hf₂ _ K hKpc hKrp hp Q adjZ
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  exact dbCoh_qcHom_upperTimes_structure h08FA h08F4 h0E55 hqcs h08IKp h62 hcoi hcoz hO h08F5
    h0A8A h08FAb htr hPq h09M8 h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hsuppT hEDS h08GGu
    hdisj h0AFJ h515 h53 (pullback.snd f₁ f₂) hY₂ hW (isProperHom_snd hf₁) hp adjZ K hKpc hKrp

section Corollary94

variable (hassoc : Mates.PullTensorAssocInput B S hS)
  (hbraid : Mates.PullTensorBraidingInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hT : Mates.TensorHomDiagonalPerfectInput B S hS)
  (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (h09JB : QuasiPerfect.Tag09JBInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (hosqc : LP26.OpenSubspaceQuasiCompactInput B S hS) (hle : TensorIsLEInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)

include hassoc hbraid h08IN hT h06 h08F3 h0AEC h0AED h0CR4 h09JB hGEt hpt h08IK h08H4 h08HP
  hosqc hle h08GK hps hft h08F4 hqcs hN h08IKp h62 hcoi hcoz hO h08F5 h0A8A h08FAb htr hPq h09M8
  h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hsuppT hEDS h08GGu hdisj h0AFJ in
/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`) from
**Lemma 5.15** (`h515`) and Lemma 5.3, claim (3) (`h53`), both proved in `SpacesVerified`:
`rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel` with the "in particular" clause of
Proposition 9.3 given by
`rightAdjointKernelBoundedPseudoCoherentStatement_of_upperShriekCoherent`. -/
theorem rightAdjointPreservesDbCoh_of_upperShriekCoherent
    (h515 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
      Reflexive.UpperShriekPreservesDplusCohStatement hZ h08FA h08F4 h0E55 hqcs)
    (h53 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
      Reflexive.IsPseudoCoherentSheafHomObjUpperTimesStatement hZ h08FA h0E55 hO) :
    RightAdjointPreservesDbCohStatement B S hS :=
  rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel (hassoc := hassoc) (hbraid := hbraid)
      (h08F4 := h08F4) (h08F5 := h08F5)
    (h08FA := h08FA) (h08IN := h08IN) (h0E55 := h0E55) (hT := hT) (h0A8A := h0A8A) (h06 := h06)
    (h08F3 := h08F3) (h09M8 := h09M8) (hsuppT := hsuppT) (h0AEC := h0AEC) (h0AED := h0AED)
    (hPq := hPq) (h0CR4 := h0CR4) (h08FAb := h08FAb) (htr := htr) (h09JB := h09JB) (hGEt := hGEt)
    (hpt := hpt) (h08IK := h08IK) (h08IKp := h08IKp) (h08H4 := h08H4) (h08HP := h08HP)
    (h073B := h073B) (hqcs := hosqc) (hiso := hcoi) (hle := hle) (h08GK := h08GK)
    (hps := hps) (hft := hft) (hN := hN) (h62 := h62)
    (rightAdjointKernelBoundedPseudoCoherentStatement_of_upperShriekCoherent h08FA h08F4 h0E55 hqcs
        hN h08IKp h62 hcoi hcoz hO h08F5 h0A8A
      h08FAb htr hPq h09M8 h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hsuppT hEDS h08GGu hdisj
      h0AFJ h515 h53)

end Corollary94

/-! ### Propositions 9.3 and 9.6 from Lemma 9.2 -/

section Cube

variable {hZ : B.Contains (⊤_ Scheme.{u})}
  (hassoc : Mates.PullTensorAssocInput B S hS) (hbraid : Mates.PullTensorBraidingInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hT : Mates.TensorHomDiagonalPerfectInput B S hS)
  (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (h09JB : QuasiPerfect.Tag09JBInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h0GFD : Supported.Tag0GFDInput B S hS)

variable {Y X X' Y' W : Mates.Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (sq : IsPullback g'.hom f'.hom f.hom g.hom)
  (hθ : IsIso ((Mates.dqcPullPushData hZ h08F4 h08FA).theta (Mates.commSq_of_isPullback sq)))
  {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
  {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')
  (q : Y' ⟶ W) (K : (Dqc Y.obj).FullSubcategory)

include hT h0A8A h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0CR4 in
/-- **Proposition 9.3** (`prop:right_adjoint_pullback`) from **Lemma 9.2** (`h92`) and the proved
Proposition 5.12.  On the fibered square `g' = t' : Y' ⟶ Y`, `f' = g'₁ : Y' ⟶ X'`, `f = f'₁`,
`g = t₂` of Setup 2.20 (`Y = Y₁ ×_S Y₂`, `X = Y₂`, `Y' = Y₁ ×_S Y₂ ×_S T`, `X' = Y₂ ×_S T`), with
`q = g'₂ : Y' ⟶ W = Y₁ ×_S T`: let the four spaces be Noetherian, `f` proper and flat, `g`
quasi-affine, `K ∈ D^b_coh(Y)` `f`-perfect (relatively perfect over `Y₂`) and `L(t')^*K`
`g'₁`-quasi-perfect.  Then, with `K' := 𝐑𝓗om(K, f^×𝒪_X)`,

`Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'} = (A ↦ R(g'₂)_*(L(t')^*K' ⊗^L L(g'₁)^*A))`

on `D_qc`.  GL26 derives the quasi-perfectness of `L(t')^*K` from `K` pseudo-coherent and
relatively perfect over `Y₂` (Theorem 6.16 and Proposition 6.2); here it is a hypothesis. -/
def baseChangeTransformAdjOfRelativeDualBaseChange (h92 : RelativeDualBaseChangeStatement h08F4
    h08FA h0E55)
    (hXN : IsNoetherianSpace hZ X.obj) (hYN : IsNoetherianSpace hZ Y.obj)
    (hX'N : IsNoetherianSpace hZ X'.obj) (hY'N : IsNoetherianSpace hZ Y'.obj)
    (hfp : IsProperHom f.hom) (hfl : IsFlatHom f.hom)
    (hg : Statements.IsQuasiAffineHom g.hom) (hK : DbCoh Y.obj K.obj)
    (hKrp : IsRelativelyPerfect f.hom K.obj)
    (hK' : IsQuasiPerfect f'.hom ((pullQc h08F4 g'.hom).obj K).obj) :
    transform h08F4 h08F5 h08FA q.hom f'.hom (Mates.isQcqsHom f').qc (Mates.isQcqsHom f').qs
        ((pullQc h08F4 g'.hom).obj K) ⊣
      pullQc h08F4 f'.hom ⋙ tensorQc h08F5 ((pullQc h08F4 g'.hom).obj
        ((qcHom adjY K).obj ((Mates.upperTimes h08FA h0E55 f).obj
          (QuasiPerfectRest.structureQcObj X.obj)))) ⋙
        pushQc h08FA q.hom (Mates.isQcqsHom q).qc (Mates.isQcqsHom q).qs :=
  let adjX' := coheratorAdj h0CR4 hZ X'.obj X'.property.1 X'.property.2
  baseChangeTransformAdjOfIsIso hassoc hbraid h08F4 h08F5 h08FA h08IN h0E55 sq hθ adjY adjY' q K
    (h92 hZ sq hXN hYN hX'N hY'N hfp hfl hg hθ adjY adjY' K hK hKrp)
    (fun A => by
      have := QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect (hassoc :=
          hassoc) (hbraid := hbraid)
        (h08F4 := h08F4) (h08F5 := h08F5) (h08FA := h08FA) (h0E55 := h0E55) (h08IN := h08IN)
        (hT := hT) (h0A8A := h0A8A) (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8)
        (hsuppT := hsuppT) (h0AEC := h0AEC) (h0AED := h0AED) (hPq := hPq) f'.hom
        (Mates.isQcqsHom f') X'.property.1 adjY' adjX' ((pullQc h08F4 g'.hom).obj K) hK'
        (QuasiPerfectRest.structureQcObj X'.obj)
      exact NatIso.isIso_app_of_isIso (QuasiPerfectRest.tensorComparisonQcNatTrans hassoc hbraid
        h08F4 h08F5 h08FA h08IN f'.hom h0E55 (Mates.isQcqsHom f') adjY'
        ((pullQc h08F4 g'.hom).obj K) (QuasiPerfectRest.structureQcObj X'.obj)) A)

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`) from **Lemma 9.2** (`h92`):
`baseChangeTransformLeftAdjOfIsIso` with `θ_K` invertible by Lemma 9.2.  On the fibered square
`g' = t' : Y' ⟶ Y`, `f' = g'₂ : Y' ⟶ X'`, `f = f'₂ : Y ⟶ X`, `g = t₁ : X' ⟶ X` of Setup 2.20
(`Y = Y₁ ×_S Y₂`, `X = Y₁`, `X' = Y₁ ×_S T`), with `q = g'₁ : Y' ⟶ W = Y₂ ×_S T`: let the four
spaces be Noetherian, `f` proper and flat, `g` quasi-affine, `K ∈ D^b_coh(Y)` `f`-perfect
(relatively perfect over `Y₁`), and `L(t')^*K` pseudo-coherent and `f'`-quasi-perfect.  Then, with
`K' := 𝐑𝓗om(K, f^×𝒪_X)`, `Φ_{L(t')^*K'} ⊣ Φ_{L(t')^*K}` on `D_qc`.  GL26 derives the last two
conditions from `K` pseudo-coherent and relatively perfect over `Y₁` (Stacks 08H4,
`Dbcoh.isRelPerfOverFst_baseChangeKernel`, Lemma 5.7); here they are hypotheses, as in
`baseChangeTransformLeftAdjOfIsIso`. -/
def baseChangeTransformLeftAdjOfRelativeDualBaseChange (h92 : RelativeDualBaseChangeStatement h08F4
    h08FA h0E55)
    (hXN : IsNoetherianSpace hZ X.obj) (hYN : IsNoetherianSpace hZ Y.obj)
    (hX'N : IsNoetherianSpace hZ X'.obj) (hY'N : IsNoetherianSpace hZ Y'.obj)
    (hfp : IsProperHom f.hom) (hfl : IsFlatHom f.hom)
    (hg : Statements.IsQuasiAffineHom g.hom) (hK : DbCoh Y.obj K.obj)
    (hKrp : IsRelativelyPerfect f.hom K.obj)
    (hK' : IsQuasiPerfect f'.hom ((pullQc h08F4 g'.hom).obj K).obj)
    (hKpc' : IsPseudoCoherent Y'.obj ((pullQc h08F4 g'.hom).obj K).obj) :
    transform h08F4 h08F5 h08FA q.hom f'.hom (Mates.isQcqsHom f').qc (Mates.isQcqsHom f').qs
        ((pullQc h08F4 g'.hom).obj
          ((qcHom adjY K).obj ((Mates.upperTimes h08FA h0E55 f).obj
            (QuasiPerfectRest.structureQcObj X.obj)))) ⊣
      pullQc h08F4 f'.hom ⋙ tensorQc h08F5 ((pullQc h08F4 g'.hom).obj K) ⋙
        pushQc h08FA q.hom (Mates.isQcqsHom q).qc (Mates.isQcqsHom q).qs :=
  baseChangeTransformLeftAdjOfIsIso (hassoc := hassoc) (hbraid := hbraid) (h08F4 := h08F4) (h08F5 :=
      h08F5)
    (h08FA := h08FA) (h08IN := h08IN) (h0E55 := h0E55) (h0CR4 := h0CR4) (h0A8A := h0A8A)
    (h08FAb := h08FAb) (htr := htr) (hPq := hPq) (h09JB := h09JB) (hGEt := hGEt) (hpt := hpt)
    (hT := hT) (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8) (hsuppT := hsuppT) (h0AEC := h0AEC)
    (h0AED := h0AED) (h0GFD := h0GFD) sq hθ adjY adjY' q K
    (h92 hZ sq hXN hYN hX'N hY'N hfp hfl hg hθ adjY adjY' K hK hKrp) hK' hKpc'

end Cube

end RelativeFM.Spaces.BaseChangeAdjoints
