/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Properness.Proposition62
import Spaces.Dbcoh.Converse
import Spaces.QuasiPerfectRest.Theorem518

/-!
# GL26 Proposition 6.2: `f`-quasi-perfect implies `f`-perfect

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), **Proposition 6.2** (`prop:stacky_all_coincide`): let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces and `E ∈ D^-_coh(Y)`.  Then `E` is `f`-perfect if and only
if it is `f`-quasi-perfect; in such a case `E` has bounded cohomology.  Moreover, if `f : Y ⟶ X` is
any morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` is
pseudo-coherent, bounded above and `f`-quasi-perfect, then `E` is `f`-perfect.

## What is proved

* `isRelativelyPerfect_of_isQuasiPerfect`: the last claim of Proposition 6.2: `f` a morphism of
  quasi-compact quasi-separated algebraic spaces (`IsQcqsHom` with `X` quasi-compact) and
  `E ∈ D_qc(Y)` pseudo-coherent, bounded above and `f`-quasi-perfect.  Then `E` is `f`-perfect.
* `isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`: **Proposition 6.2, "⇐"**, as in GL26 (`f`
  proper, `X`, `Y` Noetherian, `E ∈ D^-_coh(Y)`).
* `isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`: **Proposition 6.2**, first part
  (`IsRelativelyPerfectIffIsQuasiPerfectStatement`), with
  `isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_of_perfOfTensorPointBounded` for "⇒" and the
  boundedness.

Everything is from tagged AxiomMath inputs, and, for "⇒", the statement
`PerfOfTensorPointBoundedStatement` (GL26 Proposition 3.12 (3) ⇒ (1), proved in `SpacesVerified`).

## Proof of the last claim (GL26's)

Let `A ∈ D^b_qc(X)` and `M = E ⊗^L Lf^*A ∈ D_qc(Y)`.

* `M` is bounded above: `E` is, `Lf^*` is right `t`-exact and so is `⊗^L` (Stacks 06YU).
* `M` is bounded below, by GL26 Lemma 6.1 (`lem:boundedness_via_coaisle`) for a compact generator
  `G` of `D_qc(Y)`: by Theorem 5.18 (`QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor`), with
  `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`,
  `Hom(G[t], E ⊗^L Lf^*A) ≅ Hom(Rf_*(G[t] ⊗^L K₀), A) ≅ Hom(Rf_*(G ⊗^L K₀)[t], A)`, and
  `Rf_*(G ⊗^L K₀)` is perfect (`K₀` is `f`-quasi-perfect, Lemma 5.10), hence in `D^{≤ c}` for some
  `c`, while `A ∈ D^{≥ a}`: the group vanishes for `t > c - a`.

The "⇐" of the first part is the special case `E ∈ D^-_coh(Y)`
(`isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`): `D^-_coh` enters as "pseudo-coherent and
bounded above" (Stacks 08IK).

## Non-vacuity

`Spaces/Properness/NonVacuity.lean` (`isQuasiPerfect_of_isRelativelyPerfect_nonVacuity`: Noetherian
base, `f = 𝟙` proper, `E = 0 ∈ D^-_coh`, which is `f`-perfect and `f`-quasi-perfect).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Properness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness
  RelativeFM.Spaces.RelPerfect RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Duality
  RelativeFM.Spaces.QuasiPerfect RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Converse

variable (hassoc : Mates.PullTensorAssocInput B S hS)
  (hbraid : Mates.PullTensorBraidingInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h0E55 : Tag0E55Input B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (h0A8A : Tag0A8AInput B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (htr : QcohTruncLEInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h09JB : Tag09JBInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS)
  (hpt : PerfectTensorPseudoCoherentInput B S hS)
  (hT : Mates.TensorHomDiagonalPerfectInput B S hS)
  (h08F3 : Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  (hsum : SupportedDirectSumsInput B S hS) (I : StepInputs B S hS)
  (hPQs : Supported.PerfectQcohInput B S hS) (hle : Dbcoh.TensorIsLEInput B S hS)
  {hZ : B.Contains (⊤_ Scheme.{u})}

include hassoc hbraid h08F4 h08F5 h08FA h0E55 h08IN h0CR4 h0A8A h08FAb htr hPq h09JB hGEt hpt hT
  h08F3 h09M8 hsuppT h0AEC h0GFD hsum I hPQs hle in
/-- **`f`-quasi-perfect ⇒ `f`-perfect** (GL26 Proposition 6.2, `prop:stacky_all_coincide`, last
claim): let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces
(`IsQcqsHom`: `Y` quasi-compact quasi-separated, `X` quasi-separated, `f` quasi-compact and
quasi-separated; and `X` quasi-compact), and let
`E ∈ D_qc(Y)` be pseudo-coherent, bounded above and `f`-quasi-perfect.  Then `E` is `f`-perfect:
`E ⊗^L Lf^*A ∈ D^b_qc(Y)` for every `A ∈ D^b_qc(X)`.

Proof (module docstring): bounded above directly; bounded below by Lemma 6.1 for a compact
generator `G` of `D_qc(Y)`, since `Hom(G[t], E ⊗^L Lf^*A) ≅ Hom(Rf_*(G ⊗^L K₀)[t], A)`
(Theorem 5.18) vanishes for `t ≫ 0`, `Rf_*(G ⊗^L K₀)` being perfect (Lemma 5.10). -/
theorem isRelativelyPerfect_of_isQuasiPerfect {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom hZ f) (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y}
    (hEpc : IsPseudoCoherent Y E) {b : ℤ} (hEb : E.IsLE b) (hE : IsQuasiPerfect f E) :
    IsRelativelyPerfect f E := by
  refine ⟨hE.1, fun A hA => ?_⟩
  obtain ⟨⟨a, b', hAa, hAb⟩, hAq⟩ := (Perfectness.dbqc_iff A).1 hA
  have h06 := I.h06
  have := Dqc_isTriangulated h06 Y
  -- the objects of `D_qc`
  let E' : (Dqc Y).FullSubcategory := ⟨E, hE.1⟩
  let A' : (Dqc X).FullSubcategory := ⟨A, hAq⟩
  let adjY := coheratorAdj h0CR4 hZ Y hf.srcQc hf.srcQs
  let K₀ : (Dqc Y).FullSubcategory := (qcHom adjY E').obj (dualizingQc h08FA h0E55 f hf)
  have hK₀ : IsQuasiPerfect f K₀.obj :=
    isQuasiPerfect_qcHom_dualizing h08F4 h08F5 h08FA h0E55 h08IN h0CR4 h0A8A h08FAb htr hPq h09JB
      hGEt hpt f hf hXqc adjY E' hE hEpc
  let adj := pushTensorQcHomDualizingAdjPullTensor hassoc hbraid h08F4 h08F5 h08FA h0E55 h08IN h0CR4
      h0A8A h08FAb htr hPq
    h09JB hGEt hpt hT h06 h08F3 h09M8 hsuppT h0AEC I.h0AED h0GFD f hf hXqc adjY E' hE hEpc
  have hMq : Dqc Y (tensorObj E ((pull f).obj A)) := h08F5 Y E _ hE.1 (h08F4 f A hAq)
  refine (Perfectness.dbqc_iff _).2 ⟨?_, hMq⟩
  -- bounded above
  have hpl : ((pull f).obj A).IsLE b' := isLE_smallEtaleDerivedModulePullback_obj f A b' hAb
  have hMb : (tensorObj E ((pull f).obj A)).IsLE (b + b') := hle Y E ((pull f).obj A) b b'
  -- bounded below: Lemma 6.1 for a compact generator `G` of `D_qc(Y)`
  obtain ⟨G, hG⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC I.h0AED h09M8 Y hf.srcQc hZ
    hf.srcQs
  have hGp : Perf Y (qcObj G) := (h09M8 hZ Y hf.srcQc hf.srcQs G).1 hG.1
  -- `P = Rf_*(G ⊗^L K₀)` is perfect, hence bounded above
  have hP : Perf X ((push f).obj (tensorObj (qcObj G) K₀.obj)) :=
    RingedSite.IsPerfect.of_iso _ (hK₀.2 _ hGp)
      ((push f).mapIso (((tensorBraiding Y).app K₀.obj).app (qcObj G)))
  obtain ⟨c, hc⟩ := I.hbdd hXqc _ hP
  have h61 := Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero h08F3 hsum h0GFD I hPQs hsuppT hZ Y
      hf.srcQc
    hf.srcQs G hG _ hMq
  obtain ⟨a₀, ha₀⟩ := h61.2 ⟨max 0 (c - a + 1), le_max_left _ _, fun t ht g => by
    -- `G[t]` as an object of `D_qc(Y)`, and `g` as a morphism of `D_qc(Y)`
    let Gt : (Dqc Y).FullSubcategory := ⟨(qcObj G)⟦t⟧, (Dqc Y).le_shift t _ G.property⟩
    -- the source of the adjunct is `P[t] ∈ D^{≤ c - t}`
    let _ : (push f).CommShift ℤ := push_commShift' f
    have e : (push f).obj (tensorObj ((qcObj G)⟦t⟧) K₀.obj) ≅
        ((push f).obj (tensorObj (qcObj G) K₀.obj))⟦t⟧ :=
      (push f).mapIso ((((tensor Y).flip.obj K₀.obj).commShiftIso t).app (qcObj G)) ≪≫
        ((push f).commShiftIso t).app _
    have hc' : DerivedCategory.TStructure.t.IsLE
        ((push f).obj (tensorObj (qcObj G) K₀.obj)) c := hc
    have h₁ : (((push f).obj (tensorObj (qcObj G) K₀.obj))⟦t⟧).IsLE (c - t) :=
      DerivedCategory.TStructure.t.isLE_shift _ c t (c - t) (by omega)
    have h₂ : ((push f).obj (tensorObj ((qcObj G)⟦t⟧) K₀.obj)).IsLE (c - t) :=
      DerivedCategory.TStructure.t.isLE_of_iso e.symm (c - t)
    have hsub : ∀ φ ψ : (tensorQcRight h08F5 K₀ ⋙ pushQc h08FA f hf.qc hf.qs).obj Gt ⟶ A',
        φ = ψ := fun φ ψ => by
      refine ObjectProperty.hom_ext _ ?_
      have hlt : c - t < a := by have := le_max_right 0 (c - a + 1); omega
      rw [DerivedCategory.TStructure.t.zero_of_isLE_of_isGE φ.hom (c - t) a hlt h₂ hAa,
        DerivedCategory.TStructure.t.zero_of_isLE_of_isGE ψ.hom (c - t) a hlt h₂ hAa]
    have hg : (ObjectProperty.homMk g : Gt ⟶ (pullQc h08F4 f ⋙ tensorQc h08F5 E').obj A') =
        ObjectProperty.homMk 0 :=
      (adj.homEquiv Gt A').symm.injective (hsub _ _)
    exact congrArg (fun φ => φ.hom) hg⟩
  exact ⟨a₀, b + b', ha₀, hMb⟩

/-! ### Proposition 6.2 -/

variable (h08IK : Tag08IKInput B S hS)

include hassoc hbraid h08F4 h08F5 h08FA h0E55 h08IN h0CR4 h0A8A h08FAb htr hPq h09JB hGEt hpt hT
  h08F3 h09M8 hsuppT h0AEC h0GFD hsum I hPQs hle h08IK in
/-- **Proposition 6.2, "⇐"** (`prop:stacky_all_coincide`): for a proper morphism `f : Y ⟶ X` of
Noetherian algebraic spaces and `E ∈ D^-_coh(Y)`, if `E` is `f`-quasi-perfect then `E` is
`f`-perfect.  From tagged AxiomMath inputs only.  As in GL26, this is the special case of the
last claim (`isRelativelyPerfect_of_isQuasiPerfect`); `D^-_coh` enters as "pseudo-coherent and
bounded above" (Stacks 08IK). -/
theorem isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh (hZ : B.Contains (⊤_ Scheme.{u})) {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f)
    {E : D B S hS Y} (hE : DminusCoh Y E) (hq : IsQuasiPerfect f E) :
    IsRelativelyPerfect f E := by
  obtain ⟨b, hb⟩ := hE.1
  exact isRelativelyPerfect_of_isQuasiPerfect hassoc hbraid h08F4 h08F5 h08FA h0E55 h08IN h0CR4
    h0A8A h08FAb htr hPq h09JB hGEt hpt hT h08F3 h09M8 hsuppT h0AEC h0GFD hsum I hPQs hle f
    ⟨hY.1, hY.2.1, hX.2.1, hf.2.1.2, isQuasiSeparated_of_isSeparated B S hS hf.1⟩ hX.1
    (isPseudoCoherent_of_dminusCoh h08IK hZ hY hE) ((DerivedCategory.isLE_iff E b).2 hb) hq

variable (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h08GK : Tag08GKInput B S hS) (hps : ProperFiniteTypeSupportInput B S hS)
  (hft : CoherentFiniteTypeInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hLEt : PerfectTensorLEInput B S hS)

include hassoc hbraid h08F4 h08F5 h08FA h0E55 h08IN h0CR4 h0A8A h08FAb htr hPq h09JB hGEt hpt hT
  h08F3 h09M8 hsuppT h0AEC h0GFD hsum I hPQs hle h08IK h312 h08GK hps hft hO hLE hGE hLEt in
/-- **Proposition 6.2** (`prop:stacky_all_coincide`), first part, as stated in GL26
(`IsRelativelyPerfectIffIsQuasiPerfectStatement`; the last claim is
`isRelativelyPerfect_of_isQuasiPerfect`): for a proper morphism `f : Y ⟶ X` of Noetherian algebraic
spaces and `E ∈ D^-_coh(Y)`, `E` is `f`-perfect iff it is `f`-quasi-perfect, and then
`E ∈ D^b_coh(Y)`. "⇒" and the boundedness:
`isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_of_perfOfTensorPointBounded` (Lemma 5.7; `h312`,
GL26 Proposition 3.12 (3) ⇒ (1), is proved in `SpacesVerified`).  "⇐":
`isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`.  Otherwise tagged AxiomMath inputs only. -/
theorem isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh :
    IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS) := by
  intro hZ Y X f hX hY hf E hE
  have hmp := isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_of_perfOfTensorPointBounded h312 h08IK
      h08GK hps hft hpt h08FA h08F5
    h08FAb hPq h08IN hO hLE hGE hGEt hLEt hZ f hX hY hf hE
  exact ⟨⟨fun h => (hmp h).1, isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh hassoc hbraid h08F4
      h08F5 h08FA h0E55 h08IN
    h0CR4 h0A8A h08FAb htr hPq h09JB hGEt hpt hT h08F3 h09M8 hsuppT h0AEC h0GFD hsum I hPQs hle
    h08IK hZ f hX hY hf hE⟩,
    fun h => (hmp h).2⟩

end Converse

end RelativeFM.Spaces.Properness
