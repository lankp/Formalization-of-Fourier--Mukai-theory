/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.Proposition512
import Spaces.QuasiPerfectRest.StructureQc
import Spaces.QuasiPerfectRest.Zero
import Spaces.QuasiPerfectRest.BidualityPush

/-!
# GL26 Proposition 5.16

Guisado Villalgordo–Lank (GL26), §5, **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`):
for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`
`f`-quasi-perfect, the canonical morphism

`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)`

is an isomorphism.  **Proved** (`isIso_bidualNu_of_isQuasiPerfect`; the special case with `f`
proper, the spaces Noetherian and `E` pseudo-coherent, is `isIsoBidualNuStatement_holds`).

## The canonical morphism

`bidualNu`: with `ω = f^×𝒪_X` and `M = 𝐑𝓗om(E, ω)`, the morphism corresponding to the identity of
`M` under `Hom(E, 𝐑𝓗om(M, ω)) ≅ Hom(E ⊗ M, ω) ≅ Hom(M ⊗ E, ω) ≅ Hom(M, 𝐑𝓗om(E, ω))` (GL26's
definition: tensor/hom, the switch, tensor/hom).  `𝐑𝓗om` is the internal Hom of `D_qc(Y)`
(`qcHom adjY`, a coherator `adjY` of `Y`, Lemma 2.11), with the adjunction
`- ⊗^L K ⊣ 𝐑𝓗om(K, -)` (`tensorQcRightQcHomAdj`); the switch is the symmetry of Stacks 0FPT
(`braidQc_hom_app`).

## Proof (GL26's)

* `Rf_*(- ⊗^L P)` reflects isomorphisms of `D_qc(Y)` for a compact generator `P`
  (`isIso_of_isIso_pushTensor`: the cone of a morphism whose image is invertible is sent to zero,
  hence is zero by Lemma 5.13).  So `ν` is invertible as soon as `Rf_*(ν ⊗^L P)` is
  (`isIso_bidualNu_of_isQuasiPerfect_of_isIso_pushTensor`).
* `Rf_*(ν ⊗^L P)` is invertible for `P` perfect (`prop516PushStatement`): the categorical theorem
  `isIso_map_whiskerLeft_of_biduality` (`BidualityPush.lean`) for `Lf^* ⊣ Rf_* ⊣ f^×` on `D_qc`,
  with `P` and `Rf_*(P ⊗^L E)` dualizable because perfect (Stacks 0FPV; `E` is `f`-quasi-perfect).
  It replaces GL26's two identifications (`ν_E ⊗ P ≅ ν_{E ⊗ P}`, and `Rf_*ν_{E ⊗ P}` as the
  biduality morphism of `Rf_*(E ⊗ P)` up to Lemma 5.9) by the universal property of internal Homs.

## Implementation notes

More general than the manuscript: GL26 takes `f` a morphism of quasi-compact quasi-separated
algebraic spaces; the Lean `f` satisfies `IsQcqsHom` (`Y` quasi-compact quasi-separated, `X`
quasi-separated, `f` quasi-compact quasi-separated), so `X` need not be quasi-compact. The proof
uses compact generators of `D_qc(Y)` only.

## Inputs

AxiomMath theorems only, as tagged inputs already in the tree: those of Lemma 5.13 (`Tag06UQInput`,
`SupportTriangulatedInput`, `Tag0AEDInput`, `Tag0GFDInput`, `LP26.Tag09M8Input`,
`LP26.PerfectQcohInput`), Stacks 09IY through `exists_isCompactGeneratorQc` (`Tag0AECInput`), those
of `isIso_tensorComparisonQc_of_perf` (`Mates.PullTensorAssocInput`,
`Mates.PullTensorBraidingInput`, `Mates.TensorHomDiagonalPerfectInput`, `Tag0A8AInput`,
`Tag08F4Input`, `BaseChange.Tag08INInput`), `Tag08F5Input`, `Tag08FAInput`, `Duality.Tag0E55Input`.

## Non-vacuity

`isIso_bidualNu_zero` (the zero object is `f`-quasi-perfect); `IsQcqsHom` and coherators exist for
`f = 𝟙` on an affine space (`isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`,
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h0E55 : Tag0E55Input B S hS)

/-! ### The canonical morphism `ν` -/

section Nu

variable {hZ : B.Contains (⊤_ Scheme.{u})} {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
  (hf : IsQcqsHom hZ f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)

/-- `ω = f^×𝒪_X ∈ D_qc(Y)`. -/
def dualizingQc : (Dqc Y).FullSubcategory :=
  (upperTimes h08FA h0E55 f hf).obj (structureQcObj X)

/-- **The canonical morphism of Proposition 5.16** (`prop:ballard_quasi_perfect_involution`)
`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, ω), ω)`, `ω = f^×𝒪_X`: the adjunct, for
`- ⊗^L M ⊣ 𝐑𝓗om(M, -)` with `M = 𝐑𝓗om(E, ω)`, of `E ⊗^L M ≅ M ⊗^L E ⟶ ω` (the symmetry of `⊗^L`
followed by the evaluation, the counit of `- ⊗^L E ⊣ 𝐑𝓗om(E, -)`); i.e. the morphism corresponding
to the identity of `M` under GL26's chain of adjunctions. -/
def bidualNu (E : (Dqc Y).FullSubcategory) :
    E ⟶ (qcHom adjY ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf))).obj
      (dualizingQc h08FA h0E55 f hf) :=
  (tensorQcRightQcHomAdj h08F5 adjY ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf))).homEquiv
    E (dualizingQc h08FA h0E55 f hf)
    ((braidQc h08F5 E).hom.app _ ≫
      (tensorQcRightQcHomAdj h08F5 adjY E).counit.app (dualizingQc h08FA h0E55 f hf))

end Nu

/-! ### `Rf_*(- ⊗^L P)` reflects isomorphisms -/

section Conservative

variable (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)

include h06 hsuppT h0AED h0GFD h09M8 hPq in
/-- **`Rf_*(- ⊗^L P)` reflects isomorphisms** (GL26, proof of Proposition 5.16, from Lemma 5.13
`lem:zero_iff_pushforward_zero`): for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated
algebraic spaces and `P` a compact generator of `D_qc(Y)`, a morphism `g` of `D_qc(Y)` is invertible
if `Rf_*(g ⊗^L P)` is.  The cone of `g` is sent to the cone of `Rf_*(g ⊗^L P)`, which is zero, so it
is zero by Lemma 5.13. -/
theorem isIso_of_isIso_pushTensor (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (P : (Dqc Y).FullSubcategory) (hP : IsCompactGeneratorQc (Y := Y) P)
    {A A' : (Dqc Y).FullSubcategory} (g : A ⟶ A')
    (h : IsIso ((tensorQcRight h08F5 P ⋙ pushQc h08FA f hf.qc hf.qs).map g)) : IsIso g := by
  have := Dqc_isTriangulated h06 X
  have := Dqc_isTriangulated h06 Y
  obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle g
  have hΦ := (tensorQcRight h08F5 P ⋙ pushQc h08FA f hf.qc hf.qs).map_distinguished _ hT
  have h₀ : IsZero ((tensorQcRight h08F5 P ⋙ pushQc h08FA f hf.qc hf.qs).obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ hΦ).2 h
  have hD : IsZero ((push f).obj (tensorObj Z.obj (qcObj P))) := (Dqc X).ι.map_isZero h₀
  have hZ₀ : IsZero Z := IsZero.of_full_of_faithful_of_isZero (Dqc Y).ι Z
    ((isZero_iff_isZero_push_tensorObj h06 hsuppT h0AED h0GFD h09M8 hPq hZ f hf P hP Z.obj
        Z.property).2 hD)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ₀

end Conservative

/-! ### Proposition 5.16 from the pushed-forward step -/

section Main

variable (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)

variable (hZ : B.Contains (⊤_ Scheme.{u})) in
/-- **The pushed-forward step of Proposition 5.16** (`prop:ballard_quasi_perfect_involution`;
proved as `prop516PushStatement`): for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated
algebraic spaces, `E ∈ D_qc(Y)` `f`-quasi-perfect and `P ∈ D_qc(Y)` perfect, `Rf_*(ν_E ⊗^L P)` is an
isomorphism.  GL26: `ν_E ⊗ P ≅ ν_{E ⊗ P}`, and `Rf_*(ν_{E ⊗ P})` is, up to the isomorphisms of
Lemma 5.9, the biduality morphism of the perfect object `Rf_*(E ⊗ P)`. -/
def IsIsoPushTensorBidualNuStatement : Prop :=
  ∀ {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (_hE : IsQuasiPerfect f E.obj)
    (P : (Dqc Y).FullSubcategory) (_hP : Perf Y P.obj),
    IsIso ((tensorQcRight h08F5 P ⋙ pushQc h08FA f hf.qc hf.qs).map
      (bidualNu h08F5 h08FA h0E55 f hf adjY E))

variable {hZ : B.Contains (⊤_ Scheme.{u})} in
include h06 hsuppT h0AEC h0AED h0GFD h09M8 hPq in
/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`) **from its pushed-forward step**
`IsIsoPushTensorBidualNuStatement` (proved, `prop516PushStatement`;
`isIso_bidualNu_of_isQuasiPerfect`): for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated
algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect, the canonical morphism
`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)` is an isomorphism. -/
theorem isIso_bidualNu_of_isQuasiPerfect_of_isIso_pushTensor
    (hpush : IsIsoPushTensorBidualNuStatement h08F5
    h08FA h0E55 hZ)
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj) :
    IsIso (bidualNu h08F5 h08FA h0E55 f hf adjY E) := by
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y hf.srcQc hZ
    hf.srcQs
  exact isIso_of_isIso_pushTensor h08F5 h08FA h06 hsuppT h0AED h0GFD h09M8 hPq hZ f hf
    (P : (Dqc Y).FullSubcategory) hP _
    (hpush f hf adjY E hE P ((isCompactAb_iff_perf h09M8 hf.srcQc hf.srcQs P).1
      ((Stacks.isCompactObject_iff_sumUniverse_isCompactAb (P : (Dqc Y).FullSubcategory)).1 hP.1)))

variable (hZ : B.Contains (⊤_ Scheme.{u})) in
/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`), special case (proper,
Noetherian, pseudo-coherent; statement): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect and pseudo-coherent.  Then the canonical
morphism `ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)` (`bidualNu`, with the internal Hom of `D_qc(Y)` for
any coherator `adjY`) is an isomorphism.  `hf : IsQcqsHom hZ f` is the argument through which `f^×`
is defined (Stacks 0E55); it follows from the other hypotheses.  GL26's statement is
`isIso_bidualNu_of_isQuasiPerfect`. -/
def IsIsoBidualNuStatement : Prop :=
  ∀ {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (_hfp : Statements.IsProperHom f) (_hY : Statements.IsNoetherianSpace hZ Y)
    (_hX : Statements.IsNoetherianSpace hZ X) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (_hE : IsQuasiPerfect f E.obj)
    (_hEpc : IsPseudoCoherent Y E.obj),
    IsIso (bidualNu h08F5 h08FA h0E55 f hf adjY E)

variable {hZ : B.Contains (⊤_ Scheme.{u})} in
include h06 hsuppT h0AEC h0AED h0GFD h09M8 hPq in
/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`), special case (proper,
Noetherian, pseudo-coherent; `IsIsoBidualNuStatement`) from `IsIsoPushTensorBidualNuStatement`
(proved, `prop516PushStatement`): the specialization of
`isIso_bidualNu_of_isQuasiPerfect_of_isIso_pushTensor`, which does not use properness, Noetherianity
or pseudo-coherence. -/
theorem isIsoBidualNuStatement_of_isIso_pushTensor (hpush : IsIsoPushTensorBidualNuStatement h08F5
    h08FA h0E55 hZ) :
    IsIsoBidualNuStatement h08F5 h08FA h0E55 hZ :=
  fun f hf _ _ _ _ adjY E hE _ =>
    isIso_bidualNu_of_isQuasiPerfect_of_isIso_pushTensor h08F5 h08FA h0E55 h06 hsuppT h0AEC h0AED
        h0GFD h09M8 hPq hpush f hf adjY E
      hE

end Main

/-! ### The pushed-forward step -/

section Push

open CategoryTheory.MonoidalCategory

variable (h08F4 : Tag08F4Input B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
  (hassoc : Mates.PullTensorAssocInput B S hS) (hbraid : Mates.PullTensorBraidingInput B S hS)
  (hT : Mates.TensorHomDiagonalPerfectInput B S hS) (h0A8A : Tag0A8AInput B S hS)

/-- The symmetry `braidQc` of `⊗^L` on `D_qc` is the braiding of the symmetric monoidal structure
`symmetricDqc` (both are the commutativity constraint of Stacks 0FPT). -/
theorem braidQc_hom_app {X : AlgebraicSpaces B S hS} (E M : (Dqc X).FullSubcategory) :
    letI := Mates.monoidalDqc X h08F5
    letI := (Mates.symmetricDqc X h08F5).toBraidedCategory
    (braidQc h08F5 E).hom.app M = (β_ E M).hom := by
  let _ := Mates.monoidalDqc X h08F5
  let _ := (Mates.symmetricDqc X h08F5).toBraidedCategory
  apply ObjectProperty.hom_ext
  change ((tensorBraiding X).hom.app E.obj).app M.obj =
    (@BraidedCategory.braiding (D B S hS X) _ (Mates.monoidalD X)
      (Mates.symmetricD X).toBraidedCategory E.obj M.obj).hom
  rw [Mates.braiding_symmetricD]
  rfl

set_option maxRecDepth 8000 in
/-- `ν` is the biduality morphism: `ν ▷ 𝐑𝓗om(E, ω)` followed by the evaluation of
`𝐑𝓗om(𝐑𝓗om(E, ω), ω)` is the braiding followed by the evaluation of `𝐑𝓗om(E, ω)`. -/
theorem bidualNu_whiskerRight_counit {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) :
    letI := Mates.monoidalDqc Y h08F5
    letI := (Mates.symmetricDqc Y h08F5).toBraidedCategory
    bidualNu h08F5 h08FA h0E55 f hf adjY E ▷ (qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf) ≫
        (tensorQcRightQcHomAdj h08F5 adjY ((qcHom adjY E).obj
          (dualizingQc h08FA h0E55 f hf))).counit.app (dualizingQc h08FA h0E55 f hf) =
      (β_ E ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf))).hom ≫
        (tensorQcRightQcHomAdj h08F5 adjY E).counit.app (dualizingQc h08FA h0E55 f hf) := by
  let _ := Mates.monoidalDqc Y h08F5
  let _ := (Mates.symmetricDqc Y h08F5).toBraidedCategory
  rw [← braidQc_hom_app h08F5]
  have h := ((tensorQcRightQcHomAdj h08F5 adjY ((qcHom adjY E).obj
    (dualizingQc h08FA h0E55 f hf))).homEquiv E (dualizingQc h08FA h0E55 f hf)).symm_apply_apply
      ((braidQc h08F5 E).hom.app _ ≫
        (tensorQcRightQcHomAdj h08F5 adjY E).counit.app (dualizingQc h08FA h0E55 f hf))
  rw [Adjunction.homEquiv_counit] at h
  exact h

set_option maxRecDepth 8000 in
variable (hZ : B.Contains (⊤_ Scheme.{u})) in
include h08F4 h08IN hassoc hbraid hT h0A8A in
/-- **The pushed-forward step of Proposition 5.16** (`prop:ballard_quasi_perfect_involution`):
`Rf_*(ν_E ⊗^L P)` is an isomorphism for `E` `f`-quasi-perfect and `P` perfect.  The categorical
theorem `isIso_map_whiskerLeft_of_biduality` (`BidualityPush.lean`) for the monoidal adjunctions
`Lf^* ⊣ Rf_* ⊣ f^×` on `D_qc` (Stacks 08IN for the projection maps), with `P` and
`Rf_*(P ⊗^L E)` dualizable because perfect (Stacks 0FPV, `exactPairingDqc`; `Rf_*(E ⊗^L P)` is
perfect because `E` is `f`-quasi-perfect), and the symmetry of `⊗^L` to pass from `P ⊗^L ν` to
`ν ⊗^L P`. -/
theorem prop516PushStatement : IsIsoPushTensorBidualNuStatement h08F5 h08FA h0E55 hZ := by
  intro Y X f hf Q adjY E hE P hP
  let _ := Mates.monoidalDqc X h08F5
  let _ := Mates.monoidalDqc Y h08F5
  let _ := (Mates.symmetricDqc X h08F5).toBraidedCategory
  let _ := (Mates.symmetricDqc Y h08F5).toBraidedCategory
  let hbr := Mates.pullQcBraided hassoc hbraid h08F4 h08F5 f
  let _ : (pullQc h08F4 f).Monoidal := hbr.toMonoidal
  have : ∀ (I : (Dqc Y).FullSubcategory) (L : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (QuasiPerfect.pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs) I L) :=
    isIso_projectionMapRight hassoc hbraid h08F4 h08F5 h08FA h08IN f hf.qc hf.qs
  have : ∀ (K : (Dqc Y).FullSubcategory) (Z : (Dqc X).FullSubcategory),
      IsIso (MonoidalProjectionFormula.projectionFormulaMap
        (QuasiPerfect.pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs) K Z) :=
    isIso_projectionFormulaMap _
  let _ := Mates.exactPairingDqc hT h08F5 h0A8A P hP
  have hK : Perf X ((pushQc h08FA f hf.qc hf.qs).obj ((tensorQc h08F5 P).obj E)).obj :=
    RingedSite.IsPerfect.of_iso _ (hE.2 P.obj hP)
      ((push f).mapIso (((tensorBraiding Y).app E.obj).app P.obj))
  let _ : ExactPairing ((pushQc h08FA f hf.qc hf.qs).obj (P ⊗ E)) (Mates.dualQc h0A8A _ hK) :=
    Mates.exactPairingDqc hT h08F5 h0A8A _ hK
  have key := isIso_map_whiskerLeft_of_biduality
    (QuasiPerfect.pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs)
    (upperTimesAdj h08FA h0E55 f hf) P (Mates.dualQc h0A8A P hP)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj h08F5 adjY E) _)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj h08F5 adjY _) _)
    (bidualNu h08F5 h08FA h0E55 f hf adjY E)
    (bidualNu_whiskerRight_counit h08F5 h08FA h0E55 f hf adjY E) (Mates.dualQc h0A8A _ hK)
  have hnat := (braidQc h08F5 P).hom.naturality (bidualNu h08F5 h08FA h0E55 f hf adjY E)
  have : (tensorQcRight h08F5 P).map (bidualNu h08F5 h08FA h0E55 f hf adjY E) =
      inv ((braidQc h08F5 P).hom.app E) ≫ (tensorQc h08F5 P).map
        (bidualNu h08F5 h08FA h0E55 f hf adjY E) ≫ (braidQc h08F5 P).hom.app _ := by
    rw [hnat, IsIso.inv_hom_id_assoc]
  change IsIso ((pushQc h08FA f hf.qc hf.qs).map
    ((tensorQcRight h08F5 P).map (bidualNu h08F5 h08FA h0E55 f hf adjY E)))
  rw [this, Functor.map_comp, Functor.map_comp]
  have : IsIso ((pushQc h08FA f hf.qc hf.qs).map
      ((tensorQc h08F5 P).map (bidualNu h08F5 h08FA h0E55 f hf adjY E))) := key
  infer_instance

end Push

/-! ### Proposition 5.16 -/

section Final

variable (h08F4 : Tag08F4Input B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
  (hassoc : Mates.PullTensorAssocInput B S hS) (hbraid : Mates.PullTensorBraidingInput B S hS)
  (hT : Mates.TensorHomDiagonalPerfectInput B S hS) (h0A8A : Tag0A8AInput B S hS)
  (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)

variable {hZ : B.Contains (⊤_ Scheme.{u})} in
include h08F4 h08IN hassoc hbraid hT h0A8A h06 hsuppT h0AEC h0AED h0GFD h09M8 hPq in
/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`).  Let `f : Y ⟶ X` be a morphism
of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect.  Then the
canonical morphism `ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)` (`bidualNu`, with the internal Hom of
`D_qc(Y)` for any coherator `adjY`) is an isomorphism.  As stated in GL26, with `X` not assumed
quasi-compact (module docstring); the special case (proper, Noetherian, pseudo-coherent)
is `isIsoBidualNuStatement_holds`. -/
theorem isIso_bidualNu_of_isQuasiPerfect {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom
    hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj) :
    IsIso (bidualNu h08F5 h08FA h0E55 f hf adjY E) :=
  isIso_bidualNu_of_isQuasiPerfect_of_isIso_pushTensor h08F5 h08FA h0E55 h06 hsuppT h0AEC h0AED
      h0GFD h09M8 hPq
    (prop516PushStatement h08F5 h08FA h0E55 h08F4 h08IN hassoc hbraid hT h0A8A hZ) f hf adjY E hE

variable (hZ : B.Contains (⊤_ Scheme.{u})) in
include h08F4 h08IN hassoc hbraid hT h0A8A h06 hsuppT h0AEC h0AED h0GFD h09M8 hPq in
/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`), special case
(`IsIsoBidualNuStatement`: `f` proper, `X` and `Y` Noetherian, `E` `f`-quasi-perfect and
pseudo-coherent). -/
theorem isIsoBidualNuStatement_holds : IsIsoBidualNuStatement h08F5 h08FA h0E55 hZ :=
  isIsoBidualNuStatement_of_isIso_pushTensor h08F5 h08FA h0E55 h06 hsuppT h0AEC h0AED h0GFD h09M8
      hPq
    (prop516PushStatement h08F5 h08FA h0E55 h08F4 h08IN hassoc hbraid hT h0A8A hZ)

open ZeroObject in
variable {hZ : B.Contains (⊤_ Scheme.{u})} in
include h08F4 h08IN hassoc hbraid hT h0A8A h06 hsuppT h0AEC h0AED h0GFD h09M8 hPq in
/-- **Non-vacuity of Proposition 5.16** (CLAUDE.md, step 5): the zero object is `f`-quasi-perfect,
so `isIso_bidualNu_of_isQuasiPerfect` applies to it; together with
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity` (a morphism `𝟙` of a
quasi-compact quasi-separated affine space satisfying `IsQcqsHom`, with a coherator), all its
hypotheses are met. -/
theorem isIso_bidualNu_zero {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q) :
    IsIso (bidualNu h08F5 h08FA h0E55 f hf adjY ⟨0, Dqc_of_isZero (isZero_zero _)⟩) :=
  isIso_bidualNu_of_isQuasiPerfect h08F5 h08FA h0E55 h08F4 h08IN hassoc hbraid hT h0A8A h06 hsuppT
      h0AEC h0AED
    h0GFD h09M8 hPq f hf adjY _ (isQuasiPerfect_of_isZero f (isZero_zero _))

end Final

end RelativeFM.Spaces.QuasiPerfectRest
