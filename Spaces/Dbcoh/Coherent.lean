/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.AppendixA.Support
import Spaces.Dbcoh.Inputs
import Spaces.Properness.Lemma57
import Spaces.Kernels.Basic
import Spaces.LP26.Lemma59
import Spaces.LP26.Recollement
import Spaces.RelPerfect.Bounded
import StacksFrontier.AlgebraicGeometry.Spaces.ProperBaseChange

/-!
# `D^b_coh` on Noetherian algebraic spaces: `⊗^L`, proper `Rf_*`, supports (GL26 Lemma 6.12)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.  `D^b_coh(X)` is `Spaces.DbCoh X`, the bounded
pseudo-coherent objects of `D_qc(X)` (GL26 §2.2).

## Results

* `dbCoh_iff_of_isNoetherian`: on a Noetherian `X`, `D^b_coh(X)` is the bounded objects of
  `D(𝒪_X)` with coherent cohomology sheaves, AxiomMath's `derivedCategoryBBounded isCoherent`
  (Stacks 08IK).
* `isPseudoCoherent_tensorObj`: on a Noetherian `X`, the derived tensor product of two
  pseudo-coherent objects of `D_qc(X)` is pseudo-coherent (Stacks 09J9 (2) for Noetherian
  algebraic spaces).  AxiomMath proves 09J9 only at `RingedSite.{0, 0, 0}`, which does not apply
  to the small étale site of a space, and for one perfect factor over spaces; the general case is
  proved here from the perfect case by approximation by perfect complexes (08HP), right
  `t`-exactness of `⊗^L` and 08IK: for each degree `i`, a perfect `P ⟶ F` whose cone lies in
  `D^{≤ i - a - 2}` (`E ∈ D^{≤ a}`) induces an isomorphism `Hⁱ(P ⊗^L E) ≅ Hⁱ(F ⊗^L E)`.
* `dbCoh_push_of_isProper`: for `f : Y ⟶ X` proper with `X` Noetherian,
  `Rf_* D^b_coh(Y) ⊆ D^b_coh(X)` (Stacks 08GK; the support of a coherent module on `Y` is proper
  over `X` because `f` is).
* **Lemma 6.12** (`lem:pushforward_coherent_support_is_image`), `dbCohSupported_push_of_isProper`:
  for `f : Y ⟶ X` proper with `X` Noetherian and `Z ⊆ |Y|` closed,
  `Rf_* D^b_{coh,Z}(Y) ⊆ D^b_{coh,f(Z)}(X)`.
* `isProperHom_fst`, `isProperHom_snd`, `isNoetherianSpace_of_isProperHom`: permanence.

## Rendering

* `D^b_{coh,Z}(X)` is `DbCohSupported X Z`: `D^b_coh(X)` with `Supp(E) ⊆ Z` (`Spaces.supp`, GL26
  §2.2 `sec:preliminaries_stacks_support`).
* In `dbCohSupported_push_of_isProper`, `Y` Noetherian is not assumed: it follows from `X`
  Noetherian and `f` proper (`isNoetherianSpace_of_isProperHom`).

## Inputs

`LP26.Tag08IKInput`, `LP26.Tag08HPInput`, `LP26.Tag073BInput`, `LP26.OpenSubspaceQuasiCompactInput`,
`LP26.PerfectQcohInput`, `LP26.CoherentOfIsoInput`, `LP26.Tag0AFJInput`, `Tag08F5Input`, and the
inputs of `Spaces/Dbcoh/Inputs.lean` (`TensorIsLEInput`,
`Properness.PerfectTensorPseudoCoherentInput`, `Properness.Tag08GKInput`,
`Properness.ProperFiniteTypeSupportInput`, `Properness.CoherentFiniteTypeInput`,
`ProperNoetherianInput`).  Stability of properness under base change (Stacks 04WP) and "universally
closed ⇒ closed" are AxiomMath's `isProper_isStableUnderBaseChange` and
`isClosedMap_pointsMap_of_pullback_fst_id`, in the import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Permanence of properness and Noetherianity -/

section Permanence

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- The first projection `Y₁ ×_S Y₂ ⟶ Y₁` is proper when `f₂` is (Stacks 04WP, AxiomMath's
`isProper_isStableUnderBaseChange`). -/
theorem isProperHom_fst (hf₂ : IsProperHom f₂) : IsProperHom (pullback.fst f₁ f₂) :=
  (isProper_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f₁ f₂).flip
    hf₂

/-- The second projection `Y₁ ×_S Y₂ ⟶ Y₂` is proper when `f₁` is (Stacks 04WP). -/
theorem isProperHom_snd (hf₁ : IsProperHom f₁) : IsProperHom (pullback.snd f₁ f₂) :=
  (isProper_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f₁ f₂) hf₁

/-- An algebraic space proper over a Noetherian algebraic space is Noetherian. -/
theorem isNoetherianSpace_of_isProperHom (hN : ProperNoetherianInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace hZ X) (hf : IsProperHom f) : IsNoetherianSpace hZ Y :=
  hN hZ Y.2 X.2 hX f.hom hf

/-- A proper morphism of algebraic spaces is closed on points (it is universally closed;
AxiomMath's `isClosedMap_pointsMap_of_pullback_fst_id`). -/
theorem isClosedMap_ptsMap_of_isProperHom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProperHom f) : IsClosedMap (ptsMap f) :=
  isClosedMap_pointsMap_of_pullback_fst_id B S hS f.hom (hf.2.2 X.1 X.2 (𝟙 X.1))

end Permanence

/-! ### `D^b_coh` on a Noetherian space -/

/-- AxiomMath's `D^b_Coh(𝒪_X)`: the bounded objects of `D(𝒪_X)` all of whose cohomology sheaves
are coherent (`derivedCategoryBBounded isCoherent`, the form in which Stacks 08GK is stated).
On a Noetherian space it is `DbCoh X` (`dbCoh_iff_of_isNoetherian`). -/
abbrev DbCohAx (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2)

section Noetherian

variable (h08IK : LP26.Tag08IKInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
  {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X)

include h08IK hX in
/-- **Stacks 08IK**: on a Noetherian algebraic space, `D^b_coh(X)` (bounded pseudo-coherent
objects of `D_qc(X)`) is the bounded objects of `D(𝒪_X)` with coherent cohomology sheaves. -/
theorem dbCoh_iff_of_isNoetherian (E : D B S hS X) : DbCoh X E ↔ DbCohAx X E := by
  constructor
  · rintro ⟨⟨hb, hq⟩, hpc⟩
    exact ⟨hb, fun n =>
      { toIsQuasicoherentOnSite := hq n
        toIsCoherentOnSite := ((h08IK X.1 X.2 hZ hX E hq).1 hpc).2 n }⟩
  · rintro ⟨hb, hc⟩
    have hq : Dqc X E := fun n => (hc n).toIsQuasicoherentOnSite
    exact ⟨⟨hb, hq⟩, (h08IK X.1 X.2 hZ hX E hq).2 ⟨hb.2, fun n => (hc n).toIsCoherentOnSite⟩⟩

include h08IK hX in
/-- **The derived tensor product of pseudo-coherent objects of `D_qc(X)` is pseudo-coherent**,
for `X` a Noetherian algebraic space (Stacks 09J9 (2) in this case; see the module docstring
for the proof). -/
theorem isPseudoCoherent_tensorObj (h08F5 : Tag08F5Input B S hS)
    (hPq : LP26.PerfectQcohInput B S hS) (h08HP : LP26.Tag08HPInput B S hS)
    (h073B : LP26.Tag073BInput B S hS)
    (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS) (hiso : LP26.CoherentOfIsoInput B S hS)
    (hle : TensorIsLEInput B S hS) (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
    {F E : D B S hS X} (hFq : Dqc X F) (hF : IsPseudoCoherent X F) (hEq : Dqc X E)
    (hE : IsPseudoCoherent X E) : IsPseudoCoherent X (tensorObj F E) := by
  obtain ⟨⟨a, ha⟩, -⟩ := (h08IK X.1 X.2 hZ hX E hEq).1 hE
  obtain ⟨⟨b, hb⟩, -⟩ := (h08IK X.1 X.2 hZ hX F hFq).1 hF
  have hEle : E.IsLE a := (DerivedCategory.isLE_iff E a).2 ha
  have hFle : F.IsLE b := (DerivedCategory.isLE_iff F b).2 hb
  have hTq : Dqc X (tensorObj F E) := h08F5 X F E hFq hEq
  refine (h08IK X.1 X.2 hZ hX _ hTq).2 ⟨⟨b + a, ?_⟩, fun i => ?_⟩
  · exact (DerivedCategory.isLE_iff _ _).1 (hle X F E b a)
  · -- a perfect approximation `α : P ⟶ F`, an isomorphism on `Hʲ` for `j > i - a - 1`
    obtain ⟨r, hr⟩ := h08HP hZ X.1 X.2 hX.1 hX.2.1 Set.univ isClosed_univ
      (LP26.isQuasiCompact_ι_compl hqcs h073B hZ X hX.2.1 Set.univ isClosed_univ (by simp))
    obtain ⟨P, hPperf, -, α, hα, hepi⟩ :=
      hr ⟨F, hFq⟩ (i - a - 1) ((LP26.tag08FU2 X F).1 hF _) fun _ _ => Set.subset_univ _
    obtain ⟨C, g, k, hdist⟩ := distinguished_cocone_triangle α
    have hCle : C.IsLE (i - a - 2) := by
      refine (DerivedCategory.isLE_iff _ _).2 fun j hj => ?_
      refine LP26.isZero_homology_obj₃_of_epi_of_mono _ hdist j ?_ ?_
      · change Epi ((DerivedCategory.homologyFunctor _ j).map α)
        rcases eq_or_lt_of_le (show i - a - 1 ≤ j by omega) with rfl | hlt
        · exact hepi
        · have := hα j hlt
          exact IsIso.epi_of_iso _
      · change Mono ((DerivedCategory.homologyFunctor _ (j + 1)).map α)
        have := hα (j + 1) (by omega)
        exact IsIso.mono_of_iso _
    -- tensor the triangle with `E`
    let T := smallEtaleDerivedTensorProduct B S hS X
    let _ := T.commShift_left E
    have := T.exact_left E
    have hdist' := (T.tensor.flip.obj E).map_distinguished _ hdist
    have hCE : (tensorObj C E).IsLE (i - 2) := by
      have h := @hle X C E (i - a - 2) a hCle hEle
      have e : i - a - 2 + a = i - 2 := by omega
      rwa [e] at h
    have hz := (DerivedCategory.isLE_iff _ _).1 hCE
    have hmono : Mono ((DerivedCategory.homologyFunctor _ i).map
        ((T.tensor.flip.obj E).mapTriangle.obj (Triangle.mk α g k)).mor₁) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hdist' (i - 1) i
        (by omega)).2 ((hz (i - 1) (by omega)).eq_of_src _ _)
    have hepi' : Epi ((DerivedCategory.homologyFunctor _ i).map
        ((T.tensor.flip.obj E).mapTriangle.obj (Triangle.mk α g k)).mor₁) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hdist' i).2
        ((hz i (by omega)).eq_of_tgt _ _)
    have hI : IsIso ((DerivedCategory.homologyFunctor _ i).map
        ((T.tensor.flip.obj E).mapTriangle.obj (Triangle.mk α g k)).mor₁) :=
      isIso_of_mono_of_epi _
    -- `Hⁱ(P ⊗^L E)` is coherent: `P ⊗^L E` is pseudo-coherent (`P` perfect) and in `D_qc`
    have hPE : IsPseudoCoherent X (tensorObj P E) := hpt P E hPperf hE
    have hPEq : Dqc X (tensorObj P E) := h08F5 X P E (hPq X P hPperf) hEq
    exact hiso X (asIso ((DerivedCategory.homologyFunctor _ i).map
        ((T.tensor.flip.obj E).mapTriangle.obj (Triangle.mk α g k)).mor₁))
      (((h08IK X.1 X.2 hZ hX _ hPEq).1 hPE).2 i)

end Noetherian

/-! ### Proper pushforward -/

section Push

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance 5000] modulePushforward_additive

variable (h08IK : LP26.Tag08IKInput B S hS) (h08GK : Properness.Tag08GKInput B S hS)
  (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hN : ProperNoetherianInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
  {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X)
  (hf : IsProperHom f)

include h08IK h08GK hps hft hN hX hf in
/-- **Stacks 08GK for a proper morphism**: for `f : Y ⟶ X` proper with `X` Noetherian,
`Rf_* D^b_coh(Y) ⊆ D^b_coh(X)`.  The support of each (coherent) cohomology sheaf of `E` is
proper over `X` because `f` is proper. -/
theorem dbCoh_push_of_isProper {E : D B S hS Y} (hE : DbCoh Y E) :
    DbCoh X ((push f).obj E) := by
  have hY : IsNoetherianSpace hZ Y := isNoetherianSpace_of_isProperHom hN hZ f hX hf
  have hc := (dbCoh_iff_of_isNoetherian h08IK hZ hY E).1 hE
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have hR := h08GK hZ f hf.2.1.1 hX E hc fun i => by
    have : SheafOfModules.IsCoherentOnSite
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj E) :=
      (hc.2 i).toIsCoherentOnSite
    have := hft Y ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj E)
    exact hps Y.2 X.2 f.hom hf.2.1.1 hf _
  have hD := (dbCoh_iff_of_isNoetherian h08IK hZ hX _).2 hR
  have e := ((smallEtaleDerivedModulePushforwardIso B S hS f).app E).symm
  exact ⟨Perfectness.dbqc_of_iso e hD.1, Properness.isPseudoCoherent_of_iso e hD.2⟩

/-- **`D^b_{coh,Z}(X)`** (GL26 §2.2): the objects of `D^b_coh(X)` supported on `Z ⊆ |X|`. -/
def DbCohSupported (X : AlgebraicSpaces B S hS) (Z : Set (Pts X)) :
    ObjectProperty (D B S hS X) :=
  fun E => DbCoh X E ∧ supp X E ⊆ Z

include h08IK h08GK hps hft hN hX hf in
/-- **Lemma 6.12** (`lem:pushforward_coherent_support_is_image`).  Let `f : Y ⟶ X` be a proper
morphism of algebraic spaces with `X` Noetherian and `Z ⊆ |Y|` a closed subset.  Then
`Rf_* D^b_{coh,Z}(Y) ⊆ D^b_{coh,f(Z)}(X)`.

GL26's proof: `Rf_*E ∈ D^b_coh(X)` by Stacks 08GK (`dbCoh_push_of_isProper`); `f(Z)` is closed
since `f` is proper; `Supp(E) ⊆ Z ⊆ f⁻¹(f(Z))`, so Lemma A.3 (`lem:support_for_pushforward`,
`AppendixA.push_mem_dqc_supportedOn`, for the quasi-compact quasi-separated `f`) gives
`Rf_*E ∈ D_{qc,f(Z)}(X)`.  `Y` is Noetherian since `X` is (module docstring, "Rendering").
Inputs: Stacks 08GK, 08IK, 08FA, 0AFJ, and the permanence inputs of `dbCoh_push_of_isProper`. -/
theorem dbCohSupported_push_of_isProper (h08FA : Tag08FAInput B S hS) (h0AFJ : LP26.Tag0AFJInput B S
    hS)
    {Z : Set (Pts Y)} (hZc : IsClosed Z)
    {E : D B S hS Y} (hE : DbCohSupported Y Z E) :
    DbCohSupported X (ptsMap f '' Z) ((push f).obj E) := by
  refine ⟨dbCoh_push_of_isProper h08IK h08GK hps hft hN hZ f hX hf hE.1, ?_⟩
  have hT : IsClosed (ptsMap f '' Z) := isClosedMap_ptsMap_of_isProperHom f hf Z hZc
  refine (cohomologySupportedOn_iff_supp_subset X _ _).1
    (AppendixA.push_mem_dqc_supportedOn h08FA h0AFJ f (Kernels.isQuasiCompact_of_isProper hf)
      (Kernels.isQuasiSeparated_of_isProper hf) (ptsMap f '' Z) hT E hE.1.1.2 ?_).2
  exact (cohomologySupportedOn_iff_supp_subset Y _ E).2
    (hE.2.trans (Set.subset_preimage_image _ _))

end Push

end RelativeFM.Spaces.Dbcoh
