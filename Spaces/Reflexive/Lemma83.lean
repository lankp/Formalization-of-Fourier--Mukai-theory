/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Reflexive.Pullback
import Spaces.Conservative.Flat
import Spaces.PerfectLocality.Inputs
import Spaces.RelPerfect.Locality

/-!
# GL26 Lemma 8.3 (`lem:derived_reflexive_by_covers`): derived reflexivity is étale local

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §8,
**Lemma 8.3**: let `X` be a Noetherian algebraic space and `E, A ∈ D^b_coh(X)` such that `E` and
`R𝓗om(E, A)` are bounded pseudo-coherent complexes.  The following are equivalent:
1. `E` is derived `A`-reflexive;
2. there exists an isomorphism `E ⟶ R𝓗om(R𝓗om(E, A), A)`;
3. `Ls^*E` is derived `Ls^*A`-reflexive for every étale morphism `s : Y ⟶ X` from a scheme;
4. there exists an étale presentation `s : Y ⟶ X` such that `Ls^*E` is derived
   `Ls^*A`-reflexive.

Moreover, if `A ≅ B`, `E` is derived `A`-reflexive iff it is derived `B`-reflexive.

## What is proved

* `tfae_isDerivedReflexive_pull`: **(1) ⟺ (3) ⟺ (4)**, as stated.
* `IsDerivedReflexive.nonempty_iso` (`Spaces/Reflexive/Basic.lean`): **(1) ⇒ (2)**.
* `isDerivedReflexive_iff_of_iso` (`Spaces/Reflexive/Basic.lean`): **the last claim**, for every
  algebraic space and every `E`.
* `tfae_isDerivedReflexive_nonempty_iso_pull`: the full equivalence (1) ⟺ (2) ⟺ (3) ⟺ (4), given
  **(2) ⇒ (1)**, which is stated as `IsDerivedReflexiveOfNonemptyIsoBidualStatement` and proved in
  `SpacesVerified` (`isDerivedReflexive_of_nonempty_iso_bidual`; the full lemma as printed is
  `tfae_isDerivedReflexive_nonempty_iso_pull_unconditional`).

## Proof

GL26's.  (1) ⇒ (3): pull the isomorphism back along `s`; by Stacks 08JB via 04LX
(`EtalePullbackSheafHomInput`) and the compatibility of the canonical morphism with pullback
(`pull_map_reflexMap_comp`), `Ls^*δ_E` is invertible iff `δ_{Ls^*E}` is
(`isIso_pull_map_reflexMap_iff`); `Ls^*` preserves pseudo-coherence (Stacks 08H4,
`PerfectLocality.PseudoCoherentPullbackInput`) and, `s` being flat, boundedness
(`Hⁱ(Ls^*E) ≅ s^*Hⁱ(E)`, `Conservative.homologyPullIsoOfIsFlat`), and
`R𝓗om(Ls^*E, Ls^*A) ≅ Ls^*R𝓗om(E, A)`.  (3) ⇒ (4): an affine étale presentation exists since `X` is
quasi-compact (Stacks 03H6, `RelPerfect.exists_affine_etale_chart`).  (4) ⇒ (1): `Ls^*δ_E` is
invertible, and `s` is faithfully flat, so `δ_E` is invertible by **Lemma 2.14**
(`Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`): its source `E` and its target
`R𝓗om(R𝓗om(E, A), A)` lie in `D_qc(X)`, the latter by Stacks 0A8A (`R𝓗om(E, A)` pseudo-coherent,
`A ∈ D^+_qc(X)`).

GL26 argues (2) ⇒ (3) and (4) ⇒ (1) through (2) ⇒ (1); here (1) ⇒ (3) and (4) ⇒ (1) are direct,
and neither uses that `X` is Noetherian except (3) ⇒ (4) (quasi-compactness).

## (2) ⇒ (1)

GL26 deduces it from Avramov–Iyengar–Lipman, *Reflexivity and rigidity for complexes, II*,
Proposition 1.3.3, a finiteness argument: given any isomorphism `E ≅ E^{††}` (`(-)^† = R𝓗om(-, A)`),
`δ_{E^†}` is a split monomorphism `E^† ⟶ E^{†††} ≅ E^†`, and a split-mono endomorphism of a
pseudo-coherent object of `D(X)` on a quasi-compact space is an isomorphism. The last step needs
module-level finiteness on an affine étale chart (finite-dimensional derived fibres at residue
fields and the derived Nakayama lemma); AxiomMath's tools for it
(`exists_isBoundedAboveFiniteFree_etaleModulePullback_iso`,
`Spaces/PseudoCoherent/AmplitudeFieldPoints.lean`) have `MilnorPatching.Relative` in their import
closure. The proof is in `SpacesVerified` (`isDerivedReflexive_of_nonempty_iso_bidual`), made
directly on `X`: the
triangle identity makes `δ_{E^†}` a split monomorphism, and a split monomorphism `P ⟶ Q` with
`Q ≅ P` and `P` with coherent cohomology is invertible (cancellation of finite modules on an affine
étale chart).

## Rendering

* "A scheme `Y` with an étale morphism to `X`" is an object `U` of the big fppf site with a
  morphism `s : h_U ⟶ X` of algebraic spaces (`yonedaSpace`), `s` étale (AxiomMath's `IsEtale`);
  an étale presentation is such an `s` that is moreover surjective (`IsSurjective`).
* "Noetherian" is `Statements.IsNoetherianSpace`; `D^b_coh(X)` is `Spaces.DbCoh`.

## Assumptions

Tagged AxiomMath inputs: `Mates.PullTensorBraidingInput`, `EtalePullbackSheafHomInput`
(`Spaces/Reflexive/Inputs.lean`); `PerfectLocality.PseudoCoherentPullbackInput`;
`Conservative.FlatPullbackExactInput`, `Conservative.FlatPullbackSupportInput`,
`LP26.SupportEmptyInput`, `Spaces.Tag06UQInput` (Lemma 2.14); `Spaces.Tag0A8AInput`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Flat pullback and bounded pseudo-coherence -/

section Pull

variable (hex : Conservative.FlatPullbackExactInput B S hS)
  (hpc : PerfectLocality.PseudoCoherentPullbackInput B S hS)

include hex in
/-- Flat pullback preserves boundedness of cohomology (`Hⁱ(Lf^*E) ≅ f^*Hⁱ(E)`). -/
theorem isBounded_pull_of_isFlat {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsFlatHom f)
    {E : D B S hS X} (h : DerivedCategoryB.IsBounded E) :
    DerivedCategoryB.IsBounded ((pull f).obj E) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have := Conservative.modulePullback_additive' f
  exact ⟨⟨a, fun i hi => ((modulePullback B S hS f).map_isZero (ha i hi)).of_iso
      (Conservative.homologyPullIsoOfIsFlat hex f hf i E)⟩,
    ⟨b, fun i hi => ((modulePullback B S hS f).map_isZero (hb i hi)).of_iso
      (Conservative.homologyPullIsoOfIsFlat hex f hf i E)⟩⟩

include hex hpc in
/-- Flat pullback preserves bounded pseudo-coherence (Stacks 08H4 for pseudo-coherence). -/
theorem IsBoundedPseudoCoherent.pull {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) {E : D B S hS X} (h : IsBoundedPseudoCoherent E) :
    IsBoundedPseudoCoherent ((pull f).obj E) :=
  ⟨isBounded_pull_of_isFlat hex f hf h.1, hpc f E h.2⟩

variable (hbr : Mates.PullTensorBraidingInput B S hS) (het : EtalePullbackSheafHomInput B S hS)

include hex hpc hbr het in
/-- **Lemma 8.3, (1) ⇒ (3)**: derived reflexivity is preserved by pullback along an étale
morphism. -/
theorem IsDerivedReflexive.pull {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) {E A : D B S hS X} (h : IsDerivedReflexive E A) :
    IsDerivedReflexive ((pull f).obj E) ((pull f).obj A) := by
  have hfl : IsFlatHom f := isFlat_of_isEtale B S hS hf
  have := h.isIso_reflexMap
  have : IsIso (sheafHomPullbackMap f E A) := het f hf _ _
  exact ⟨(isIso_pull_map_reflexMap_iff hbr het f hf E A).1 inferInstance,
    h.boundedPseudoCoherent.pull hex hpc f hfl,
    (h.boundedPseudoCoherent_sheafHom.pull hex hpc f hfl).of_iso
      (asIso (sheafHomPullbackMap f E A))⟩

variable (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS) (h06UQ : Tag06UQInput B S hS)
  (h0A8A : Tag0A8AInput B S hS)

include hbr het hex hsupp hempty h06UQ h0A8A in
/-- **Lemma 8.3, (4) ⇒ (1)**: for an étale surjective `s : Y ⟶ X`, `E ∈ D_qc(X)`,
`A ∈ D^+_qc(X)`, and `E`, `R𝓗om(E, A)` bounded pseudo-coherent, if `Ls^*E` is derived
`Ls^*A`-reflexive then `E` is derived `A`-reflexive (Lemma 2.14). -/
theorem isDerivedReflexive_of_pull {X Y : AlgebraicSpaces B S hS} (s : Y ⟶ X)
    (hs : IsEtale B S hS s.hom) (hsurj : IsSurjective B S hS s.hom) {E A : D B S hS X}
    (hE : Dqc X E) (hA : DplusQc X A) (hEb : IsBoundedPseudoCoherent E)
    (hDb : IsBoundedPseudoCoherent (sheafHomObj E A))
    (h : IsDerivedReflexive ((pull s).obj E) ((pull s).obj A)) : IsDerivedReflexive E A := by
  have := h.isIso_reflexMap
  have hpull := (isIso_pull_map_reflexMap_iff hbr het s hs E A).2 inferInstance
  have hDD : Dqc X (sheafHomObj (sheafHomObj E A) A) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent h0A8A hDb.2 hA
  exact ⟨Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective hex hsupp hempty h06UQ s
      (isFlat_of_isEtale B S hS hs)
    hsurj (reflexMap E A) hE hDD hpull, hEb, hDb⟩

end Pull

/-! ### Lemma 8.3 -/

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (hbr : Mates.PullTensorBraidingInput B S hS) (het : EtalePullbackSheafHomInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hpc : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS) (h06UQ : Tag06UQInput B S hS)
  (h0A8A : Tag0A8AInput B S hS)

include hbr het hex hpc hsupp hempty h06UQ h0A8A in
/-- **Lemma 8.3** (`lem:derived_reflexive_by_covers`), (1) ⟺ (3) ⟺ (4).  Let `X` be a Noetherian
algebraic space and `E, A ∈ D^b_coh(X)` such that `E` and `R𝓗om(E, A)` are bounded pseudo-coherent.
The following are equivalent:
1. `E` is derived `A`-reflexive;
3. `Ls^*E` is derived `Ls^*A`-reflexive for every étale morphism `s : Y ⟶ X` from a scheme;
4. there is an étale presentation `s : Y ⟶ X` such that `Ls^*E` is derived `Ls^*A`-reflexive.

Condition (2) is `tfae_isDerivedReflexive_nonempty_iso_pull`. -/
theorem tfae_isDerivedReflexive_pull {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) {E A
    : D B S hS X}
    (hE : DbCoh X E) (hA : DbCoh X A) (hEb : IsBoundedPseudoCoherent E)
    (hDb : IsBoundedPseudoCoherent (sheafHomObj E A)) :
    List.TFAE
      [IsDerivedReflexive E A,
        ∀ (U : BigFppfOver B S hS) (s : yonedaSpace B S hS U ⟶ X), IsEtale B S hS s.hom →
          IsDerivedReflexive ((pull s).obj E) ((pull s).obj A),
        ∃ (U : BigFppfOver B S hS) (s : yonedaSpace B S hS U ⟶ X),
          IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A)] := by
  tfae_have 1 → 2 := fun h U s hs => h.pull hex hpc hbr het s hs
  tfae_have 2 → 3 := fun h => by
    obtain ⟨U, s, -, hs, hsurj⟩ := RelPerfect.exists_affine_etale_chart X hX.1
    exact ⟨U, s, hs, hsurj, h U s hs⟩
  tfae_have 3 → 1 := fun ⟨U, s, hs, hsurj, h⟩ =>
    isDerivedReflexive_of_pull hex hbr het hsupp hempty h06UQ h0A8A s hs hsurj
      (fun n => hE.1.2 n) ⟨hA.1.1.1, fun n => hA.1.2 n⟩ hEb hDb h
  tfae_finish

/-- **Lemma 8.3, (2) ⇒ (1)** (`lem:derived_reflexive_by_covers`), the statement: for `X`
Noetherian and `E, A ∈ D^b_coh(X)` with `E`, `R𝓗om(E, A)` bounded pseudo-coherent, an isomorphism
`E ≅ R𝓗om(R𝓗om(E, A), A)` makes `E` derived `A`-reflexive.  Proved in `SpacesVerified`
(`isDerivedReflexive_of_nonempty_iso_bidual`; module docstring). -/
def IsDerivedReflexiveOfNonemptyIsoBidualStatement : Prop :=
  ∀ (X : AlgebraicSpaces B S hS), IsNoetherianSpace hZ X → ∀ (E A : D B S hS X),
    DbCoh X E → DbCoh X A → IsBoundedPseudoCoherent E →
      IsBoundedPseudoCoherent (sheafHomObj E A) →
        Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A) → IsDerivedReflexive E A

include hbr het hex hpc hsupp hempty h06UQ h0A8A in
/-- **Lemma 8.3** (`lem:derived_reflexive_by_covers`), all four conditions, given (2) ⇒ (1)
(`IsDerivedReflexiveOfNonemptyIsoBidualStatement`). -/
theorem tfae_isDerivedReflexive_nonempty_iso_pull (h21 :
    IsDerivedReflexiveOfNonemptyIsoBidualStatement hZ (B := B) (S := S) (hS := hS))
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) {E A : D B S hS X}
    (hE : DbCoh X E) (hA : DbCoh X A) (hEb : IsBoundedPseudoCoherent E)
    (hDb : IsBoundedPseudoCoherent (sheafHomObj E A)) :
    List.TFAE
      [IsDerivedReflexive E A,
        Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A),
        ∀ (U : BigFppfOver B S hS) (s : yonedaSpace B S hS U ⟶ X), IsEtale B S hS s.hom →
          IsDerivedReflexive ((pull s).obj E) ((pull s).obj A),
        ∃ (U : BigFppfOver B S hS) (s : yonedaSpace B S hS U ⟶ X),
          IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A)] := by
  tfae_have 1 → 2 := IsDerivedReflexive.nonempty_iso
  tfae_have 2 → 1 := h21 X hX E A hE hA hEb hDb
  tfae_have 1 → 3 := fun h U s hs => h.pull hex hpc hbr het s hs
  tfae_have 3 → 4 := fun h => by
    obtain ⟨U, s, -, hs, hsurj⟩ := RelPerfect.exists_affine_etale_chart X hX.1
    exact ⟨U, s, hs, hsurj, h U s hs⟩
  tfae_have 4 → 1 := fun ⟨U, s, hs, hsurj, h⟩ =>
    isDerivedReflexive_of_pull hex hbr het hsupp hempty h06UQ h0A8A s hs hsurj
      (fun n => hE.1.2 n) ⟨hA.1.1.1, fun n => hA.1.2 n⟩ hEb hDb h
  tfae_finish

end RelativeFM.Spaces.Reflexive
