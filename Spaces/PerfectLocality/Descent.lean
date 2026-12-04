/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.PerfectLocality.Inputs

/-!
# GL26 Lemma 3.7: pullback and faithfully flat descent of pseudo-coherence

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26):

* **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`): let `f : Y ⟶ X` be a
  morphism of algebraic spaces and `E ∈ D(X)`.  If `E` is pseudo-coherent (resp. perfect), so is
  `Lf^*E`.  If moreover `E ∈ D_qc(X)` and `f` is flat, surjective and quasi-compact, then `E` is
  pseudo-coherent whenever `Lf^*E` is.  If moreover `X` and `Y` are Noetherian, then `E` is
  perfect whenever `Lf^*E` is.

What is proved here:

* `isPseudoCoherent_pull_of_tag08H4`, `perf_pull_of_tag08H6`: the first claim, both readings, for
  every morphism `f` of algebraic spaces and every `E ∈ D(X)` (Stacks 08H4 for spaces, 08H6).
* `isPseudoCoherent_of_isPseudoCoherent_pull`: the second claim, descent of pseudo-coherence
  for `E ∈ D_qc(X)` and `f` flat, surjective and quasi-compact, as in GL26.
* `isPseudoCoherent_of_isPseudoCoherent_pull_of_isNoetherianSpace`: its special case for `f` flat
  and surjective between Noetherian spaces; `isPseudoCoherent_iff_isPseudoCoherent_pull`: that case
  as an equivalence.

The descent of perfectness for `X`, `Y` Noetherian is the last claim of Proposition 3.12
(`prop:perfectness`), `SpacesVerified.perf_of_perf_pull_of_flat_surjective`.

## Proof

The first claim is AxiomMath's Stacks 08H4 for algebraic spaces
(`PseudoCoherentPullbackInput`) and 08H6 (`LP26.PerfectPullbackInput`).  For the second claim, a
flat surjective quasi-compact `f` is a one-member fpqc covering (`FpqcOfFlatSurjectiveInput`,
Stacks 03MQ); `m`-pseudo-coherence descends along fpqc coverings for objects of `D_QCoh`
(`Tag0DL1Input`, Stacks 0DL1), and pseudo-coherence is `m`-pseudo-coherence for every `m`
(`LP26.tag08FU2`, Stacks 08FU (2)).  For Noetherian `X`, `Y`, the morphism `f` is
quasi-compact because `Y` is quasi-compact and `X` quasi-separated (Stacks 073B,
`LP26.Tag073BInput`).

## Rendering

* "Faithfully flat" is flat and surjective (`IsFlatHom f ∧ IsSurjective B S hS f.hom`, Stacks
  03MK, 03ME), as in `Spaces/Conservative/Flat.lean`.  "Pseudo-coherent" is
  `IsPseudoCoherent X` (AxiomMath's pseudo-coherence on the small étale ringed site, Stacks 08FT),
  "perfect" is `Perf X`.

## Assumptions

The tagged AxiomMath inputs `PseudoCoherentPullbackInput`, `Tag0DL1Input`,
`FpqcOfFlatSurjectiveInput` (this directory), `LP26.PerfectPullbackInput`,
`LP26.Tag073BInput`; nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.PerfectLocality

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 3.7**, first claim, pseudo-coherent reading
(`lem:pseudocoherence_affine_faithfully_flat_cover`): `Lf^*` preserves pseudo-coherence, for
every morphism `f : Y ⟶ X` of algebraic spaces (Stacks 08H4 for spaces). -/
theorem isPseudoCoherent_pull_of_tag08H4 (h08H4 : PseudoCoherentPullbackInput B S hS)
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS X} (hE : IsPseudoCoherent X E) :
    IsPseudoCoherent Y ((pull f).obj E) :=
  h08H4 f E hE

/-- **Lemma 3.7**, first claim, perfect reading
(`lem:pseudocoherence_affine_faithfully_flat_cover`): `Lf^*` preserves perfectness, for every
morphism `f : Y ⟶ X` of algebraic spaces (Stacks 08H6). -/
theorem perf_pull_of_tag08H6 (h08H6 : LP26.PerfectPullbackInput B S hS)
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS X} (hE : Perf X E) :
    Perf Y ((pull f).obj E) :=
  h08H6 f E hE

variable (h0DL1 : Tag0DL1Input B S hS) (hfpqc : FpqcOfFlatSurjectiveInput B S hS)

include h0DL1 hfpqc in
/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), second claim: for
`f : Y ⟶ X` flat, surjective and quasi-compact, and `E ∈ D_qc(X)`, if `Lf^*E` is
pseudo-coherent then so is `E`.  The proof is GL26's: `{f}` is an fpqc covering (Stacks 03MQ),
and `m`-pseudo-coherence (Stacks 08FT, 08FU (2)) descends along it for every `m`
(Stacks 0DL1). -/
theorem isPseudoCoherent_of_isPseudoCoherent_pull {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (hqc : IsQuasiCompact B S hS f.hom)
    (E : D B S hS X) (hE : Dqc X E) (h : IsPseudoCoherent Y ((pull f).obj E)) :
    IsPseudoCoherent X E := by
  have hcov := hfpqc f (I := Unit) hqc hf hs
  refine (LP26.tag08FU2 X E).2 fun m => ?_
  exact (h0DL1 (fun _ : Unit => f) hcov E hE m).2 fun _ => (LP26.tag08FU2 Y _).1 h m

variable (h08H4 : PseudoCoherentPullbackInput B S hS) (h073B : LP26.Tag073BInput B S hS)

include h0DL1 hfpqc h073B in
/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), second claim, the
Noetherian case: for a faithfully flat (flat and surjective) morphism `f : Y ⟶ X` of Noetherian
algebraic spaces and `E ∈ D_qc(X)`, if `Lf^*E` is pseudo-coherent then so is `E`.  Here `f` is
quasi-compact because `Y` is quasi-compact and `X` quasi-separated (Stacks 073B), so this is
`isPseudoCoherent_of_isPseudoCoherent_pull`. -/
theorem isPseudoCoherent_of_isPseudoCoherent_pull_of_isNoetherianSpace (hZ : B.Contains (⊤_
    Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y)
    (f : Y ⟶ X) (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X)
    (hE : Dqc X E) (h : IsPseudoCoherent Y ((pull f).obj E)) : IsPseudoCoherent X E :=
  isPseudoCoherent_of_isPseudoCoherent_pull h0DL1 hfpqc f hf hs
    (h073B hZ X.2 hX.2.1 hY.1 f.hom) E hE h

include h0DL1 hfpqc h08H4 h073B in
/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), pseudo-coherent reading,
as an equivalence: for a faithfully flat morphism `f : Y ⟶ X` of Noetherian algebraic spaces and
`E ∈ D_qc(X)`, `E` is pseudo-coherent iff `Lf^*E` is. -/
theorem isPseudoCoherent_iff_isPseudoCoherent_pull (hZ : B.Contains (⊤_ Scheme.{u})) {X Y :
    AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y) (f : Y ⟶ X) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (hE : Dqc X E) :
    IsPseudoCoherent X E ↔ IsPseudoCoherent Y ((pull f).obj E) :=
  ⟨isPseudoCoherent_pull_of_tag08H4 h08H4 f,
    isPseudoCoherent_of_isPseudoCoherent_pull_of_isNoetherianSpace h0DL1 hfpqc h073B hZ hX hY f hf
        hs E hE⟩

end RelativeFM.Spaces.PerfectLocality
