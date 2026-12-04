/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.Lemma36Point
import SpacesVerified.Perfectness
import SpacesVerified.PointHom

/-!
# GL26 Lemma 3.6 over algebraic spaces, unconditional

Guisado Villalgordo–Lank (GL26), **Lemma 3.6** (`lem:61`), i.e. Proposition 3.12 (9) ⇒ (1)
(`prop:perfectness6` ⇒ `prop:perfectness1`): for `X` quasi-compact quasi-separated and
`E ∈ D^b_qc(X)` pseudo-coherent, if `ℝ𝓗om(E, Ri_*𝒪_{Spec k}) ∈ D^b_qc(X)` for every
representative `i` of every point, then `E` is perfect (`perf_of_homPointBounded`).

## Main results

* `perf_of_homPointBounded`: Lemma 3.6 (`lem:61`).
* `perf_of_homBounded`: Proposition 3.12, (8) ⇒ (1) (`prop:perfectness5` ⇒ `prop:perfectness1`).

## Proof

Fix a representative `i : Spec k ⟶ X`, `K = Li^*E` and `M = ℝ𝓗om(K, 𝒪_{Spec k})`.

1. `Ri_* M ≅ ℝ𝓗om(E, Ri_*𝒪)` (AxiomMath's `derivedModulePushforwardSheafHomIso`), so
   `Ri_* M ∈ D^b_qc(X)`.  `M ∈ D_qc` (Stacks 0A8A: `K` is pseudo-coherent, 08H4) and `i` is affine
   (Stacks 09TF), so `M ∈ D^b_qc(Spec k)`; say `M ∈ D^{≤ b}`.
2. `𝒪` is compact in `D_qc(Spec k)` (Stacks 09M8, `𝒪` perfect); by Stacks 09MB there is `N` with
   `Hom(𝒪, L) = 0` for `L ∈ D_qc ∩ D^{≤ -N}`.  For `m ≥ b + N`:
   `Hom(K, 𝒪[m]) ↪ Hom(K[-m], 𝒪) ≅ Hom(𝒪[-m] ⊗^L K, 𝒪) ≅ Hom(𝒪[-m], M) ↪ Hom(𝒪, M[m]) = 0`
   (tensor/hom, Stacks 08J8).
3. So `Hom(Li^*E, 𝒪[m]) = 0` for `m ≫ 0` at every field-valued point, and `E` is perfect
   (`isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint_hom`,
   `SpacesVerified/PointHom.lean`: a nonzero `Hⁱ` of a derived fibre gives a retract `𝒪[-i]`).

Steps 1 and 2 are `exists_subsingleton_hom_pull_shift_unitD` (`SpacesVerified/Lemma36Point.lean`).
GL26's proof works on an étale presentation; this one works at the points.  The hypotheses are
GL26's; nothing else is assumed.  Every input used is proved in `SpacesVerified`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 3.6** (`lem:61`), unconditional, as stated: for `X` quasi-compact quasi-separated and
`E ∈ D^b_qc(X)` pseudo-coherent, if `ℝ𝓗om(E, Ri_*𝒪_{Spec k}) ∈ D^b_qc(X)` for every
representative `i : Spec k ⟶ X` of every point (`HomPointBounded`), then `E` is perfect.  This
is Proposition 3.12, (9) ⇒ (1) (`prop:perfectness6` ⇒ `prop:perfectness1`). -/
@[paper GL26 "lem:61"]
theorem perf_of_homPointBounded (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    {E : D B S hS X} (hE : Dbqc X E) (hpc : IsPseudoCoherent X E) (h : HomPointBounded X E) :
    Spaces.Perf X E := by
  obtain ⟨⟨a, -, ha, -⟩, -⟩ := (dbqc_iff E).1 hE
  exact isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint_hom X hXqc E hpc a ha
    fun p => exists_subsingleton_hom_pull_shift_unitD hZ hXqs p hpc (h p)

/-- **Proposition 3.12, (8) ⇒ (1)** (`prop:perfectness5` ⇒ `prop:perfectness1`), unconditional:
(8) ⇒ (9) and (9) ⇒ (1) (Lemma 3.6). -/
theorem perf_of_homBounded (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : IsPseudoCoherent X E) (h : HomBounded X E) : Spaces.Perf X E :=
  perf_of_homPointBounded hZ hXqc hXqs hE hpc (homPointBounded_of_homBounded_unconditional hZ hXqs
      h)

end RelativeFM.SpacesVerified
