/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Lemma36
import SpacesVerified.Lemma39

/-!
# GL26 Proposition 3.12, the nine conditions, unconditional

Guisado Villalgordo–Lank (GL26), **Proposition 3.12** (`prop:perfectness`): for a quasi-compact
quasi-separated algebraic space `X` and a pseudo-coherent `E ∈ D^b_qc(X)`, the nine conditions of
`Spaces/Perfectness/Proposition.lean` are equivalent (`perf_tfae_unconditional`).
The "moreover" claim ((4) ⇒ (1) for `X` quasi-compact) is `perf_of_fibreBounded`,
the last claim (descent of perfectness) is `perf_of_perf_pull_of_flat_surjective`.

## Main results

* `perf_tfae_unconditional`: **Proposition 3.12**, the nine conditions are equivalent.

## Implementation notes

### Proof (GL26's)

(1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (8) ⇒ (9) ⇒ (1), the steps being
`hasFiniteFlatDimension_of_perf_unconditional`,
Lemma 3.1 (`tensorPointBounded_of_hasFiniteFlatDimension_unconditional`), Lemma 3.3
(`fibreBounded_of_tensorPointBounded_unconditional`),
Lemma 3.4 (`homBounded_of_fibreBounded`), (8) ⇒ (9)
(`homPointBounded_of_homBounded_unconditional`) and
Lemma 3.6 (`perf_of_homPointBounded`); (4) ⇒ (5), (6) ⇒ (7) are immediate, and (5) ⇒ (1),
(7) ⇒ (1) are Lemma 3.8 and Lemma 3.9 with (4) ⇒ (1) (`perf_of_fibreBoundedSome`,
`Lemma39.perf_of_fibreBoundedSomeClosed`).

## References

* GL26 §3, Proposition 3.12, Lemmas 3.1, 3.3, 3.4, 3.6, 3.8, 3.9.

## Tags

perfect complex, derived fibre, algebraic spaces
-/

namespace RelativeFM.SpacesVerified

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space
open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 3.12** (`prop:perfectness`), unconditional, as stated: for `X` quasi-compact and
quasi-separated and `E ∈ D^b_qc(X)` pseudo-coherent, the following are equivalent: (1) `E` is
perfect; (2) `E` has finite flat dimension; (3) `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` for every
representative `i` of every point; (4) `Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of
every point; (5) every point has a representative `i` with `Li^*E ∈ D^b_qc(Spec k)`; (6) as (4),
for the closed points; (7) as (5), for the closed points; (8) `R𝓗om(E, A) ∈ D^b_qc(X)` for every
`A ∈ D^b_qc(X)`; (9) `R𝓗om(E, Ri_*𝒪_{Spec k}) ∈ D^b_qc(X)` for every representative `i` of every
point.  Proof: module docstring. -/
@[paper GL26 "prop:perfectness"]
theorem perf_tfae_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : IsPseudoCoherent X E) :
    [Spaces.Perf X E, HasFiniteFlatDimension X E, TensorPointBounded X E, FibreBounded X E,
      FibreBoundedSome X E, FibreBoundedClosed X E, FibreBoundedSomeClosed X E, HomBounded X E,
      HomPointBounded X E].TFAE := by
  tfae_have 1 → 2 := hasFiniteFlatDimension_of_perf_unconditional hXqc
  tfae_have 2 → 3 := tensorPointBounded_of_hasFiniteFlatDimension_unconditional hZ hXqs
  tfae_have 3 → 4 := fibreBounded_of_tensorPointBounded_unconditional hZ hXqs ((dbqc_iff E).1 hE).2
  tfae_have 4 → 8 := homBounded_of_fibreBounded hZ hXqc hXqs hE hpc
  tfae_have 8 → 9 := homPointBounded_of_homBounded_unconditional hZ hXqs
  tfae_have 9 → 1 := perf_of_homPointBounded hZ hXqc hXqs hE hpc
  tfae_have 4 → 5 := fibreBoundedSome_of_fibreBounded
  tfae_have 5 → 1 := perf_of_fibreBoundedSome hXqc hE hpc
  tfae_have 4 → 6 := fibreBoundedClosed_of_fibreBounded
  tfae_have 6 → 7 := fibreBoundedSomeClosed_of_fibreBoundedClosed
  tfae_have 7 → 1 := Lemma39.perf_of_fibreBoundedSomeClosed hZ hXqc hXqs hE hpc
  tfae_finish

end RelativeFM.SpacesVerified
