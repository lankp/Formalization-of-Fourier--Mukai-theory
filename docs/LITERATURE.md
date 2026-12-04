# Formalizations of the literature

The results of the literature formalized in this repository, with where to find them.  Every
result carries a tag (`docs/STYLE.md`, "Tags of results from the literature"); the
result-by-result map is [`results/COVERAGE.md`](../results/COVERAGE.md), and the sources are
registered in [`sources.toml`](../sources.toml).

## Manuscripts formalized in full

### GL26

Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
arXiv:2609.01298; the reference is the manuscript in [`manuscripts/GL26/`](../manuscripts/GL26/).

Every numbered result of GL26 is formalized: its Lean statement is the one printed in the
manuscript, proved along the manuscript's route, and tagged with its TeX label
(`@[paper GL26 "label"]`).  Where a Lean result is more general than printed, the printed
statement has its own declaration and the general form is a tagged variant.  The
result-by-result map is [`results/COVERAGE.md`](../results/COVERAGE.md); the only item of
[`results/TODO.md`](../results/TODO.md) is the paper's open Question 1.1.

| Section | Contents formalized |
|---|---|
| §1 Introduction | Theorems 1.2, 1.3, 1.5, 1.6, 1.7, Corollary 1.4 |
| §2 Preliminaries | all numbered results, including the finite tor-dimension clauses of Lemmas 2.21, 2.23, 2.24 and the closed Δ-category structure of Lemma 2.13 |
| §3 Characterization of perfectness | Lemmas 3.1–3.9, Proposition 3.12 |
| §4 Relatively perfect complexes | Lemmas 4.3, 4.4, Propositions 4.5, 4.6, Corollary 4.7, Theorem 4.8 |
| §5 Relatively quasi-perfect complexes | Lemmas 5.3, 5.4, 5.7, 5.9–5.11, 5.13–5.15, Propositions 5.6, 5.12, 5.16, Theorem 5.18 |
| §6 Properness and base change | Lemmas 6.1, 6.5 (Noetherian schemes, as stated), 6.7, 6.10–6.14, Propositions 6.2, 6.8, 6.15, Theorem 6.16, Corollary 6.18 |
| §7 Mates in geometry | Lemmas 7.4–7.10 in any 2-category and in the 2-category of triangulated categories, and the geometric results over algebraic spaces |
| §8 Derived reflexivity | Definition 8.1, Lemmas 8.3, 8.5 |
| §9 Base change for adjoints | Lemmas 9.1, 9.2, 9.5, Corollary 9.4, Propositions 9.3, 9.6 |
| §10 Full faithfulness and equivalences | Lemmas 10.1, 10.2, 10.9, Propositions 10.5, 10.11, 10.12, Theorem 10.13 |
| §11 Elliptic fibrations | Lemma 11.1, Proposition 11.4, Theorem 1.7, with the example `y² = x³ − x` over `Spec ℚ` |
| §12 Openness of loci | Lemma 12.2, Theorem 12.3, Corollaries 12.4, 12.5, Proposition 12.8, Theorem 12.9 |
| Appendix A | all numbered results |
| Appendices B, C | all numbered results, in any 2-category and in the 2-category of triangulated categories |

### LP26

Pat Lank and Bregje Pauwels, *Gluing weak approximability along recollements*, arXiv:2610.22161;
the reference is the manuscript in [`manuscripts/LP26/`](../manuscripts/LP26/).  Every numbered
result, over algebraic spaces (Theorem 1.1, §5, Corollary 1.2).

## Parts of other works

What the proofs of GL26 and LP26 need from other works, formalized here because the dependency
lacks it.

* **Neeman**: Theorem 5.1 of *The Grothendieck duality theorem via Bousfield's techniques and
  Brown representability* (1996), both directions; from *An improvement on the base-change
  theorem and the functor `f^!`* (arXiv:1406.7599), for algebraic spaces and only what GL26
  needs: the maps `χ`, `σ`; base change for `f^×` along open and étale maps (Stacks 0A9C, 0A9P
  for spaces; Neeman 5.19/5.20, with Lemma 5.20 (i) on all of `D_qc` for flat base change); the open perfect locus of a
  pseudo-coherent complex (Lemma 5.14; Stacks 0BYP); independence of `f^!` from the compactification
  (Construction 9.4); `ρ(f,g)` on `D^+`; and, for Noetherian algebraic spaces, Lemmas 6.2, 6.5 (ii)
  (for `v = id`), 6.9 (over an affine base, with free modules), Theorem 6.10 (its coproduct and
  base change clauses, for `v` flat and locally of finite presentation), Propositions 9.12 (i),
  11.13 (i) and 13.11, which give the finite tor-dimension clauses of GL26 Lemmas 2.21, 2.23 and
  2.24 (`SpacesVerified/Duality/TorLocus/`).
* **Lank 2026c**, Proposition 1.4: for `s` separated étale, `Ls^*` is essentially dense.
* **Stacks Project results not in AxiomMath for algebraic spaces**: Tag 068W (perfectness from
  the fibres), Tag 08J9 (tensor–hom), the tensor product of pseudo-coherent complexes on a
  Noetherian space (09J9), 0FPV in the derived tensor structure (perfect complexes are
  dualizable), 0A9C and 0A9P (base change for `f^×` across open immersions), 0FWI (`t^! ≅ Lt^*` for `t` étale), 07UB for
  complexes (`D^+_coh` and `D^b_coh` are preserved by flat pullback and descend along étale charts),
  068B/069C (finite tor-dimension of a morphism is perfectness), 068D (cancelling a smooth
  morphism), 042S with 069D (perfectness on the open image of a flat morphism of finite
  presentation), 0E9U (flat base change for `f^!` on `D^+`), 0EMV (the residue field of a point of
  a quasi-separated space).
* **Canonaco–Haesemeyer–Neeman–Stellari**, Theorem B, in the form GL26 Remark 2.6 uses it: for
  Noetherian algebraic spaces, an equivalence of `D_qc` restricts to equivalences of `D^-_coh`,
  `D^b_coh` and `Perf`; proved directly (`Spaces/Equivalences/`): `D^-_coh` is Neeman's `𝒯^-_c`
  for the preferred class (LP26 Lemma 5.9, GL26 Lemma A.9), `D^b_coh` is cut out in `D^-_coh` by
  Hom-vanishing (GL26 Lemma 6.1), and `Perf` in `D^b_coh` as the homologically finite objects
  (Stacks 09MB, GL26 Proposition 3.12).
* **Doctrinal adjunction** (Kelly), the 2-cell half: the mate of a monoidal natural
  transformation between strong monoidal composites is monoidal for the lax structures of the
  right adjoints (`Spaces/BaseChangeAdjoints/MonoidalMate.lean`).
* **Avramov–Iyengar–Lipman**, *Reflexivity and rigidity for complexes, II*, Proposition 1.3.3,
  in the form GL26 Lemma 8.3 uses it, on a Noetherian algebraic space: an isomorphism
  `E ≅ R𝓗om(R𝓗om(E, A), A)` makes `E` derived `A`-reflexive
  (`SpacesVerified/Reflexive/Lemma83.lean`).
* **Seidel–Thomas**, *Braid group actions on derived categories of coherent sheaves*,
  Definition 2.9 and Proposition 2.10: the twist along a spherical object is an equivalence
  (`FourierMukai/SphericalTwist/`, Mathlib only), for a pretriangulated category without a ground
  field, the twist given with its triangles and a right adjoint, their condition (K4) replaced
  by its consequence `E^⊥ ⊆ ^⊥E`, and of (K2) only the part on `Hom^*(E, F)`; proved through the
  spanning class `{E[n]} ∪ E^⊥` (Bridgeland); their `k`-linear form is a corollary.
* The splitting of a bounded complex over a semisimple heart: in `D(𝒜)`, a bounded object whose
  cohomology objects are finite sums of `O` is a finite sum of shifts of `O` when
  `Hom(O, O[k]) = 0` for `k ≥ 2` (`Spaces/Elliptic/DerivedSplitting.lean`, Mathlib only).
* A derived Nakayama lemma for complexes with finitely generated, possibly unbounded
  cohomology (the lemma GL26 cites from Iyengar–Lipman–Neeman).
* Kelly–Street: the double categories of adjunctions and their isomorphism by mates.
