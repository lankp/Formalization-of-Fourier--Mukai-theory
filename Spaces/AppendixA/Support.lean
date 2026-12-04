/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.AppendixA.Gluing
import Spaces.LP26.Recollement
import Spaces.Conservative.QuasiAffine
import FourierMukai.Tags.Attribute

/-!
# Supports along `Lf^*` and `Rf_*`; pulling back compact generators (GL26 Lemmas A.2, A.3, A.7)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Appendix A, over algebraic spaces.

* **Lemma A.2** (`lem:support_for_pullback`): for a morphism `f : Y ⟶ X` of algebraic spaces and
  a closed `Z ⊆ |X|`, `Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f⁻¹(Z)}(Y)` (`pull_mem_dqc_supportedOn_preimage`,
  for every subset `Z`).
* **Lemma A.3** (`lem:support_for_pushforward`): for a quasi-compact quasi-separated morphism
  `f : Y ⟶ X` and a closed `Z ⊆ |X|`, `Rf_*(D_{qc,f⁻¹(Z)}(Y)) ⊆ D_{qc,Z}(X)`
  (`push_mem_dqc_supportedOn`).
* **Lemma A.7** (`lem:pullback_compact_generator`): for `f` quasi-affine and `W ⊆ |X|` closed with
  quasi-compact complement, `Lf^* G` compactly generates `D_{qc,f⁻¹(W)}(Y)` whenever `G` compactly
  generates `D_{qc,W}(X)`.  Proved for every `f` such that `Rf_*` is conservative on `D_qc(Y)`
  (`isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative`, the form of GL26's proof),
  hence for every `f` given with a factorization `f = j ≫ p`, `j` a quasi-compact open immersion and
  `p` affine (`isCompactObject_and_isPaperGenerator_pullZ_obj_of_factorization`, through
  `Conservative.isZero_of_isZero_push_of_factorization`).

## Proofs

* A.2: AxiomMath's Stacks 08F4 (`Lf^*` preserves `D_qc`) and 08GF/04K5 (`PullbackSupportInput`:
  `Supp Lf^*E ⊆ |f|⁻¹ Supp E`), instead of GL26's base-change argument.
* A.3: Stacks 08FA (1) (`Rf_*` preserves `D_qc`) and 0AFJ (`Rf_*` preserves support in a closed
  subset, `LP26.push_supported`), instead of GL26's argument by 0AEC, 09SN and flat base change.
* A.7, as in GL26 (Lank 2026a, Corollary 3.6): `Lf^* G` is perfect (Stacks 08H6) and supported on
  `|f|⁻¹ W`, hence compact in `D_{qc,|f|⁻¹ W}(Y)` (Stacks 0AED; `|f|⁻¹ W` has quasi-compact
  complement, Stacks 0EMK); if `Hom((Lf^* G)[n], E) = 0` for all `n`, then by the restricted
  adjunction `Lf^* ⊣ Rf_*` (`LP26.pullPushZAdj`) `Hom(G[n], Rf_* E) = 0`, so `Rf_* E ≅ 0` and
  `E ≅ 0` by conservativity (GL26 Lemma 3.2 with Lemma A.3).

## Scope

A.7 is proved here for a quasi-affine `f` given with a factorization `f = j ≫ p`
(`isCompactObject_and_isPaperGenerator_pullZ_obj_of_factorization`), and for `f` with `Rf_*`
conservative on `D_qc`
(`isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative`): GL26's Lemma 3.2 is
unconditional only in `SpacesVerified`
(`isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`, Stacks 081X and 086S, whose modules are
outside the `Spaces` import
closure), where the unconditional form is assembled.

## Assumptions

Tagged AxiomMath inputs only: `Spaces.Tag08F4Input`, `Spaces.Tag08FAInput`,
`LP26.PullbackSupportInput`, `LP26.Tag0AFJInput`, `LP26.Tag073BInput`, `LP26.Tag073BTwoInput`,
`LP26.PerfectPullbackInput`, `LP26.CompactComplPreimageInput`, `Supported.Tag0AEDInput`, and for
`isCompactObject_and_isPaperGenerator_pullZ_obj_of_factorization` those of
`Conservative.isZero_of_isZero_push_of_factorization`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.Spaces.AppendixA

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open Supported LP26

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma A.2 -/

/-- **Lemma A.2** (`lem:support_for_pullback`).  Let `f : Y ⟶ X` be a morphism of algebraic
spaces and `Z ⊆ |X|` any subset (GL26 takes `Z` closed).  Then
`Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f⁻¹(Z)}(Y)` (Stacks 08F4, 08GF).  The statement as printed is
`SpacesVerified.pull_mem_dqc_supportedOn_preimage_of_isClosed`. -/
@[paper GL26 "lem:support_for_pullback" "any subset Z"]
theorem pull_mem_dqc_supportedOn_preimage (h08F4 : Tag08F4Input B S hS)
    (hpb : PullbackSupportInput B S hS) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : Set (points B S hS X.1)) (E : D B S hS X) (hE : Dqc X E)
    (hEZ : CohomologySupportedOn B S hS X.1 X.2 Z E) :
    Dqc Y ((pull f).obj E) ∧
      CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' Z) ((pull f).obj E) :=
  ⟨h08F4 f E hE, hpb f E hEZ⟩

/-! ### Lemma A.3 -/

/-- **Lemma A.3** (`lem:support_for_pushforward`).  Let `f : Y ⟶ X` be a quasi-compact
quasi-separated morphism of algebraic spaces and `Z ⊆ |X|` a closed subset.  Then
`Rf_*(D_{qc,f⁻¹(Z)}(Y)) ⊆ D_{qc,Z}(X)` (Stacks 08FA (1), 0AFJ). -/
theorem push_mem_dqc_supportedOn (h08FA : Tag08FAInput B S hS) (h0AFJ : Tag0AFJInput B S hS)
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (Z : Set (points B S hS X.1)) (hZ : IsClosed Z)
    (E : D B S hS Y) (hE : Dqc Y E)
    (hEZ : CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' Z) E) :
    Dqc X ((push f).obj E) ∧ CohomologySupportedOn B S hS X.1 X.2 Z ((push f).obj E) :=
  ⟨h08FA f hfqc hfqs E hE, push_supported h0AFJ Z f hZ hEZ⟩

/-! ### Lemma A.7 -/

section LemmaA7

/-- **Lemma A.7** (`lem:pullback_compact_generator`), **for a morphism whose `Rf_*` is
conservative on `D_qc(Y)`**.  Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated
algebraic spaces such that `Rf_* E ≅ 0` implies `E ≅ 0` for `E ∈ D_qc(Y)` (GL26 Lemma 3.2 for `f`
quasi-affine), and `W ⊆ |X|` closed with quasi-compact complement.  If `G` is a compact generator
of `D_{qc,W}(X)`, then `Lf^* G` is a compact generator of `D_{qc,f⁻¹(W)}(Y)`.  This is GL26's
proof; for quasi-affine `f` see the module docstring. -/
@[paper GL26 "lem:pullback_compact_generator" "given the conservativity of Rf_*"]
theorem isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative (h08FA : Tag08FAInput B S hS)
    (h08F4 : Tag08F4Input B S hS)
    (h0AFJ : Tag0AFJInput B S hS) (hpb : PullbackSupportInput B S hS)
    (h073B : Tag073BInput B S hS) (h073B2 : Tag073BTwoInput B S hS)
    (hperf : PerfectPullbackInput B S hS) (hcpt : CompactComplPreimageInput B S hS)
    (h0AED : Tag0AEDInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} [(qcohDerived Y).IsTriangulated]
    [(qcohDerived X).IsTriangulated]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (f : Y ⟶ X) (hcons : ∀ E : D B S hS Y, Dqc Y E → IsZero ((push f).obj E) → IsZero E)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G) :
    IsCompactObject.{u} ((pullZ h08F4 hpb f W).obj G) ∧
      IsPaperGenerator ((pullZ h08F4 hpb f W).obj G) := by
  have hfqc : IsQuasiCompact B S hS f.hom := h073B hZ X.2 hXqs hYqc f.hom
  have hfqs : IsQuasiSeparated B S hS f.hom := h073B2 hZ Y.2 hYqs f.hom
  have hWY : IsClosed (pointsMap B S hS Y.1 f.hom ⁻¹' W) :=
    hW.preimage (continuous_pointsMap B S hS f.hom)
  have hWYc : _root_.IsCompact (pointsMap B S hS Y.1 f.hom ⁻¹' W)ᶜ :=
    hcpt hZ f hYqc hXqs W hW hWc
  have hGp := (h0AED hZ X hXqc hXqs W hW hWc G).1 hGc
  refine ⟨(h0AED hZ Y hYqc hYqs _ hWY hWYc _).2 (hperf f _ hGp), ?_⟩
  let adj := pullPushZAdj h08FA h08F4 h0AFJ hpb f W hfqc hfqs hW
  have : (pushZ h08FA h0AFJ f W hfqc hfqs hW).Additive := Functor.IsTriangulated.instAdditive _
  have key : ∀ A, IsZero ((pushZ h08FA h0AFJ f W hfqc hfqs hW).obj A) → IsZero A := fun A hA =>
    IsZero.of_full_of_faithful_of_isZero (ιZ Y _) A
      (hcons _ A.obj.property ((ιZ X W).map_isZero hA))
  exact @isPaperGenerator_leftAdjoint_obj _ _ _ _ _ _ _ _ _ _ adj _ _ key G hGg

/-- **Lemma A.7** (`lem:pullback_compact_generator`), **for a morphism given with a factorization**
`f = j ≫ p`, `j : Y ⟶ P` a quasi-compact open immersion and `p : P ⟶ X` affine (every quasi-affine
morphism of qcqs spaces has one, Stacks 081X and 086S; see the module docstring).  For `Y`, `X`
quasi-compact quasi-separated and `W ⊆ |X|` closed with quasi-compact complement, `L(j ≫ p)^* G`
compactly generates `D_{qc,(j ≫ p)⁻¹(W)}(Y)` whenever `G` compactly generates `D_{qc,W}(X)`.
Conservativity: `Conservative.isZero_of_isZero_push_of_factorization`. -/
@[paper GL26 "lem:pullback_compact_generator" "given a factorization"]
theorem isCompactObject_and_isPaperGenerator_pullZ_obj_of_factorization (h08FA : Tag08FAInput B S
    hS) (h08F4 : Tag08F4Input B S hS)
    (h0AFJ : Tag0AFJInput B S hS) (hpb : PullbackSupportInput B S hS)
    (h073B : Tag073BInput B S hS) (h073B2 : Tag073BTwoInput B S hS)
    (hperf : PerfectPullbackInput B S hS) (hcpt : CompactComplPreimageInput B S hS)
    (h0AED : Tag0AEDInput B S hS) (hcounit : OpenImmersionCounitInput B S hS)
    (haff : Conservative.AffinePushforwardConservativeInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y P X : AlgebraicSpaces B S hS} [(qcohDerived Y).IsTriangulated]
    [(qcohDerived X).IsTriangulated]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (j : Y ⟶ P) (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G) :
    IsCompactObject.{u} ((pullZ h08F4 hpb (j ≫ p) W).obj G) ∧
      IsPaperGenerator ((pullZ h08F4 hpb (j ≫ p) W).obj G) :=
  isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative h08FA h08F4 h0AFJ hpb h073B h073B2
      hperf hcpt h0AED hZ hYqc hYqs
    hXqc hXqs (j ≫ p)
    (fun E hE h => Conservative.isZero_of_isZero_push_of_factorization h08FA hcounit haff j p hj
        hjqc hp E hE h)
    W hW hWc G hGc hGg

end LemmaA7

end RelativeFM.Spaces.AppendixA
