/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.LP26.Inputs
import Spaces.Supported.CompactGeneration
import Spaces.LP26.StandardTStructure
import FourierMukai.Tags.Attribute

/-!
# LP26 Lemma 5.5: `Hom(G, G[n]) = 0` for `n ≫ 0`, over algebraic spaces

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), §5
(`sec:proof_of_results`):

* **Lemma 5.5** (`lem:compact_ext_vanishing`): for `X` a quasi-compact quasi-separated algebraic
  space and `G` a compact object of `D_qc(X)`, there is `N` with `Hom(G, G[n]) = 0` for all
  `n > N` (`exists_hom_obj_shift_eq_zero_of_isCompactObject`, and
  `exists_hom_shift_eq_zero_of_isCompactObject` with the morphisms taken in `D_qc(X)`).

Lemma 5.6 (`lem:perf_vanishing`), which needs GL26 Lemma A.4, is in
`Spaces/LP26/PerfVanishing.lean`.

## Proof

LP26's: `G` is perfect (Stacks 09M8, `Tag09M8Input`), so it has bounded cohomology, and
`G ∈ D^{≤ m}_qc(X)` for some `m` (`PerfectBoundedAboveInput`).  By Stacks 09MB (1) there are
integers `a ≤ b` such that `Hom(G, L) = 0` for every `L ∈ D_qc(X)` whose cohomology sheaves vanish
in degrees `a, …, b` (`exists_window_hom_eq_zero`).  With `N := m - a` and `n > N`, the
cohomology sheaves of `G[n] ∈ D^{≤ m - n}` vanish in all degrees `≥ a`, so `Hom(G, G[n]) = 0`.

Stacks 09MB (1) is proved here from the half that AxiomMath states as a lemma (`Tag09MBInput`:
`Hom(G, L) = 0` for `L ∈ D_qc(X) ∩ D^{≤ -N₀}`) and the boundedness of `G`: an `L` whose cohomology
vanishes in degrees `1 - N₀, …, max(m, 1 - N₀)` is an extension of `τ^{≥ 1 - N₀} L ∈ D^{≥ m + 1}`,
which receives no nonzero morphism from `G ∈ D^{≤ m}`, by `τ^{≤ -N₀} L ∈ D_qc(X) ∩ D^{≤ -N₀}`.

## Rendering

* `D_qc(X)` is AxiomMath's `QuasicoherentDerivedCategory`; "compact" is `IsCompactObject.{u}`
  (direct sums indexed by `Type u`, Stacks 07LS), as in `Spaces/Supported/CompactGeneration.lean`.
* The first form (`exists_hom_obj_shift_eq_zero_of_isCompactObject`) takes the morphisms `G ⟶ G[n]`
  in `D(𝒪_X)`; since `D_qc(X)` is a full triangulated subcategory, these are the morphisms of the
  paper, and `exists_hom_shift_eq_zero_of_isCompactObject` states it with the morphisms and the
  shift of `D_qc(X)`.
* `X` quasi-separated is `IsAbsolutelyQuasiSeparated B S hS hZ X.1`, as in
  `Spaces/Supported/CompactGeneration.lean`.

## Assumptions

The tagged AxiomMath inputs `Tag09M8Input`, `PerfectBoundedAboveInput`, `Tag09MBInput`
(`Spaces/LP26/Inputs.lean`); nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.LP26

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open Supported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Quasi-coherent cohomology is stable under shifts: `H^i(E[n]) ≅ H^{i+n}(E)`. -/
theorem qcohDerived_shift (X : AlgebraicSpaces B S hS)
    {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (hE : qcohDerived X E) (n : ℤ) :
    qcohDerived X (E⟦n⟧) := fun i =>
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) 0).shiftIso n i (n + i)
      rfl).app E).symm (hE (n + i))

/-- **Stacks 09MB (1)** for a compact object of `D_qc(X)`: for `X` a quasi-compact
quasi-separated algebraic space and `G` a compact object of `D_qc(X)`, there are integers `a ≤ b`
such that `Hom(G, L) = 0` for every `L ∈ D_qc(X)` whose cohomology sheaves vanish in degrees
`a, …, b`.  From the half of 09MB (1) that AxiomMath states (`Tag09MBInput`) and the
boundedness of the perfect object `G` (Stacks 09M8, `PerfectBoundedAboveInput`): with
`a = 1 - N₀`, `L` is an extension of `τ^{≥ a} L ∈ D^{≥ b + 1}` by `τ^{≤ a - 1} L`. -/
theorem exists_window_hom_eq_zero (h09M8 : Tag09M8Input B S hS)
    (hbd : PerfectBoundedAboveInput B S hS) (h09MB : Tag09MBInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ a b : ℤ, a ≤ b ∧ ∀ L : DerivedCategory (Modules.{u, u} B S hS X.1 X.2), qcohDerived X L →
      (∀ i : ℤ, a ≤ i → i ≤ b →
        IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj L)) →
      ∀ f : G.obj ⟶ L, f = 0 := by
  obtain ⟨m, hm⟩ := hbd hqc G.obj ((h09M8 hZ X hqc hqs G).1 hG)
  obtain ⟨N₀, hN₀⟩ := h09MB hZ X hqc hqs G hG
  refine ⟨1 - N₀, max m (1 - N₀), le_max_right _ _, fun L hL hab f => ?_⟩
  let t := DerivedCategory.TStructure.t (C := Modules.{u, u} B S hS X.1 X.2)
  have hT := t.triangleLEGE_distinguished (-N₀) (1 - N₀) (by omega) L
  have hge : ((t.truncGE (1 - N₀)).obj L).IsGE (m + 1) := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    by_cases hi' : 1 - N₀ ≤ i
    · exact (hab i hi' (by omega)).of_iso
        ((DerivedCategory.truncGECompHomologyFunctorIso (1 - N₀) i hi').app L).symm
    · exact DerivedCategory.isZero_of_isGE _ (1 - N₀) i (by omega)
  have h₂ : f ≫ (t.truncGEπ (1 - N₀)).app L = 0 := t.zero _ m (m + 1) (by omega)
  obtain ⟨g, rfl⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hT f h₂
  have hqcA : qcohDerived X ((t.truncLE (-N₀)).obj L) :=
    (forall_homology_truncLE_truncGE
      (fun M : Modules.{u, u} B S hS X.1 X.2 => SheafOfModules.IsQuasicoherentOnSite M)
      (fun e h => SheafOfModules.IsQuasicoherentOnSite.of_iso e h)
      (fun _ h => SheafOfModules.IsQuasicoherentOnSite.of_isZero h) L hL (-N₀)).1
  change g ≫ (t.truncLEι (-N₀)).app L = 0
  rw [hN₀ _ hqcA inferInstance g]
  exact Limits.zero_comp

/-- **Lemma 5.5** (`lem:compact_ext_vanishing`), with the morphisms in `D(𝒪_X)`: for `X` a
quasi-compact quasi-separated algebraic space and `G` a compact object of `D_qc(X)`, there is an
integer `N` such that every morphism `G ⟶ G[n]` with `n > N` is zero.  LP26's proof: `G` is
perfect (Stacks 09M8) with bounded cohomology, `G ∈ D^{≤ m}`; Stacks 09MB (1) gives `a ≤ b`
(`exists_window_hom_eq_zero`); `N := m - a`. -/
@[paper LP26 "lem:compact_ext_vanishing"]
theorem exists_hom_obj_shift_eq_zero_of_isCompactObject (h09M8 : Tag09M8Input B S hS)
    (hbd : PerfectBoundedAboveInput B S hS)
    (h09MB : Tag09MBInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G.obj ⟶ G.obj⟦n⟧, f = 0 := by
  obtain ⟨m, hm⟩ := hbd hqc G.obj ((h09M8 hZ X hqc hqs G).1 hG)
  obtain ⟨a, b, -, hab⟩ := exists_window_hom_eq_zero h09M8 hbd h09MB hZ X hqc hqs G hG
  refine ⟨m - a, fun n hn f => hab _ (qcohDerived_shift X G.property n) (fun i hai _ => ?_) f⟩
  have := DerivedCategory.TStructure.t.isLE_shift G.obj m n (m - n) (by omega)
  exact DerivedCategory.isZero_of_isLE _ (m - n) i (by omega)

/-- A morphism `G ⟶ G[n]` in a full triangulated subcategory vanishes as soon as the morphisms
`G ⟶ G[n]` of the ambient category do. -/
theorem eq_zero_of_ambient {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.Faithful] (G : C) (n : ℤ) (h : ∀ g : F.obj G ⟶ (F.obj G)⟦n⟧, g = 0) (f : G ⟶ G⟦n⟧) :
    f = 0 := by
  apply F.map_injective
  rw [Functor.map_zero, ← cancel_mono ((F.commShiftIso n).hom.app G), zero_comp]
  exact h _

/-- **Lemma 5.5** (`lem:compact_ext_vanishing`), with the morphisms and the shift of `D_qc(X)`:
for `X` a quasi-compact quasi-separated algebraic space and `G` a compact object of `D_qc(X)`,
`Hom_{D_qc(X)}(G, G[n]) = 0` for all `n > N`.  The triangulated structure of `D_qc(X)` is the
`Prop` instance of Stacks 06UQ (`Supported.isTriangulated_qcohDerived`). -/
@[paper LP26 "lem:compact_ext_vanishing" "morphisms in D_qc(X)"]
theorem exists_hom_shift_eq_zero_of_isCompactObject (h09M8 : Tag09M8Input B S hS)
    (hbd : PerfectBoundedAboveInput B S hS)
    (h09MB : Tag09MBInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) [(qcohDerived X).IsTriangulated]
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G ⟶ G⟦n⟧, f = 0 := by
  obtain ⟨N, hN⟩ := exists_hom_obj_shift_eq_zero_of_isCompactObject h09M8 hbd h09MB hZ X hqc hqs G
    hG
  exact ⟨N, fun n hn f => eq_zero_of_ambient (qcohDerived X).ι G n (hN n hn) f⟩

end RelativeFM.Spaces.LP26
