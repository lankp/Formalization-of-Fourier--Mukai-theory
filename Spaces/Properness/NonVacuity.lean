/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Properness.Coaisle
import Spaces.Properness.Proposition62
import Spaces.NonVacuity
import Spaces.Statements.NonVacuity

/-!
# Non-vacuity for GL26 Lemma 5.7 and §6 over algebraic spaces

CLAUDE.md, verification step 5: every hypothesis-carrying notion of `Spaces/Properness/` is
satisfiable.

* **Lemma 5.7, Proposition 6.2** (`isQuasiPerfect_of_isRelativelyPerfect_nonVacuity`): over an
  affine, locally Noetherian base scheme `S`, the base space is a Noetherian algebraic space, its
  identity is proper, and the zero object is pseudo-coherent, in `D^-_coh`, `f`-perfect (and
  `f`-quasi-perfect), so every hypothesis of
  `isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded`,
  `dbCoh_push_tensorObj_and_tensorPointBounded` and
  `isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_of_perfOfTensorPointBounded` holds at once.
  (`PerfOfTensorPointBoundedStatement` is a hypothesis that is a paper result, GL26 Proposition 3.12
  (3) ⇒ (1), to be proved in `SpacesVerified`; it is not a notion that could be vacuous.)
* **Lemma 6.1** (`exists_isGE_iff_hom_shift_eq_zero_nonVacuity`): for every quasi-compact
  quasi-separated `X` and closed `Z` with quasi-compact complement a compact generator of
  `D_{qc,Z}(X)` exists (Stacks 0AEC); such `(X, Z)` exist (`X` represented by an affine object of
  the site, `Z = |X|`, `exists_isGE_iff_hom_shift_eq_zero_nonVacuity_affine`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped ZeroObject

namespace RelativeFM.Spaces.Properness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Supported RelativeWeakApprox

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **Lemma 5.7 and Proposition 6.2, non-vacuity**: over an affine, locally Noetherian base scheme
`S`, with `X = Y` the base space and `f = 𝟙`, the zero object satisfies every hypothesis of
`isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded` and
`isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect_of_perfOfTensorPointBounded`: `X`, `Y` Noetherian,
`f` proper, `E` pseudo-coherent, in `D^-_coh(Y)`, and `f`-perfect. -/
theorem isQuasiPerfect_of_isRelativelyPerfect_nonVacuity (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS
    : B.Contains S)
    (h06LT : Tag06LTInput B S hS) (hqc : IsQuasiCompactOfIsIsoInput B S hS)
    (huc : UniversallyClosedOfIsIsoInput B S hS) (hqs : Statements.AffineQuasiSeparatedInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace hZ (baseSpace B S hS) ∧ IsProperHom (𝟙 (baseSpace B S hS)) ∧
      IsPseudoCoherent (baseSpace B S hS) 0 ∧ DminusCoh (baseSpace B S hS) 0 ∧
      IsRelativelyPerfect (𝟙 (baseSpace B S hS)) 0 ∧ IsQuasiPerfect (𝟙 (baseSpace B S hS)) 0 :=
  ⟨isNoetherianSpace_baseSpace B S hS hqs hZ, isProperHom_id B S hS h06LT hqc huc _,
    IsPseudoCoherent_of_isZero (isZero_zero _), DminusCoh_of_isZero (isZero_zero _),
    isRelativelyPerfect_of_isZero _ (isZero_zero _), isQuasiPerfect_of_isZero _ (isZero_zero _)⟩

/-- The witness of `isQuasiPerfect_of_isRelativelyPerfect_nonVacuity` over the spectrum of a field
`k` (lying in the site). -/
example (k : Type u) [Field k] (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of k)))
    (h06LT : Tag06LTInput B _ hk) (hqc : IsQuasiCompactOfIsIsoInput B _ hk)
    (huc : UniversallyClosedOfIsIsoInput B _ hk) (hqs : Statements.AffineQuasiSeparatedInput B _ hk)
    (hZ : B.Contains (⊤_ Scheme.{u})) :
    IsNoetherianSpace hZ (baseSpace B _ hk) ∧ IsProperHom (𝟙 (baseSpace B _ hk)) :=
  let h := isQuasiPerfect_of_isRelativelyPerfect_nonVacuity B _ hk h06LT hqc huc hqs hZ
  ⟨h.1, h.2.1⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **Lemma 6.1, non-vacuity**: for every quasi-compact quasi-separated `X` and closed `T ⊆ |X|`
with quasi-compact complement, a compact generator `G` of `D_{qc,T}(X)` exists (Stacks 0AEC,
`exists_perfect_compact_generator`), and the zero object of `D_{qc,T}(X)` satisfies both sides of
`exists_isGE_iff_hom_shift_eq_zero`. -/
theorem exists_isGE_iff_hom_shift_eq_zero_nonVacuity (h0AEC : Tag0AECInput B S hS) (h0AED :
    Tag0AEDInput B S hS)
    (X : AlgebraicSpaces B S hS) [(qcohDerived X).IsTriangulated]
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1))
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) :
    ∃ G : DqcZ X T, IsCompactObject.{u} G ∧ IsPaperGenerator G ∧
      (∃ a : ℤ, (stdT X T).IsGE (0 : DqcZ X T) a) ∧
      ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦t⟧ ⟶ (0 : DqcZ X T), f = 0 := by
  obtain ⟨G, -, hGc, hGg⟩ := exists_perfect_compact_generator h0AEC h0AED X hXqc hZ hXqs T hT hTc
  exact ⟨G, hGc, hGg, ⟨0, (stdT X T).isGE_of_isZero (isZero_zero _) 0⟩,
    ⟨0, le_rfl, fun _ _ f => (isZero_zero _).eq_of_tgt f 0⟩⟩

/-- **Lemma 6.1, non-vacuity, an instance**: at `X = h_{T₀}` with `T₀` affine and `T = |X|`, `X` is
quasi-compact and quasi-separated and `|X| ∖ T = ∅` is quasi-compact (`nonVacuity_affine_univ`), so
`exists_isGE_iff_hom_shift_eq_zero_nonVacuity` applies. -/
theorem exists_isGE_iff_hom_shift_eq_zero_nonVacuity_affine (h0AEC : Tag0AECInput B S hS) (h0AED :
    Tag0AEDInput B S hS)
    (hqs : Supported.AffineQuasiSeparatedInput B S hS) (hterm : ContainsTerminalInput.{u})
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (X : AlgebraicSpaces B S hS) (hX : X = representedSpace T₀)
    [(qcohDerived X).IsTriangulated]
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 Set.univ)] :
    ∃ G : DqcZ X Set.univ, IsCompactObject.{u} G ∧ IsPaperGenerator G := by
  obtain ⟨hqc, hqs', hcl, hco⟩ := nonVacuity_affine_univ hqs (hterm B) T₀ hT₀
  rw [← hX] at hqc hqs' hcl hco
  obtain ⟨G, hGc, hGg, -⟩ :=
    exists_isGE_iff_hom_shift_eq_zero_nonVacuity h0AEC h0AED X hqc (hterm B) hqs' Set.univ hcl hco
  exact ⟨G, hGc, hGg⟩

end RelativeFM.Spaces.Properness
