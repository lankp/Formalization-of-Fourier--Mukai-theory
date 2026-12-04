/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.PerfectLocality.Inputs

/-!
# GL26 Lemma 3.5: perfectness on an étale presentation

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26):

* **Lemma 3.5** (`lem:perf_pullback_characterize`): for a quasi-compact quasi-separated algebraic
  space `X`, `E ∈ D(X)` is perfect iff `Ls^*E` is perfect for some étale presentation `s : U ⟶ X`
  (`perf_iff_exists_isEtalePresentation_perf_pull`).  Also: iff `Ls^*E` is perfect for *every* étale
  presentation (`perf_iff_forall_isEtalePresentation_perf_pull`).  Moreover, for every algebraic
  space `X`, every étale surjective `s : U ⟶ X` and every `E ∈ D(X)`, `E` is perfect whenever
  `Ls^*E` is (`perf_of_perf_pull_of_isEtale_of_isSurjective`).

An **étale presentation** (GL26 §2.2, `sec:prelim_stacks_notions`) is an étale, finitely
presented, surjective morphism to `X` from a scheme (`IsEtalePresentation`).

## Proof

* `E` perfect ⇒ `Ls^*E` perfect for every morphism `s` (Stacks 08H6, `LP26.PerfectPullbackInput`).
* A quasi-compact quasi-separated `X` has an étale presentation, even one from an affine scheme
  (`exists_isEtalePresentation`): AxiomMath's affine étale surjective chart of a quasi-compact
  space (Stacks 03H6, `isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`), surjective
  on points (03H5, `surjective_iff_surjective_pointsMap`), locally of finite presentation since
  étale, quasi-compact and quasi-separated since its source is affine and `X` is quasi-separated
  (Stacks 073B, `LP26.Tag073BInput`, `LP26.Tag073BTwoInput`; an affine scheme is absolutely
  quasi-separated, AxiomMath's `isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme`).
* Conversely, if `s : U ⟶ X` is étale and surjective and `Ls^*E` is perfect, `{s}` is an étale
  covering of `X`, `Ls^*E ≅ (s^*)_D E` (AxiomMath's `smallEtaleDerivedModulePullbackIsoEtale`),
  and perfectness descends along étale coverings (`PerfectEtaleCoveringInput`, AxiomMath's
  `isPerfect_of_isEtaleCovering`), which is GL26's argument through `V ×_X U` for each étale
  `V ⟶ X` and Stacks 04LX, 08G5.

## Rendering

* `D(X)` is `D B S hS X` (`Spaces/Categories.lean`), `Perf` AxiomMath's perfectness on the small
  étale ringed site (Stacks 08G5), `Ls^*` is `pull s`.  `D(U)` for the scheme `U` is `D(𝒪_U)` on
  the small étale site of the representable space `U`, which is the site GL26 uses for spaces.
* "From a scheme" is: `U` is isomorphic to the representable algebraic space `yonedaSpace T` of
  an object `T` of the big fppf site.  "Finitely presented" is AxiomMath's
  `IsFinitePresentation` (locally of finite presentation, quasi-compact, quasi-separated,
  Stacks 06G4/03XF).

## Assumptions

The tagged AxiomMath inputs `PerfectEtaleCoveringInput` (this directory),
`LP26.PerfectPullbackInput`, `LP26.Tag073BInput`, `LP26.Tag073BTwoInput`; nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.PerfectLocality

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An **étale presentation** of `X` (GL26 §2.2, `sec:prelim_stacks_notions`): an étale, finitely
presented, surjective morphism `s : U ⟶ X` from a scheme, i.e. from an algebraic space isomorphic
to the representable space of an object of the big fppf site. -/
structure IsEtalePresentation {U X : AlgebraicSpaces B S hS} (s : U ⟶ X) : Prop where
  /-- The source is a scheme. -/
  isScheme : ∃ T : BigFppfOver B S hS, Nonempty (U ≅ yonedaSpace B S hS T)
  /-- `s` is étale. -/
  etale : IsEtale B S hS s.hom
  /-- `s` is of finite presentation. -/
  finitePresentation : IsFinitePresentation B S hS s.hom
  /-- `s` is surjective (on points, Stacks 03ME). -/
  surjective : IsSurjective B S hS s.hom

/-- **A quasi-compact quasi-separated algebraic space has an étale presentation from an affine
scheme** (Stacks 03H6 for the affine étale surjective chart, 073B for quasi-compactness and
quasi-separatedness of the chart). -/
theorem exists_isEtalePresentation (hZ : B.Contains (⊤_ Scheme.{u}))
    (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    ∃ (T : BigFppfOver B S hS) (s : yonedaSpace B S hS T ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ IsEtalePresentation s := by
  obtain ⟨T, c, haff, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hXqc
  let s : yonedaSpace B S hS T ⟶ X := ObjectProperty.homMk c
  have hTc : CompactSpace ((BigFppfOver.toScheme B S hS).obj T) := inferInstance
  have hTqc : IsQuasiCompactSpace B S hS (yoneda.obj T) := isQuasiCompactSpace_yoneda_obj B S hS hTc
  have hTqs : IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj T) :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj T) hZ
      ⟨T, inferInstance, ⟨Functor.representableByEquiv.symm (Iso.refl _)⟩⟩
  refine ⟨T, s, haff, ⟨⟨T, ⟨Iso.refl _⟩⟩, het, ⟨isLocallyOfFinitePresentation_of_isEtale B S hS het,
    h073B hZ X.2 hXqs hTqc c, h073B2 hZ (isAlgebraicSpace_yoneda B S hS T) hTqs c⟩, ?_⟩⟩
  exact (surjective_iff_surjective_pointsMap B S hS X.1 X.2 T c).1 hsurj

variable (hP : PerfectEtaleCoveringInput B S hS)

include hP in
/-- **Lemma 3.5** (`lem:perf_pullback_characterize`), second claim ("Moreover"): for any
algebraic space `X`, any étale surjective morphism `s : U ⟶ X` of algebraic spaces and any
`E ∈ D(X)`, if `Ls^*E` is perfect, then `E` is perfect.  It contains the converse half of the
first claim. -/
theorem perf_of_perf_pull_of_isEtale_of_isSurjective {U X : AlgebraicSpaces B S hS} (s : U ⟶ X)
    (hs : IsEtale B S hS s.hom) (hsurj : IsSurjective B S hS s.hom) (E : D B S hS X)
    (h : Perf U ((pull s).obj E)) : Perf X E := by
  have hcov : IsEtaleCovering B S hS (fun _ : Unit => U.1) (fun _ => s.hom) :=
    ⟨X.2, fun _ => U.2, fun _ => hs, by rw [Set.iUnion_const, Set.range_eq_univ]; exact hsurj⟩
  exact hP (fun _ : Unit => U) (fun _ => s) hcov E fun _ =>
    RingedSite.IsPerfect.of_iso _ h ((smallEtaleDerivedModulePullbackIsoEtale B S hS s hs).app E)

variable (h08H6 : LP26.PerfectPullbackInput B S hS)

include hP h08H6 in
/-- **Lemma 3.5** (`lem:perf_pullback_characterize`): for `X` quasi-compact and quasi-separated,
`E ∈ D(X)` is perfect iff there is an étale presentation `s : U ⟶ X` with `Ls^*E` perfect in
`D(U)`. -/
theorem perf_iff_exists_isEtalePresentation_perf_pull (hZ : B.Contains (⊤_ Scheme.{u})) (h073B :
    LP26.Tag073BInput B S hS)
    (h073B2 : LP26.Tag073BTwoInput B S hS) {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E : D B S hS X) :
    Perf X E ↔ ∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
      IsEtalePresentation s ∧ Perf U ((pull s).obj E) := by
  refine ⟨fun h => ?_, fun ⟨U, s, hs, h⟩ =>
    perf_of_perf_pull_of_isEtale_of_isSurjective hP s hs.etale hs.surjective E h⟩
  obtain ⟨T, s, -, hs⟩ := exists_isEtalePresentation hZ h073B h073B2 X hXqc hXqs
  exact ⟨_, s, hs, h08H6 s E h⟩

include hP h08H6 in
/-- **Lemma 3.5** (`lem:perf_pullback_characterize`), the "for every" form: for `X`
quasi-compact and quasi-separated, `E ∈ D(X)` is perfect iff `Ls^*E` is perfect for every étale
presentation `s : U ⟶ X` (GL26's proof: "Choose any étale presentation"). -/
theorem perf_iff_forall_isEtalePresentation_perf_pull (hZ : B.Contains (⊤_ Scheme.{u})) (h073B :
    LP26.Tag073BInput B S hS)
    (h073B2 : LP26.Tag073BTwoInput B S hS) {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E : D B S hS X) :
    Perf X E ↔ ∀ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
      IsEtalePresentation s → Perf U ((pull s).obj E) := by
  refine ⟨fun h U s _ => h08H6 s E h, fun h => ?_⟩
  obtain ⟨T, s, -, hs⟩ := exists_isEtalePresentation hZ h073B h073B2 X hXqc hXqs
  exact perf_of_perf_pull_of_isEtale_of_isSurjective hP s hs.etale hs.surjective E (h _ s hs)

end RelativeFM.Spaces.PerfectLocality
