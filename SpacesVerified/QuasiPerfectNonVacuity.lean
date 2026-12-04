/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.Coherence
import SpacesVerified.PerfectLocality
import SpacesVerified.QuasiPerfect
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentStructureSheaf

/-!
# Non-vacuity of GL26 Lemma 5.3, claim (3)

Guisado Villalgordo–Lank (GL26), **Lemma 5.3** (`lem:quasi-perfect_bounded`), claim (3)
(`isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`, `SpacesVerified/QuasiPerfect.lean`)
assumes that `Y`
is Noetherian and that `f^× 𝒪_X` has coherent cohomology.  Here all its hypotheses are exhibited
at once, for `f = 𝟙` on a Noetherian algebraic space and `E = 0`
(`isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc_nonVacuity`).

## Main definitions

* `pushQcIdIso`: `R𝟙_* ≅ 𝟭` on `D_qc(X)`.
* `upperTimesIdIso`: `𝟙^× ≅ 𝟭` on `D_qc(X)`.

## Main results

* `upperTimes_id_structureSheaf_coh`: `𝟙^× 𝒪_X` has coherent cohomology on a Noetherian
  algebraic space `X`.
* `isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc_nonVacuity`: non-vacuity of Lemma
  5.3, claim (3).

## Implementation notes

* `𝟙^× ≅ 𝟭` on `D_qc(X)`, by uniqueness of right adjoints from `R𝟙_* ≅ 𝟭`
  (`upperTimesIdIso`);
* so `𝟙^× 𝒪_X ≅ 𝒪_X[0]`, whose cohomology is `𝒪_X` in degree `0` and `0` elsewhere; `𝒪_X` is
  coherent on a locally Noetherian algebraic space (Stacks 07UB, AxiomMath's instance
  `isCoherent_structureSheaf`) (`upperTimes_id_structureSheaf_coh`);
* a Noetherian algebraic space exists: the base space of an affine Noetherian `S`
  (`isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional_nonVacuity`).

## References

* GL26, Lemma 5.3 (`lem:quasi-perfect_bounded`).
* Stacks Project, tag 07UB.

## Tags

non-vacuity, quasi-perfect, pseudo-coherent, upper cross functor, Noetherian algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Duality ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `R𝟙_* ≅ 𝟭` on `D_qc(X)` (`pullPushData.pushId`, restricted to the full subcategory). -/
def pushQcIdIso (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompact B S hS (𝟙 X : X ⟶ X).hom)
    (hqs : IsQuasiSeparated B S hS (𝟙 X : X ⟶ X).hom) :
    Spaces.pushQc (tag08FA B S hS) (𝟙 X) hqc hqs ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun E => ObjectProperty.isoMk _ (((BaseChange.pullPushData B S hS).pushId X).app E.obj))
    (fun φ => ObjectProperty.hom_ext _
      (((BaseChange.pullPushData B S hS).pushId X).hom.naturality φ.hom))

/-- **`𝟙^× ≅ 𝟭`** on `D_qc(X)`: uniqueness of right adjoints of `R𝟙_* ≅ 𝟭`. -/
def upperTimesIdIso {hZ : B.Contains (⊤_ Scheme.{u})} (X : AlgebraicSpaces B S hS)
    (hf : IsQcqsHom hZ (𝟙 X)) : upperTimes (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X) hf ≅ 𝟭 _ :=
  (upperTimesAdj (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X) hf).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft (pushQcIdIso X hf.qc hf.qs).symm)

/-- **`𝟙^× 𝒪_X` has coherent cohomology** on a Noetherian algebraic space `X`. -/
theorem upperTimes_id_structureSheaf_coh {hZ : B.Contains (⊤_ Scheme.{u})}
    (X : AlgebraicSpaces B S hS) (hf : IsQcqsHom hZ (𝟙 X))
    (hN : Statements.IsNoetherianSpace hZ X) :
    DerivedCategoryB.derivedCategoryB (coh X)
      ((upperTimes (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X) hf).obj
        (QuasiPerfect.structureSheafQc (structureSheafQcoh B S hS) X)).obj := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} => IsLocallyNoetherian V)) :=
    ⟨hN.2.2⟩
  let O := QuasiPerfect.structureSheafQc (structureSheafQcoh B S hS) X
  let e : ((upperTimes (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X) hf).obj O).obj ≅ O.obj :=
    (Spaces.Dqc X).ι.mapIso ((upperTimesIdIso X hf).app O)
  intro n
  refine ⟨((upperTimes (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X) hf).obj O).property n, ?_⟩
  have hc : SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor _ n).obj O.obj) := by
    by_cases hn : n = 0
    · subst hn
      have hU := (isCoherent_structureSheaf B S hS X.1 X.2).toIsCoherentOnSite
      exact coherentOfIso B S hS X
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm hU
    · rcases lt_or_gt_of_ne hn with h | h
      · exact coherentOfIsZero B S hS X (DerivedCategory.isZero_of_isGE _ 0 n h
          (hX := DerivedCategory.instIsGEObjSingleFunctor _ _))
      · exact coherentOfIsZero B S hS X (DerivedCategory.isZero_of_isLE _ 0 n h
          (hX := DerivedCategory.instIsLEObjSingleFunctor _ _))
  exact coherentOfIso B S hS X ((DerivedCategory.homologyFunctor _ n).mapIso e.symm) hc

/-- **Non-vacuity of Lemma 5.3, claim (3)** (`lem:quasi-perfect_bounded`): on every Noetherian
algebraic space `X`, `f = 𝟙 X` and `E = 0` satisfy every hypothesis of
`isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`: `f` is a morphism of quasi-compact
quasi-separated
spaces (`QuasiPerfect.isQcqsHom_id`), `E` is `f`-quasi-perfect and pseudo-coherent, and
`f^× 𝒪_X` has coherent cohomology.  A Noetherian algebraic space exists: the base space of an
affine Noetherian `S` (`isPseudoCoherent_iff_isPseudoCoherent_pull_unconditional_nonVacuity`). -/
theorem isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc_nonVacuity (hZ : B.Contains (⊤_
    Scheme.{u}))
    (X : AlgebraicSpaces B S hS) (hN : Statements.IsNoetherianSpace hZ X) :
    IsQcqsHom hZ (𝟙 X) ∧ IsQuasiPerfect (𝟙 X) (0 : D B S hS X) ∧
      IsPseudoCoherent X (0 : D B S hS X) ∧
      ∀ hf : IsQcqsHom hZ (𝟙 X), DerivedCategoryB.derivedCategoryB (coh X)
        ((upperTimes (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X) hf).obj
          (QuasiPerfect.structureSheafQc (structureSheafQcoh B S hS) X)).obj :=
  ⟨QuasiPerfect.isQcqsHom_id hZ (isQuasiCompactOfIsIso B S hS) hN.1 hN.2.1,
    isQuasiPerfect_of_isZero _ (isZero_zero _), IsPseudoCoherent_of_isZero (isZero_zero _),
    fun hf => upperTimes_id_structureSheaf_coh X hf hN⟩

end RelativeFM.SpacesVerified
