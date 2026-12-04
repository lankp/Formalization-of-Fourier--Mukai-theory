/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Dualizable
import SpacesVerified.Perfectness
import SpacesVerified.Properness
import SpacesVerified.QuasiPerfect

/-!
# GL26 Theorem 5.18, unconditional

Guisado Villalgordo–Lank (GL26), **Theorem 5.18** (`thm:adjoint_dqc_for_f-quasi-perfect`): for
`f : Y ⟶ X` a morphism of quasi-compact quasi-separated
algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect and pseudo-coherent,
`Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)` on `D_qc`.

## Main definitions

* `pushTensorQcHomDualizingAdjPullTensor_unconditional`: **Theorem 5.18**, the adjunction
  `Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)`.

## Main results

* `pushTensorQcHomDualizingAdjPullTensor_unconditional_nonVacuity`: non-vacuity of Theorem 5.18.

## Implementation notes

It is `Spaces.QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor` with every tagged input
proved; the statement is that (an adjunction, hence a `def`).
Non-vacuity: `pushTensorQcHomDualizingAdjPullTensor_unconditional_nonVacuity` (`E = 0` is
`f`-quasi-perfect and pseudo-coherent, for every `f`; for `f` one can take the identity of the
base space over an affine locally Noetherian `S`, a proper morphism of Noetherian spaces:
`setup_hypotheses_satisfiable_unconditional`).

## References

* GL26, Theorem 5.18 (`thm:adjoint_dqc_for_f-quasi-perfect`).

## Tags

adjunction, quasi-perfect, upper cross functor, dualizing complex, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.QuasiPerfect
  RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **Theorem 5.18** (`thm:adjoint_dqc_for_f-quasi-perfect`), unconditional: let `f : Y ⟶ X` be a
morphism of quasi-compact quasi-separated algebraic spaces (`IsQcqsHom`, `X` quasi-compact) and
`E ∈ D_qc(Y)` `f`-quasi-perfect and pseudo-coherent.  Then
`Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)` as functors `D_qc(Y) ⇄ D_qc(X)`
(`Spaces.QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor` with every input proved). -/
@[paper GL26 "thm:adjoint_dqc_for_f-quasi-perfect"]
def pushTensorQcHomDualizingAdjPullTensor_unconditional {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom hZ f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ Q)
    (E : (Spaces.Dqc Y).FullSubcategory) (hE : Spaces.IsQuasiPerfect f E.obj)
    (hEpc : IsPseudoCoherent Y E.obj) :
    tensorQcRight (tag08F5 B S hS)
          ((qcHom adjY E).obj (dualizingQc (tag08FA B S hS) (tag0E55 B S hS) f hf)) ⋙
        Spaces.pushQc (tag08FA B S hS) f hf.qc hf.qs ⊣
      Spaces.pullQc (tag08F4 B S hS) f ⋙ Spaces.tensorQc (tag08F5 B S hS) E :=
  QuasiPerfectRest.pushTensorQcHomDualizingAdjPullTensor (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
    (h08FA := tag08FA B S hS) (h0E55 := tag0E55 B S hS) (h08IN := tag08IN B S hS)
    (h0CR4 := tag0CR4 B S hS) (h0A8A := tag0A8A B S hS) (h08FAb := tag08FABound B S hS)
    (htr := qcohTruncLE B S hS) (hPq := perfectQcoh B S hS) (h09JB := tag09JB B S hS)
    (hGEt := perfectTensorGE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (h0GFD := tag0GFD B S hS) f hf hXqc adjY E hE hEpc

open ZeroObject in
/-- **Non-vacuity of Theorem 5.18**: for every morphism `f : Y ⟶ X`, the zero object of `D(Y)` is
`f`-quasi-perfect and pseudo-coherent. -/
theorem pushTensorQcHomDualizingAdjPullTensor_unconditional_nonVacuity {Y X : AlgebraicSpaces B S
    hS} (f : Y ⟶ X) :
    Spaces.IsQuasiPerfect f (0 : D B S hS Y) ∧ IsPseudoCoherent Y (0 : D B S hS Y) :=
  ⟨Spaces.isQuasiPerfect_of_isZero f (isZero_zero _),
    Spaces.IsPseudoCoherent_of_isZero (isZero_zero _)⟩

end RelativeFM.SpacesVerified
