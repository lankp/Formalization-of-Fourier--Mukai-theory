/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfect.Bounded
import Spaces.Conservative.Flat
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas

/-!
# GL26 Lemma 5.14: `f^!` preserves `D^+_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`):

* **Lemma 5.14** (`lem:upper_shriek_preserves_Dplusqc`): for `f : Y ⟶ X` a separated morphism of
  finite presentation between Noetherian algebraic spaces, `f^!(D^+_qc(X)) ⊆ D^+_qc(Y)`
  (`exists_isGE_upperShriek_obj`).  Proved, as stated, for `f^! = Lj^* ∘ p^×` defined by **every**
  Nagata compactification `f = p ∘ j`, and with a bound uniform in the object
  (`exists_isGE_upperShriek_obj_uniform`: there is `N` with `f^!(D^{≥ c}) ⊆ D^{≥ c - N}` for every
  `c`).

## Proof (GL26's)

`p^×(D^{≥ c}_qc) ⊆ D^{≥ c - N}` for one `N` (Stacks 0E56; `QuasiPerfect.upperTimes_isGE`, from
08FA (2) and the truncations of 06UQ), and `Lj^*` is exact for the open immersion `j`: `j` is
étale, hence flat (AxiomMath's `isEtale_of_isOpenImmersion`, `isFlat_of_isEtale`), so
`Hⁱ(Lj^*M) ≅ j^*Hⁱ(M)` (`Conservative.homologyPullIsoOfIsFlat`, from
`Conservative.FlatPullbackExactInput`).

## Rendering

`f^!` is `Duality.upperShriek c` for a compactification `c` (`Spaces/Duality/Basic.lean`); "`f`
separated of finite presentation between Noetherian spaces" is `Duality.IsNoethSepFpHom`.
`D^+_qc(X)` is `∃ a, E.IsGE a` for `E ∈ D_qc(X)`.

## Inputs

`Spaces.Tag08FAInput`, `Spaces.Tag08F4Input`, `Duality.Tag0E55Input`, `LP26.QuasiCompactSourceInput`
(the functors), `LP26.Tag08FABoundInput`, `QuasiPerfect.QcohTruncLEInput` (Stacks 0E56) and
`Conservative.FlatPullbackExactInput` (exactness of `Lj^*`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.QuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Lj^*` preserves `D^{≥ c}` for `j` flat**: `Hⁱ(Lj^*M) ≅ j^*Hⁱ(M)`
(`Conservative.homologyPullIsoOfIsFlat`). -/
theorem isGE_pull_of_isFlat (hex : Conservative.FlatPullbackExactInput B S hS)
    {X Y : AlgebraicSpaces B S hS} (j : X ⟶ Y) (hj : IsFlat B S hS j.hom) (M : D B S hS Y)
    (c : ℤ) (hM : M.IsGE c) : ((pull j).obj M).IsGE c := by
  have : (modulePullback B S hS j).IsLeftAdjoint :=
    (modulePullbackAdjunction B S hS j).isLeftAdjoint
  have : (modulePullback B S hS j).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact ((modulePullback B S hS j).map_isZero (M.isZero_of_isGE c i hi)).of_iso
    (Conservative.homologyPullIsoOfIsFlat hex j hj i M)

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h08FA : Tag08FAInput B S hS) (h08F4 : Tag08F4Input B S hS) (h0E55 : Tag0E55Input B S hS)
  (hqcs : LP26.QuasiCompactSourceInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (htr : QcohTruncLEInput B S hS) (hex : Conservative.FlatPullbackExactInput B S hS)

include h08FAb htr hex in
variable {hZ} in
/-- **Lemma 5.14, uniform form**: for a compactification `c : f = p ∘ j` with `X` quasi-compact
and quasi-separated, there is `N` such that `f^! = Lj^* ∘ p^×` sends `D_qc(X) ∩ D^{≥ c}` into
`D^{≥ c - N}` for every `c`. -/
theorem exists_isGE_upperShriek_obj_uniform {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c :
    Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    ∃ N : ℤ, ∀ (E : (Dqc X).FullSubcategory) (a : ℤ), E.obj.IsGE a →
      ((upperShriek h08FA h08F4 h0E55 hqcs c hXqc hXqs).obj E).obj.IsGE (a - N) := by
  obtain ⟨N, hN⟩ := upperTimes_isGE h08FA h0E55 h08FAb htr c.p (c.isQcqsHom_p hqcs hXqc hXqs) hXqc
  refine ⟨N, fun E a hE => ?_⟩
  exact isGE_pull_of_isFlat hex c.j
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS c.isOpenImmersion_j)) _ _
    (hN E a hE)

include h08FAb htr hex in
variable {hZ} in
/-- **Lemma 5.14** (`lem:upper_shriek_preserves_Dplusqc`): let `f : Y ⟶ X` be a separated
morphism of finite presentation between Noetherian algebraic spaces.  Then
`f^!(D^+_qc(X)) ⊆ D^+_qc(Y)`, for `f^! = Lj^* ∘ p^×` defined by any Nagata compactification
`c : f = p ∘ j`. -/
theorem exists_isGE_upperShriek_obj {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsNoethSepFpHom
    hZ f)
    (c : Compactification f) (E : (Dqc X).FullSubcategory) (hE : ∃ a : ℤ, E.obj.IsGE a) :
    ∃ b : ℤ, ((upperShriek h08FA h08F4 h0E55 hqcs c hf.noetherian_target.1
      hf.noetherian_target.2.1).obj E).obj.IsGE b := by
  obtain ⟨N, hN⟩ := exists_isGE_upperShriek_obj_uniform h08FA h08F4 h0E55 hqcs h08FAb htr hex c
    hf.noetherian_target.1 hf.noetherian_target.2.1
  obtain ⟨a, ha⟩ := hE
  exact ⟨a - N, hN E a ha⟩

end RelativeFM.Spaces.QuasiPerfectRest
