/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Perfectness.Proposition
import Spaces.NonVacuity
import Spaces.Statements.Inputs

/-!
# Non-vacuity for GL26 §3 over algebraic spaces

CLAUDE.md, verification step 5: every hypothesis-carrying notion of
`Spaces/Perfectness/Affine.lean` and `Spaces/Perfectness/Proposition.lean` is satisfiable.

* **Representatives exist**: over the spectrum of a field `k` (lying in the site), the base space
  has the representative `𝟙 : Spec k ⟶ Spec k` (`baseRepresentative`); every point of every
  space has one (`exists_represents`).
* **Quasi-compact quasi-separated spaces exist**: the base space over an affine `S`
  (`baseSpace_qcqs`, from `Statements.AffineQuasiSeparatedInput`, Stacks 03JX, and AxiomMath's
  `isQuasiCompactSpace_yoneda_of_isAffine`).
* **Every condition of Proposition 3.12 holds for the zero object**, which is perfect,
  pseudo-coherent and in `D^b_qc` (`conditions_of_isZero`); finite flat dimension holds for the
  zero object (`hasFiniteFlatDimension_of_isZero`) with no input.
* **The hypotheses of Lemmas 3.1 and 3.3 hold together** over `Spec k`
  (`dbqc_push_representative_nonVacuity`,
  `dbqc_pull_representative_of_dbqc_tensorObj_push_nonVacuity`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open scoped ZeroObject

namespace RelativeFM.Spaces.Perfectness

open RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-! ### Representatives and quasi-separated spaces -/

/-- The representative `𝟙 : Spec k ⟶ Spec k` of the base space over the spectrum of a field. -/
def baseRepresentative (k : Type u) [Field k] (B : BigFppfSite.{u})
    (hk : B.Contains (Spec (.of k))) : Representative (baseSpace B (Spec (.of k)) hk) where
  carrier := k
  contained := hk
  toBase := 𝟙 _
  value := Over.homMk (𝟙 _)

/-- The base space over an affine scheme `S` is quasi-compact and quasi-separated. -/
theorem baseSpace_qcqs {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    (hqs : AffineQuasiSeparatedInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] :
    IsQuasiCompactSpace B S hS (baseSpace B S hS).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1 :=
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS _ (inferInstanceAs (IsAffine S)),
    hqs hZ ⟨_, inferInstanceAs (IsAffine S), ⟨Iso.refl _⟩⟩⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The zero object -/

section Zero

variable {X : AlgebraicSpaces B S hS} {E : D B S hS X}

/-- The zero object has finite flat dimension (no input). -/
theorem hasFiniteFlatDimension_of_isZero (hE : IsZero E) : HasFiniteFlatDimension X E :=
  ⟨Dqc_of_isZero hE, fun A _ => Dbqc_of_isZero (isZero_tensorObj_left hE A)⟩

/-- `R𝓗om(0, A) ≅ 0`: the internal Hom out of a zero object vanishes (`R𝓗om(0, -)` is right
adjoint to `- ⊗^L 0 ≅ 0`). -/
theorem isZero_sheafHomObj_of_isZero (hE : IsZero E) (A : D B S hS X) :
    IsZero (sheafHomObj E A) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((tensorSheafHomAdj E).homEquiv _ _).symm.injective
  exact (isZero_tensorObj_right _ hE).eq_of_src _ _

/-- **Every condition of Proposition 3.12 holds for a zero object**, which is perfect,
pseudo-coherent and lies in `D^b_qc(X)`. -/
theorem conditions_of_isZero (hE : IsZero E) :
    Perf X E ∧ IsPseudoCoherent X E ∧ Dbqc X E ∧ HasFiniteFlatDimension X E ∧
      TensorPointBounded X E ∧ FibreBounded X E ∧ FibreBoundedSome X E ∧
      FibreBoundedClosed X E ∧ FibreBoundedSomeClosed X E ∧ HomBounded X E ∧
      HomPointBounded X E ∧ FibreUniformlyBoundedBelow X E := by
  have hF : FibreBounded X E := fun x => Dbqc_of_isZero (isZero_pull_obj x.hom hE)
  exact ⟨Perf_of_isZero hE, IsPseudoCoherent_of_isZero hE, Dbqc_of_isZero hE,
    hasFiniteFlatDimension_of_isZero hE,
    fun x => Dbqc_of_isZero (isZero_tensorObj_left hE _), hF, fibreBoundedSome_of_fibreBounded hF,
    fibreBoundedClosed_of_fibreBounded hF, fibreBoundedSomeClosed_of_fibreBoundedSome
        (fibreBoundedSome_of_fibreBounded hF),
    fun A _ => Dbqc_of_isZero (isZero_sheafHomObj_of_isZero hE A),
    fun x => Dbqc_of_isZero (isZero_sheafHomObj_of_isZero hE _),
    ⟨0, fun x => (DerivedCategory.isGE_iff _ 0).2 fun i _ =>
      (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_pull_obj x.hom hE)⟩⟩

end Zero

/-! ### Lemmas 3.1 and 3.3 -/

/-- **Lemma 3.1, non-vacuity**: over the spectrum of a field `k`, the base space is quasi-compact
and quasi-separated, it has a representative, and `0 ∈ D^b_qc(Spec k)`; so all hypotheses of
`dbqc_push_representative` hold at once. -/
theorem dbqc_push_representative_nonVacuity (k : Type u) [Field k] (B : BigFppfSite.{u})
    (hk : B.Contains (Spec (.of k))) (hqs : AffineQuasiSeparatedInput B _ hk)
    (hZ : B.Contains (⊤_ Scheme.{u})) :
    IsQuasiCompactSpace B _ hk (baseSpace B _ hk).1 ∧
      IsAbsolutelyQuasiSeparated B _ hk hZ (baseSpace B _ hk).1 ∧
      Nonempty (Representative (baseSpace B _ hk)) ∧
      ∀ x : Representative (baseSpace B _ hk), Dbqc x.space 0 :=
  ⟨(baseSpace_qcqs hqs hZ).1, (baseSpace_qcqs hqs hZ).2, ⟨baseRepresentative k B hk⟩,
    fun _ => Dbqc_of_isZero (isZero_zero _)⟩

/-- **Lemma 3.3, non-vacuity**: for every representative `x` of a point of `X`, the zero object
satisfies the hypotheses of `dbqc_pull_representative_of_dbqc_tensorObj_push` (`0 ∈ D_qc(X)` and
`0 ⊗^L Ri_*𝒪 ∈ D^b_qc(X)`). -/
theorem dbqc_pull_representative_of_dbqc_tensorObj_push_nonVacuity {X : AlgebraicSpaces B S hS} (x :
    Representative X) :
    Dqc X 0 ∧ Dbqc X (tensorObj 0 ((push x.hom).obj (unitD x.space))) :=
  ⟨Dqc_of_isZero (isZero_zero _), Dbqc_of_isZero (isZero_tensorObj_left (isZero_zero _) _)⟩

end RelativeFM.Spaces.Perfectness
