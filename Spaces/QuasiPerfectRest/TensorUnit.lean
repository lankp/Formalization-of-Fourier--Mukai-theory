/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.QuasiPerfectRest.Proposition516

/-!
# Natural isomorphisms of `⊗^L` on `D_qc`, and `𝐑𝓗om(K, f^×𝒪) ⊗^L Lf^*(-) ≅ 𝐑𝓗om(K, f^×(-))`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`): the natural isomorphisms through which Proposition 5.12
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`) is used at
`G = 𝒪_X`, in the proofs of Theorem 5.18 (`thm:adjoint_dqc_for_f-quasi-perfect`,
`Spaces/QuasiPerfectRest/Theorem518.lean`) and of GL26 §9
(`Spaces/BaseChangeAdjoints/Transform.lean`).

* `tensorQcStructureIso`: `𝒪_X ⊗^L - ≅ id` on `D_qc(X)` (the left unitor of `Mates.monoidalDqc`);
* `tensorQcMapIso`, `tensorQcRightMapIso`: `K ⊗^L - ≅ K' ⊗^L -` and `- ⊗^L K ≅ - ⊗^L K'` for an
  isomorphism `K ≅ K'`;
* `qcHomUpperTimesIso`: `𝐑𝓗om(K, f^×𝒪_X) ⊗^L Lf^*A ≅ 𝐑𝓗om(K, f^×A)`, naturally in `A`, when the
  canonical morphism of Proposition 5.12 for `(f, K)` at `G = 𝒪_X` is invertible at every `A`.

Definitions only; nothing is assumed beyond the inputs of the functors involved.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Duality
  RelativeFM.Spaces.QuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable (hassoc : PullTensorAssocInput B S hS) (hbraid : PullTensorBraidingInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h08IN : Tag08INInput B S hS) (h0E55 : Tag0E55Input B S hS)

/-- `𝒪_X ⊗^L - ≅ id` on `D_qc(X)`: the left unitor of `Mates.monoidalDqc`. -/
def tensorQcStructureIso (X : AlgebraicSpaces B S hS) :
    tensorQc h08F5 (structureQcObj X) ≅ 𝟭 (Dqc X).FullSubcategory :=
  letI := monoidalDqc X h08F5
  leftUnitorNatIso (Dqc X).FullSubcategory

/-- `K ⊗^L - ≅ K' ⊗^L -` on `D_qc(X)` for an isomorphism `K ≅ K'`. -/
def tensorQcMapIso {X : AlgebraicSpaces B S hS} {K K' : (Dqc X).FullSubcategory} (e : K ≅ K') :
    tensorQc h08F5 K ≅ tensorQc h08F5 K' :=
  letI := monoidalDqc X h08F5
  (curriedTensor (Dqc X).FullSubcategory).mapIso e

/-- `- ⊗^L K ≅ - ⊗^L K'` on `D_qc(X)` for an isomorphism `K ≅ K'`. -/
def tensorQcRightMapIso {X : AlgebraicSpaces B S hS} {K K' : (Dqc X).FullSubcategory}
    (e : K ≅ K') : tensorQcRight h08F5 K ≅ tensorQcRight h08F5 K' :=
  letI := monoidalDqc X h08F5
  (curriedTensor (Dqc X).FullSubcategory).flip.mapIso e

variable {Z Y₂ : AlgebraicSpaces B S hS} (p₂ : Z ⟶ Y₂) {hp₂ : IsQcqsHom hZ p₂}
  {Q : D B S hS Z ⥤ (Dqc Z).FullSubcategory} (adjZ : (Dqc Z).ι ⊣ Q) (K : (Dqc Z).FullSubcategory)

/-- **`𝐑𝓗om(K, p₂^×𝒪) ⊗^L L(p₂)^*A ≅ 𝐑𝓗om(K, p₂^×A)`, naturally in `A`**, when the canonical
morphism of Proposition 5.12 for `(p₂, K)` at `G = 𝒪`
(`QuasiPerfectRest.tensorComparisonQc`) is invertible at every `A` (`h512`): that morphism
followed by `𝒪 ⊗^L A ≅ A`. -/
def qcHomUpperTimesIso
    (h512 : ∀ A : (Dqc Y₂).FullSubcategory, IsIso (tensorComparisonQc hassoc hbraid h08F4 h08F5
      h08FA h08IN p₂ h0E55 hp₂ adjZ K (structureQcObj Y₂) A)) :
    pullQc h08F4 p₂ ⋙ tensorQc h08F5
        ((qcHom adjZ K).obj ((upperTimes h08FA h0E55 p₂ hp₂).obj (structureQcObj Y₂))) ≅
      upperTimes h08FA h0E55 p₂ hp₂ ⋙ qcHom adjZ K :=
  haveI : IsIso (tensorComparisonQcNatTrans hassoc hbraid h08F4 h08F5 h08FA h08IN p₂ h0E55 hp₂
      adjZ K (structureQcObj Y₂)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun A => h512 A
  asIso (tensorComparisonQcNatTrans hassoc hbraid h08F4 h08F5 h08FA h08IN p₂ h0E55 hp₂ adjZ K
      (structureQcObj Y₂)) ≪≫
    isoWhiskerRight (tensorQcStructureIso h08F5 Y₂) (upperTimes h08FA h0E55 p₂ hp₂ ⋙ qcHom adjZ K)

end RelativeFM.Spaces.QuasiPerfectRest
