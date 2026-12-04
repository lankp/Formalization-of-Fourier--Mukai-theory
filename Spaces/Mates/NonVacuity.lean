/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.BaseChange
import Spaces.Statements.NonVacuity

/-!
# Non-vacuity of the hypotheses of `Spaces/Mates/`

CLAUDE.md, verification step 5, for GL26 Lemma 2.13 and Lemmas 7.19, 7.20, 7.21 over
algebraic spaces (`Spaces/Mates/Qcqs.lean`, `Spaces/Mates/BaseChange.lean`).

* The category `Sp` of quasi-compact quasi-separated algebraic spaces is not empty: over an affine,
  locally Noetherian base scheme `S` (e.g. `Spec k`) it contains the base space (`baseSp`).
  `dqcPullPushData` carries no hypothesis besides its two tagged inputs, and `D_qc(X)` contains a
  zero object (`Spaces.Dqc_of_isZero`).
* For every `X` in `Sp`, the identity square on `X` is fibered (`isPullback_id`), its edge
  `q = 𝟙` is étale (AxiomMath's `isEtale_of_isIso`), and it is Tor independent (`torIndep_id`,
  from the tagged input "flat ⟹ Tor independent"): the hypotheses of `isIso_theta_of_isEtale`,
  `isIso_theta_of_torIndep`, `isIso_upperTimesXi_of_torIndep` and (two copies) of
  `isPullback_and_torIndep_and_beta_vert_comp` hold
  (`isIso_theta_of_isEtale_id`, `torIndep_and_isIso_theta_and_isIso_upperTimesXi_id`,
  `isPullback_and_torIndep_vert_comp_id`).

The tagged inputs used are AxiomMath theorems (`Spaces/Mates/Inputs.lean`,
`Spaces/BaseChange/Inputs.lean`, `Spaces/AxiomMathInputs.lean`, `Spaces/Duality/Inputs.lean`,
`Spaces/Statements/Inputs.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {hZ : B.Contains (⊤_ Scheme.{u})}

variable (B S hS) in
/-- Over an affine, locally Noetherian base scheme `S`, the base space is an object of `Sp`: it is
a Noetherian algebraic space (`Statements.isNoetherianSpace_baseSpace`), in particular
quasi-compact and quasi-separated. -/
def baseSp (hqs : Statements.AffineQuasiSeparatedInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    [IsAffine S] [IsLocallyNoetherian S] : Sp B S hS hZ :=
  ⟨baseSpace B S hS, (isNoetherianSpace_baseSpace B S hS hqs hZ).1,
    (isNoetherianSpace_baseSpace B S hS hqs hZ).2.1⟩

/-- `Sp` is not empty over an affine, locally Noetherian base scheme. -/
theorem nonempty_sp (hqs : Statements.AffineQuasiSeparatedInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    [IsAffine S] [IsLocallyNoetherian S] : Nonempty (Sp B S hS hZ) :=
  ⟨baseSp B S hS hqs hZ⟩

variable (X : Sp B S hS hZ)

/-- The identity square on an object of `Sp` is fibered. -/
theorem isPullback_id : IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
    (𝟙 X : X ⟶ X).hom :=
  IsPullback.id_vert (𝟙 X.obj)

/-- The identity is étale (AxiomMath's `isEtale_of_isIso`). -/
theorem isEtale_id : IsEtale B S hS (𝟙 X : X ⟶ X).hom.hom :=
  isEtale_of_isIso B S hS (𝟙 X.obj.1)

/-- The identity square is Tor independent (the identity is flat). -/
theorem torIndep_id (hTF : TorIndependentOfFlatInput B S hS) :
    TorIndep (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom :=
  hTF _ _ (isFlat_of_isEtale B S hS (isEtale_id X))

variable (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (hTF : TorIndependentOfFlatInput B S hS) (hTS : TorIndependentSymmInput B S hS)
  (h0E55 : Duality.Tag0E55Input B S hS)

include h08IR hA hTF hTS in
/-- **Lemma 7.19 applies**: the identity square on any object of `Sp`. -/
theorem isIso_theta_of_isEtale_id :
    IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback (isPullback_id X))) :=
  isIso_theta_of_isEtale h08F4 h08FA h08IR hA hTF hTS (isPullback_id X) (isEtale_id X)

include h08IR hA hTF in
/-- **Lemma 7.20 applies**: for the identity square on any object of `Sp`, (3) holds, hence (1)
and (2). -/
theorem torIndep_and_isIso_theta_and_isIso_upperTimesXi_id :
    TorIndep (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom ∧
      IsIso ((dqcPullPushData hZ h08F4 h08FA).theta (commSq_of_isPullback (isPullback_id X))) ∧
      IsIso ((dqcPullPushData hZ h08F4 h08FA).xi (commSq_of_isPullback (isPullback_id X))
        (upperTimesAdj h08F4 h08FA h0E55 (𝟙 X)) (upperTimesAdj h08F4 h08FA h0E55 (𝟙 X))) :=
  ⟨torIndep_id X hTF,
    isIso_theta_of_torIndep h08F4 h08FA h08IR hA (isPullback_id X) (torIndep_id X hTF),
    isIso_upperTimesXi_of_torIndep h08F4 h08FA h0E55 h08IR hA (isPullback_id X) (torIndep_id X hTF)⟩

include h08F4 h08FA h0E55 h08IR hA hTF in
/-- **Lemma 7.21 applies**: the pasting of two identity squares on any object of `Sp`; the outer
rectangle is fibered and Tor independent (given Lemma 7.20, (1) ⟹ (3), `h720`). -/
theorem isPullback_and_torIndep_vert_comp_id (h720 : TorIndepOfIsIsoThetaStatement hZ h08F4 h08FA) :
    IsPullback ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
        ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom ∧
      TorIndep (𝟙 X : X ⟶ X).hom ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom :=
  (isPullback_and_torIndep_and_beta_vert_comp h08F4 h08FA h0E55 h08IR hA h720 (isPullback_id X)
      (isPullback_id X)
    (torIndep_id X hTF) (torIndep_id X hTF)).1

end RelativeFM.Spaces.Mates
