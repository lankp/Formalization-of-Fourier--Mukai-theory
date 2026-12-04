/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.LP26.HomVanishing
import Spaces.LP26.OpenPushforward

/-!
# Non-vacuity of LP26 Lemmas 5.5 and 5.7 over algebraic spaces

CLAUDE.md, verification step 5: the hypotheses of `exists_hom_obj_shift_eq_zero_of_isCompactObject`
and `push_of_isOpenImmersion` (`Spaces/LP26/HomVanishing.lean`, `Spaces/LP26/OpenPushforward.lean`)
are satisfiable.  The witness is an affine object `T₀` of the big fppf site (for instance the
identity of an affine base `S`, e.g. `S = Spec ℤ`, see `Supported.nonVacuity_base` and
`Supported.isAffine_terminal`) and the algebraic space `h_{T₀}` it represents, which is
quasi-compact and quasi-separated (`Supported.nonVacuity_affine_univ`):

* `exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity`: `D_qc(h_{T₀})` has a compact object
  (a perfect generator of `D_{qc,|X|}(X) = D_qc(X)`, Stacks 0AEC, compact by 09M8), and Lemma 5.5
  applies to it;
* `isTriangulated_qcohDerived_and_cohomologySupportedOn`: the instance arguments of Lemma 5.6 hold
  for every `X` (the non-vacuity of Lemma 5.6 itself is
  `exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity`,
  `Spaces/LP26/PerfVanishing.lean`);
* `push_of_isOpenImmersion_nonVacuity`: the identity of `h_{T₀}` is a quasi-compact open immersion
  into a quasi-compact space, so Lemma 5.7 applies (for every open `V`).

The inputs are tagged AxiomMath theorems (`Spaces/LP26/Inputs.lean`,
`Spaces/Supported/Inputs.lean`, `Spaces/BaseChange/Inputs.lean`, `Spaces.Tag06UQInput`,
`Spaces.Tag08FAInput`, `Spaces.Tag08F4Input`).

## Main results

* `RelativeFM.Spaces.LP26.exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity`: Non-vacuity
  of Lemma 5.5: on the affine space `X = h_{T₀}` (quasi-compact and quasi-separated), `D_qc(X)` has
  a compact object `G`.
* `RelativeFM.Spaces.LP26.push_of_isOpenImmersion_nonVacuity`: Non-vacuity of Lemma 5.7: the
  identity of the affine space `X = h_{T₀}` is a quasi-compact open immersion into a quasi-compact
  space.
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

/-- **Non-vacuity of Lemma 5.5**: on the affine space `X = h_{T₀}` (quasi-compact and
quasi-separated), `D_qc(X)` has a compact object `G`, and
`exists_hom_obj_shift_eq_zero_of_isCompactObject` gives `Hom(G, G[n]) = 0` for `n ≫ 0`. -/
theorem exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity (h06 : Tag06UQInput B S hS)
    (hsupp : SupportTriangulatedInput B S hS) (h08F3 : Tag08F3Input B S hS)
    (hsum : SupportedDirectSumsInput B S hS) (h0AEC : Tag0AECInput B S hS)
    (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
    (hqs : AffineQuasiSeparatedInput B S hS) (hterm : ContainsTerminalInput.{u})
    (h09M8 : Tag09M8Input B S hS) (hbd : PerfectBoundedAboveInput B S hS)
    (h09MB : Tag09MBInput B S hS)
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (representedSpace T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS (hterm B) (representedSpace T₀).1 ∧
      ∃ G : QuasicoherentDerivedCategory.{u, u} B S hS (representedSpace T₀).1
          (representedSpace T₀).2,
        IsCompactObject.{u} G ∧
          ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G.obj ⟶ G.obj⟦n⟧, f = 0 := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ hqs (hterm B) T₀ hT₀
  obtain ⟨-, P, hP, -⟩ :=
    dqcZ_compactlyGenerated_nonVacuity h06 hsupp h08F3 hsum h0AEC h0AED h0GFD hqs hterm T₀ hT₀
  have hG := (h09M8 (hterm B) _ hqc hqs' P.obj).2 hP
  exact ⟨hqc, hqs', P.obj, hG, exists_hom_obj_shift_eq_zero_of_isCompactObject h09M8 hbd h09MB
    (hterm B) _ hqc hqs' P.obj hG⟩

/-- The instance arguments of `exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ` and
`exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity` hold for every `X` and `T`, from
Stacks 06UQ and `SupportTriangulatedInput`. -/
theorem isTriangulated_qcohDerived_and_cohomologySupportedOn (h06 : Tag06UQInput B S hS)
    (hsupp : SupportTriangulatedInput B S hS) (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) :
    (qcohDerived X).IsTriangulated ∧
      ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T) :=
  ⟨isTriangulated_qcohDerived h06 _, isTriangulated_support hsupp _ _⟩

/-- The identity of an algebraic space is an open immersion. -/
theorem isOpenImmersion_id (X : AlgebraicSpaces B S hS) :
    IsOpenImmersion B S hS (𝟙 X.1) := by
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsMultiplicative := inferInstance
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso := inferInstance
  change MorphismProperty.presheaf _ (𝟙 X.1)
  exact MorphismProperty.id_mem _ _

/-- **Non-vacuity of Lemma 5.7**: the identity of the affine space `X = h_{T₀}` is a quasi-compact
open immersion into a quasi-compact space, so `push_of_isOpenImmersion` applies to it. -/
theorem push_of_isOpenImmersion_nonVacuity (h08FA : Tag08FAInput B S hS)
    (h08FB : Tag08FBInput B S hS)
    (h08FAb : Tag08FABoundInput B S hS) (h08F4 : Tag08F4Input B S hS)
    (h08IR : Mates.Tag08IRInput B S hS) (hTorFlat : Mates.TorIndependentOfFlatInput B S hS)
    (hTorSymm : Mates.TorIndependentSymmInput B S hS) (hempty : SupportEmptyInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ j : representedSpace T₀ ⟶ representedSpace T₀,
      IsOpenImmersion B S hS j.hom ∧ IsQuasiCompact B S hS j.hom ∧
      IsQuasiCompactSpace B S hS (representedSpace T₀).1 ∧
      ∃ r : ℤ, 0 ≤ r ∧ ∀ E : D B S hS (representedSpace T₀), Dqc _ E → E.IsLE 0 →
        ((push j).obj E).IsLE r := by
  let j : representedSpace T₀ ⟶ representedSpace T₀ := 𝟙 _
  have hj : IsOpenImmersion B S hS j.hom := isOpenImmersion_id (representedSpace T₀)
  have hjqc : IsQuasiCompact B S hS j.hom := isQuasiCompact_of_isIso' (𝟙 (representedSpace T₀).1)
  have hX := isQuasiCompact_yoneda_of_compact B S hS T₀ inferInstance
  exact ⟨j, hj, hjqc, hX,
    (push_of_isOpenImmersion h08FA h08FB h08FAb h08F4 h08IR hTorFlat hTorSymm hempty hdisj hres j
      hj hjqc hX).2.2.1⟩

end RelativeFM.Spaces.LP26
