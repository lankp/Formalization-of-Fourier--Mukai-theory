/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.AppendixA.Preferred
import Spaces.Supported.Detecting

/-!
# Quasi-compact quasi-separated algebraic spaces satisfy P.E.C. (GL26 Lemma A.9)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Appendix A, **Lemma A.9** (`lem:preferred_eq_class`): every quasi-compact quasi-separated
algebraic space satisfies P.E.C. (`pec_of_qcqs`).

## The proof

It is the proof of GL26: the induction principle Stacks 09IT (`LP26.Tag09ITInput`), starting from
the empty open subspace.

* The empty algebraic space satisfies P.E.C., as its derived category is zero (`pec_of_isEmpty`).
* For an elementary distinguished square `(U ⊆ W, f : V → W)` with `U`, `W` quasi-compact open
  subspaces, `V` affine and `U` satisfying P.E.C.: the affine `V` satisfies P.E.C. (Neeman 2024,
  Theorem 3.2 (iii); `pec_of_isAffineSpace`), hence so does `W` by GL26 Lemma A.8
  (`pec_of_isElementaryDistinguishedSquare`).

Stacks 09IT is stated for subfunctors of `X`, so two identifications are made, as in the proof of
LP26 Corollary 1.2 (`LP26.satisfiesWA_of_qcqs`): the open part of the square is isomorphic to the
subspace `W₁` of the induction, and `⊤ ⊆ X` is isomorphic to `X`.  P.E.C. passes along an
isomorphism `X ≅ Y` (`pec_of_iso`) by Lemma A.8 for the square formed by the empty open subspace
of `Y` and the isomorphism.

## The affine case

Neeman, *Bounded `t`-structures on the category of perfect complexes*, Acta Math. 233 (2024),
Theorem 3.2 (iii) (as cited in GL26) states that for a quasi-compact separated scheme `X` and a
closed `Z ⊆ X` with quasi-compact complement the standard `t`-structure on `D_{qc,Z}(X)` is in
the preferred equivalence class.  For an affine algebraic space this is
`stdInPreferredClass_of_isAffineSpace`.  The proof given here is not Neeman's: it is the Koszul
argument of the affine case of Stacks 0GFI on `D_{QCoh,T}`
(`Supported.suppDetectsBelow_of_isAffineSpace`, AxiomMath's Koszul complexes), followed by the
direct-sum argument and the comparison of `Spaces/Supported/NeemanAbstract.lean`.

## Assumptions

Tagged AxiomMath inputs only, all named in the hypotheses: those of
`pec_of_isElementaryDistinguishedSquare`, Stacks 09IT, `EDSOfComplSubsetInput`, `SupportEmptyInput`,
and for the affine case the Koszul inputs of `Supported.suppDetectsBelow_of_isAffineSpace` and
`Supported.PerfectQcohInput`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.Spaces.AppendixA

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open Supported LP26

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The affine case -/

/-- **Neeman 2024, Theorem 3.2 (iii), for an affine algebraic space** `Y` and a closed `T ⊆ |Y|`
with quasi-compact complement: the standard `t`-structure on `D_{qc,T}(Y)` is in the preferred
equivalence class.  Proof: the Koszul argument (module docstring), not Neeman's. -/
@[paper Nee24 "3.2" "(iii), affine, by Koszul complexes"]
theorem stdInPreferredClass_of_isAffineSpace (hrange : RangeOpenInput B S hS)
    (hUL : UnitLocusInput B S hS) (hKR : KoszulRestrictInput B S hS)
    (hVW : VanishesWhereUnitInput B S hS) (hKC : KoszulCompactInput B S hS)
    (hKQ : KoszulQcohInput B S hS) (hKD : KoszulDetectionInput B S hS)
    (hPQ : Supported.PerfectQcohInput B S hS) (h08F3 : Tag08F3Input B S hS)
    (hsum : SupportedDirectSumsInput B S hS) (h0AED : Tag0AEDInput B S hS)
    (h0GFD : Tag0GFDInput B S hS) (hbdd : Supported.PerfectBoundedAboveInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (Y : AlgebraicSpaces B S hS)
    [(qcohDerived Y).IsTriangulated] (hYa : IsAffineSpace B S hS Y.1)
    (T : Set (points B S hS Y.1))
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) : StdInPreferredClass Y T := by
  intro G hGc hGg tG htG
  have hYqs := IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hZ hYa
  have hYqc := hYa.isQuasiCompactSpace
  let O := (openSubspacesOrderIso B S hS Y.1 Y.2).symm ⟨Tᶜ, hT.isOpen_compl⟩
  have hOqc : IsQuasiCompactSpace B S hS O.1.toFunctor :=
    isQuasiCompactSpace_of_isCompact_range B S hS Y.2 O.2 (by
      rw [hrange Y.1 Y.2 T hT]
      exact hTc)
  have hTqc : IsQuasiCompact B S hS O.1.ι :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y.2 hYqs hOqc O.1.ι
  exact tStructureEquivalent_of_statement h08F3 hsum h0AED h0GFD hbdd Y hYqc hZ hYqs T hT hTc
    (supportedDetectsBelowStatement_of_suppDetectsBelow h0AED hPQ Y hYqc hZ hYqs T hT hTc
      (suppDetectsBelow_of_isAffineSpace hrange hUL hKR hVW hKC hKQ hKD h0AED hZ Y hYa T hT
        hTqc)) G hGc hGg tG htG

/-- An affine algebraic space satisfies P.E.C. (Neeman 2024, Theorem 3.2 (iii);
`stdInPreferredClass_of_isAffineSpace`). -/
theorem pec_of_isAffineSpace (hrange : RangeOpenInput B S hS)
    (hUL : UnitLocusInput B S hS) (hKR : KoszulRestrictInput B S hS)
    (hVW : VanishesWhereUnitInput B S hS) (hKC : KoszulCompactInput B S hS)
    (hKQ : KoszulQcohInput B S hS) (hKD : KoszulDetectionInput B S hS)
    (hPQ : Supported.PerfectQcohInput B S hS) (h08F3 : Tag08F3Input B S hS)
    (hsum : SupportedDirectSumsInput B S hS) (h0AED : Tag0AEDInput B S hS)
    (h0GFD : Tag0GFDInput B S hS) (hbdd : Supported.PerfectBoundedAboveInput B S hS)
    (hqcs : QuasiCompactSourceInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (Y : AlgebraicSpaces B S hS)
    [(qcohDerived Y).IsTriangulated]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    (hYa : IsAffineSpace B S hS Y.1) : PEC Y :=
  pec_of_forall_isClosed hqcs hYa.isQuasiCompactSpace fun T hT hTc =>
    stdInPreferredClass_of_isAffineSpace hrange hUL hKR hVW hKC hKQ hKD hPQ h08F3 hsum h0AED
      h0GFD hbdd hZ Y hYa T hT hTc

/-! ### The empty space -/

/-- **The empty algebraic space satisfies P.E.C.**, as its derived category is zero: every
object of `D_{qc,T}(Y)` has cohomology sheaves with empty support (Stacks 04K5,
`SupportEmptyInput`). -/
theorem pec_of_isEmpty (hempty : SupportEmptyInput B S hS) (Y : AlgebraicSpaces B S hS)
    [(qcohDerived Y).IsTriangulated]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    (h : IsEmpty (points B S hS Y.1)) : PEC Y := by
  intro U j _ _ G _ _ tG _
  have hz : ∀ E : DqcZ Y (Set.range (pointsMap B S hS U.1 j.hom))ᶜ, IsZero E := fun E => by
    refine IsZero.of_full_of_faithful_of_isZero (ιZ Y _) E ?_
    have hH : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj E.obj.obj) := fun i =>
      (hempty Y _).1 (Set.eq_empty_of_isEmpty _)
    have : E.obj.obj.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i _ => hH i
    have : E.obj.obj.IsGE 1 := (DerivedCategory.isGE_iff _ _).2 fun i _ => hH i
    exact DerivedCategory.TStructure.t.isZero E.obj.obj 0 1
  exact ⟨1, one_pos, fun E _ => (tG.isLE_of_isZero (hz E) 0).le,
    fun E _ => ((stdT Y _).isLE_of_isZero (hz E) 1).le⟩

/-! ### Lemma A.9 -/

section LemmaA9

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable [∀ Y : AlgebraicSpaces B S hS, (qcohDerived Y).IsTriangulated]
  [∀ (Y : AlgebraicSpaces B S hS) T,
    ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]

/-- **P.E.C. is invariant under isomorphisms** of quasi-compact quasi-separated algebraic spaces.
For `e : X ≅ Y`, the empty open subspace of `Y` and `e` form an elementary distinguished square
(`EDSOfComplSubsetInput`: `e` is an open immersion onto `|Y|`), whose open part satisfies P.E.C.
(`pec_of_isEmpty`); GL26 Lemma A.8 (`pec_of_isElementaryDistinguishedSquare`) passes P.E.C. from `X`
to `Y`. -/
theorem pec_of_iso (h08FA : Tag08FAInput B S hS) (h08F4 : Tag08F4Input B S hS)
    (h0AFJ : Tag0AFJInput B S hS) (hpb : PullbackSupportInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    (hcounit : OpenImmersionCounitInput B S hS) (hperf : PerfectPullbackInput B S hS)
    (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h079Q : Tag079QInput.{u})
    (h0A8G : Tag0A8GInput.{u}) (hRAC : RightAdjointCoproductsInput.{u})
    (hqcs : QuasiCompactSourceInput B S hS) (hcpt : CompactComplPreimageInput B S hS)
    (h08GGu : Tag08GGUnitInput B S hS) (h08GGc : Tag08GGCounitInput B S hS)
    (h073B : Tag073BInput B S hS) (h073B2 : Tag073BTwoInput B S hS)
    (h08FAb : Tag08FABoundInput B S hS) (h08FB : Tag08FBInput B S hS)
    (h08IR : Mates.Tag08IRInput B S hS) (hTorFlat : Mates.TorIndependentOfFlatInput B S hS)
    (hTorSymm : Mates.TorIndependentSymmInput B S hS) (hempty : SupportEmptyInput B S hS)
    (h0GFD : Tag0GFDInput B S hS) (hbdd : Supported.PerfectBoundedAboveInput B S hS)
    (hqcO : OpenSubspaceQuasiCompactInput B S hS) (hEDSc : EDSOfComplSubsetInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (e : X.1 ≅ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (h : PEC X) : PEC Y := by
  let U := emptySubspace Y
  have hUe : IsEmpty (points B S hS U.1.toFunctor) := isEmpty_points_emptySpace Y
  have hsq : IsElementaryDistinguishedSquare B S hS Y.2 U.1 e.hom :=
    hEDSc Y.2 U.1 U.2 X.2 e.hom (isOpenImmersion_of_isIso' e.hom)
      (fun y _ => pointsMap_surjective_of_isIso B S hS e.hom y)
  have hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor := hqcO Y.2 U.2 (by
    have hr : Set.range (pointsMap B S hS U.1.toFunctor U.1.ι) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ => hUe.elim p
    rw [hr]
    exact isCompact_empty)
  have hUqs : IsAbsolutelyQuasiSeparated B S hS hZ U.1.toFunctor :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ U.2.1 hYqs
      (isQuasiSeparated_of_mono' U.1.ι)
  exact pec_of_isElementaryDistinguishedSquare h08FA h08F4 h0AFJ hpb hdisj hres hcounit hperf h08F3
    hsum h0AEC h0AED h079Q
    h0A8G hRAC hqcs hcpt h08GGu h08GGc h073B h073B2 h08FAb h08FB h08IR hTorFlat hTorSymm hempty
    h0GFD hbdd hqcO hZ
    hsq hYqc hYqs hUqc hUqs hXqc hXqs (pec_of_isEmpty hempty _ hUe) h

/-- **Lemma A.9** (`lem:preferred_eq_class`).  Any quasi-compact quasi-separated algebraic space
satisfies P.E.C.

Proof: that of GL26 (module docstring).  `P(W)`: the quasi-compact open subspace `W` of `X`
satisfies P.E.C.  `P(∅)`: `pec_of_isEmpty`.  Step: for an elementary distinguished square
`(W₁ ⊆ W₂, f : V ⟶ W₂)` with `V` affine, the open part is isomorphic to `W₁`, which satisfies
P.E.C. (`P(W₁)`, `pec_of_iso`), the affine `V` satisfies P.E.C. (Neeman 2024, Theorem 3.2 (iii),
`pec_of_isAffineSpace`), so `W₂` does by Lemma A.8 (`pec_of_isElementaryDistinguishedSquare`).
Stacks 09IT gives `P(X)`. -/
@[paper GL26 "lem:preferred_eq_class"]
theorem pec_of_qcqs (h08FA : Tag08FAInput B S hS) (h08F4 : Tag08F4Input B S hS)
    (h0AFJ : Tag0AFJInput B S hS) (hpb : PullbackSupportInput B S hS)
    (hdisj : PullbackDisjointInput B S hS) (hres : EtaleRestrictionSupportInput B S hS)
    (hcounit : OpenImmersionCounitInput B S hS) (hperf : PerfectPullbackInput B S hS)
    (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h079Q : Tag079QInput.{u})
    (h0A8G : Tag0A8GInput.{u}) (hRAC : RightAdjointCoproductsInput.{u})
    (hqcs : QuasiCompactSourceInput B S hS) (hcpt : CompactComplPreimageInput B S hS)
    (h08GGu : Tag08GGUnitInput B S hS) (h08GGc : Tag08GGCounitInput B S hS)
    (h073B : Tag073BInput B S hS) (h073B2 : Tag073BTwoInput B S hS)
    (h08FAb : Tag08FABoundInput B S hS) (h08FB : Tag08FBInput B S hS)
    (h08IR : Mates.Tag08IRInput B S hS) (hTorFlat : Mates.TorIndependentOfFlatInput B S hS)
    (hTorSymm : Mates.TorIndependentSymmInput B S hS) (hempty : SupportEmptyInput B S hS)
    (h0GFD : Tag0GFDInput B S hS) (hbdd : Supported.PerfectBoundedAboveInput B S hS)
    (hqcO : OpenSubspaceQuasiCompactInput B S hS) (hEDSc : EDSOfComplSubsetInput B S hS)
    (h09IT : Tag09ITInput B S hS)
    (hrange : RangeOpenInput B S hS) (hUL : UnitLocusInput B S hS)
    (hKR : KoszulRestrictInput B S hS) (hVW : VanishesWhereUnitInput B S hS)
    (hKC : KoszulCompactInput B S hS) (hKQ : KoszulQcohInput B S hS)
    (hKD : KoszulDetectionInput B S hS) (hPQ : Supported.PerfectQcohInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    PEC X := by
  have qsSub : ∀ (W : Subfunctor X.1) (hW : IsAlgebraicSpace B S hS W.toFunctor),
      IsAbsolutelyQuasiSeparated B S hS hZ W.toFunctor := fun W hW =>
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hW hXqs (isQuasiSeparated_of_mono' W.ι)
  let P : Subfunctor X.1 → Prop := fun W => ∀ hW : IsOpenSubspace B S hS W,
    IsQuasiCompactSpace B S hS W.toFunctor → PEC ⟨W.toFunctor, hW.1⟩
  -- the base: the empty open subspace
  have hE : IsEmpty (points B S hS (emptySubspace X).1.toFunctor) := isEmpty_points_emptySpace X
  have hEqc : IsQuasiCompactSpace B S hS (emptySubspace X).1.toFunctor :=
    hqcO X.2 (emptySubspace X).2 (by
      have hr : Set.range (pointsMap B S hS _ (emptySubspace X).1.ι) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ => hE.elim p
      rw [hr]
      exact isCompact_empty)
  have hPE : P (emptySubspace X).1 := fun _ _ => pec_of_isEmpty hempty _ hE
  -- the step: Lemma A.8
  have hstep : ∀ (W₁ W₂ : Subfunctor X.1), IsOpenSubspace B S hS W₁ →
      ∀ (hW₂ : IsOpenSubspace B S hS W₂),
      IsQuasiCompactSpace B S hS W₁.toFunctor →
      IsQuasiCompactSpace B S hS W₂.toFunctor →
      ∀ hle : W₁ ≤ W₂, (emptySubspace X).1 ≤ W₁ →
      ∀ {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : V ⟶ W₂.toFunctor),
        (∃ T : BigFppfOver B S hS,
          IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ Nonempty (V ≅ yoneda.obj T)) →
        IsElementaryDistinguishedSquare B S hS hW₂.1
          (Subfunctor.range (Subfunctor.homOfLe hle)) f →
        P W₁ → P W₂ := by
    intro W₁ W₂ hW₁ hW₂ hqc₁ hqc₂ hle _ V f hVaff hsq₀ hP₁ _ _
    let X₂ : AlgebraicSpaces B S hS := ⟨W₂.toFunctor, hW₂.1⟩
    have hsq : IsElementaryDistinguishedSquare B S hS X₂.2
        (Subfunctor.range (Subfunctor.homOfLe hle)) f := hsq₀
    -- the open part, isomorphic to `W₁`
    let eU : W₁.toFunctor ≅ (Subfunctor.range (Subfunctor.homOfLe hle)).toFunctor :=
      asIso (Subfunctor.toRange (Subfunctor.homOfLe hle))
    have hUqc := IsQuasiCompactSpace.of_iso B S hS hqc₁ eU
    have hUqs : IsAbsolutelyQuasiSeparated B S hS hZ
        (Subfunctor.range (Subfunctor.homOfLe hle)).toFunctor :=
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hsq.isOpenSubspace.1
        (qsSub W₂ hW₂.1) (isQuasiSeparated_of_mono' (Subfunctor.range (Subfunctor.homOfLe hle)).ι)
    have hU : PEC (edsOpenSpace hsq) :=
      pec_of_iso h08FA h08F4 h0AFJ hpb hdisj hres hcounit hperf h08F3 hsum h0AEC h0AED h079Q
        h0A8G hRAC hqcs hcpt h08GGu h08GGc h073B h073B2 h08FAb h08FB h08IR hTorFlat hTorSymm hempty
        h0GFD hbdd
        hqcO hEDSc hZ (X := ⟨W₁.toFunctor, hW₁.1⟩) (Y := edsOpenSpace hsq) eU hqc₁
        (qsSub W₁ hW₁.1) hUqc hUqs (hP₁ hW₁ hqc₁)
    -- the affine étale part (Neeman 2024, Theorem 3.2 (iii))
    have hVa : IsAffineSpace B S hS (edsEtaleSpace hsq).1 := hVaff
    have hY : PEC (edsEtaleSpace hsq) :=
      pec_of_isAffineSpace hrange hUL hKR hVW hKC hKQ hKD hPQ h08F3 hsum h0AED h0GFD hbdd hqcs hZ
        (edsEtaleSpace hsq) hVa
    exact pec_of_isElementaryDistinguishedSquare h08FA h08F4 h0AFJ hpb hdisj hres hcounit hperf
      h08F3 hsum h0AEC h0AED h079Q
      h0A8G hRAC hqcs hcpt h08GGu h08GGc h073B h073B2 h08FAb h08FB h08IR hTorFlat hTorSymm hempty
      h0GFD hbdd hqcO
      hZ (X := X₂) hsq hqc₂ (qsSub W₂ hW₂.1) hUqc hUqs hVa.isQuasiCompactSpace
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hZ hVa) hU hY
  -- Stacks 09IT
  have hTop := h09IT hZ X hXqc hXqs (emptySubspace X).1 (emptySubspace X).2 hEqc P hPE hstep
  have hTqc : IsQuasiCompactSpace B S hS (⊤ : Subfunctor X.1).toFunctor :=
    IsQuasiCompactSpace.of_iso B S hS hXqc (asIso (⊤ : Subfunctor X.1).ι).symm
  exact pec_of_iso h08FA h08F4 h0AFJ hpb hdisj hres hcounit hperf h08F3 hsum h0AEC h0AED h079Q
    h0A8G hRAC hqcs hcpt h08GGu h08GGc h073B h073B2 h08FAb h08FB h08IR hTorFlat hTorSymm hempty
    h0GFD hbdd hqcO
    hEDSc hZ (X := ⟨(⊤ : Subfunctor X.1).toFunctor, (isOpenSubspace_top X.2).1⟩) (Y := X)
    (asIso (⊤ : Subfunctor X.1).ι) hTqc (qsSub ⊤ (isOpenSubspace_top X.2).1) hXqc hXqs
    (hTop (isOpenSubspace_top X.2) hTqc)

end LemmaA9

end RelativeFM.Spaces.AppendixA
