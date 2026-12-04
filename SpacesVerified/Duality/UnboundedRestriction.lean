/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.ProperRestriction
import StacksFrontier.CategoryTheory.Triangulated.LocallySmallTransport
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardDirectSums
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsCompactGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.TriangulatedSubcategory
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.Summands
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackAlongIso

/-!
# Neeman's Lemma 5.19 (i) for algebraic spaces: `g^×` and restriction to opens on all of `D_qc`

GL26 `lem:neeman188` (Lemma 2.23), second part, case (1), for an open immersion, in the form
needed for the independence of the compactification (Neeman 2023, Construction 9.4): in a
cartesian square `W = X ×_Z Y` with `g : X ⟶ Z` proper between Noetherian algebraic spaces and
`v : Y ⟶ Z` a quasi-compact open immersion, if `Lv^*Rg_*c` is perfect for every perfect `c` on
`X` (for instance when `g` is an isomorphism over `Y`), the base change map
`Lu^*g^×E ⟶ f^×Lv^*E` of Stacks 0E5D is an isomorphism for **every** `E ∈ D_qc(Z)`
(`isIso_upperTimesBaseChange_app_of_isPerfect_pull`).

This is the open-immersion case of Neeman, arXiv:1406.7599, Lemma 5.20 (i), and the proof is the
one of his Lemma 5.19 (i), read on global morphisms instead of internal Homs:

* `annihilates_of_isPerfect_pull`: let `P ∈ D_qc(Z)` be pseudo-coherent and bounded below with
  `Lv^*P` perfect.  Then every map `α : P ⟶ C` to an object `C` vanishing on `Y` (with no
  boundedness on `C`) is killed by `I ⊗^L P ⟶ P` for a perfect `s : I ⟶ 𝒪_Z` invertible on `Y`.
  Thomason's lift (Stacks 08EK, AxiomMath's
  `exists_isCompactObject_iso_biprod_shift_of_locallySmall`) and a roof give a compact `c'` and
  `c' ⟶ P ⊕ P[1]` invertible on `Y`; after killing `c' ⟶ P ⊕ P[1] ⟶ C` on a neighbourhood
  (`exists_kill_open`), `(α, 0)` factors through the cone `D[1]`, which is pseudo-coherent,
  bounded below and zero on `Y` (Neeman's object `D` of Lemma 5.19); its identity is annihilated
  by Stacks 0A9C (`exists_annihilator`), which replaces Neeman's Lemma 5.2.
* `isZero_pull_upperTimes_of_isPerfect_pull`: under the perfectness hypothesis, `g^×Q` vanishes
  on `W` for every `Q ∈ D_qc(Z)` vanishing on `Y`;
* `isPerfect_pull_push_of_isIso`, `isIso_upperTimesBaseChange_app_of_isIso`: the hypothesis holds
  when `f : W ⟶ Y` is an isomorphism, the case used for the independence of the compactification.

Nothing is assumed: every input is an AxiomMath theorem.  The perfectness hypothesis holds when
`f : W ⟶ Y` is proper and perfect and `v` is flat (Neeman's Corollary 5.18 (i), in the proper
case: `isPerfect_pull_push_of_isPerfect`, `Duality/PerfectBaseChange.lean`), in particular when
`f` is of finite tor-dimension, `Y` being Noetherian (Stacks 068B, 069C:
`isPerfect_of_hasFiniteTorDimension`, `Duality/FiniteTorDimension.lean`); this is the route of
GL26 Lemma 2.23, second part, case (1)
(`isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension`,
`Duality/FlatPerfectBaseChange.lean`).

## Main results

* `isPseudoCoherent_isBoundedBelow_of_isCompactObject`: A compact object of `D_qc(Z)`, `Z`
  quasi-compact and quasi-separated, is pseudo-coherent and bounded below …
* `annihilates_of_isPerfect_pull`: Annihilating maps into unbounded objects supported off an open
  (Neeman, arXiv:1406.7599, Lemma 5.19 (i), in …
* `isZero_pull_upperTimes_of_isPerfect_pull`: `g^×` of an unbounded object supported off an open
  (Neeman, arXiv:1406.7599, Lemma 5.20 (i), for an open …
* `isIso_upperTimesBaseChange_app_of_isPerfect_pull`: The base change map on all of `D_qc` (GL26
  `lem:neeman188`, second part, case (1), for an open immersion `v` …
* `isPerfect_pull_push_of_isIso`: The perfectness hypothesis when `g` is an isomorphism over `Y`.
* `isIso_upperTimesBaseChange_app_of_isIso`: `g^×` commutes with restriction to an open over which
  `g` is an isomorphism, on all of `D_qc` (the case of …
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.LP26 RelativeFM.Spaces.Kernels RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Annihilator

variable (hZ : B.Contains (⊤_ Scheme.{u})) {V Z : AlgebraicSpaces B S hS} (v : V ⟶ Z)
  (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
  (hZqc : IsQuasiCompactSpace B S hS Z.1) (hZqs : IsAbsolutelyQuasiSeparated B S hS hZ Z.1)

include hZqc hZqs in
/-- A compact object of `D_qc(Z)`, `Z` quasi-compact and quasi-separated, is pseudo-coherent and
bounded below (Stacks 09M8, 08G8 and AxiomMath's `exists_isGE_isLE_of_isPerfect`). -/
theorem isPseudoCoherent_isBoundedBelow_of_isCompactObject
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2) (hc : IsCompactObject.{u} c) :
    IsPseudoCoherent Z c.obj ∧ DerivedCategoryB.IsBoundedBelow c.obj := by
  have hperf := (isCompactObject_iff_isPerfect Z hZqc hZqs c).1 hc
  obtain ⟨a, -, ha, -⟩ := exists_isGE_isLE_of_isPerfect hZqc c.obj hperf
  exact ⟨RingedSite.isPseudoCoherent_of_isPerfect_general _ hperf,
    (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2 ⟨a, ha⟩⟩

attribute [local instance] Dqc_isTriangulated in
include hZ hv hvqc hZqc hZqs in
/-- **Annihilating maps into unbounded objects supported off an open** (Neeman, arXiv:1406.7599,
Lemma 5.19 (i), in global form): let `v : V ⟶ Z` be a quasi-compact open immersion of a
quasi-compact quasi-separated space, `P ∈ D_qc(Z)` pseudo-coherent and bounded below with `Lv^*P`
perfect, and `C ∈ D_qc(Z)` vanishing on `V`.  Every `α : P ⟶ C` is killed by
`I ⊗^L P ⟶ 𝒪_Z ⊗^L P ≅ P` for some perfect `s : I ⟶ 𝒪_Z` with `Lv^*s` invertible. -/
theorem annihilates_of_isPerfect_pull (hVqc : IsQuasiCompactSpace B S hS V.1)
    (hVqs : IsAbsolutelyQuasiSeparated B S hS hZ V.1)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (hPpc : IsPseudoCoherent Z P.obj) (hPb : DerivedCategoryB.IsBoundedBelow P.obj)
    (hPv : Spaces.Perf V ((pull v).obj P.obj))
    (C : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (hCv : IsZero ((pull v).obj C.obj)) : Annihilates v P.obj C.obj := by
  intro α
  obtain ⟨K, hKc, hLK, hloc⟩ := openKernel hZ v hv hvqc hZqc hZqs
  have := isIso_openAdj_counit v hv hvqc
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v).IsTriangulated :=
    (openAdj v hv hvqc).isTriangulated_leftAdjoint
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS Z.1 Z.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1 V.2
  have := fun J : Type u => preservesCoproducts_quasicoherentDerivedPushforward B S hS v hvqc
    (isQuasiSeparated_of_isOpenImmersion v hv) J
  let adj := openAdj v hv hvqc
  let L := quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v
  have : L.Additive := adj.left_adjoint_additive
  have : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBiproducts L
  obtain ⟨G, hGc, hGgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS hZ Z hZqc hZqs
  have hG₀ : (ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => G)).IsWeakTriangulatedGenerator := by
    have : ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => G) = ObjectProperty.singleton G := by
      ext Z
      rw [ObjectProperty.ofObj_iff, ObjectProperty.singleton_iff]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PUnit.unit, h⟩⟩
    rw [this]
    exact hGgen
  have hPvc : IsCompactObject.{u} (L.obj P) :=
    (isCompactObject_iff_isPerfect V hVqc hVqs (L.obj P)).2 hPv
  -- Thomason's lift of `Lv^*P ⊕ Lv^*P[1]` and a roof onto `P ⊕ P[1]`
  obtain ⟨c, hc, ⟨ec⟩⟩ := exists_isCompactObject_iso_biprod_shift_of_locallySmall adj
    (fun _ : PUnit.{u + 1} => K) (fun _ => hKc) (fun _ => hLK)
    (fun E hE => hloc E fun n g => hE PUnit.unit n g) (fun _ : PUnit.{u + 1} => G) (fun _ => hGc)
    hG₀ (L.obj P) hPvc
  let E' : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2 := P ⊞ P⟦(1 : ℤ)⟧
  let ι' : L.obj P ⊞ (L.obj P)⟦(1 : ℤ)⟧ ≅ L.obj E' :=
    biprod.mapIso (Iso.refl _) ((L.commShiftIso (1 : ℤ)).app P).symm ≪≫
      (L.mapBiprod P (P⟦(1 : ℤ)⟧)).symm
  obtain ⟨c', s₀, g', hc', hs₀, hg'⟩ := exists_roof_of_locallySmall adj
    (fun _ : PUnit.{u + 1} => K) (fun _ => hKc) (fun _ => hLK)
    (fun E hE => hloc E fun n g => hE PUnit.unit n g) hc (ec.hom ≫ ι'.hom)
  have hLg' : IsIso (L.map g') := by rw [hg']; infer_instance
  -- kill `c' ⟶ P ⊕ P[1] ⟶ C` on a neighbourhood
  let αq : P ⟶ C := ObjectProperty.homMk α
  let α' : E' ⟶ C := biprod.desc αq 0
  obtain ⟨c'', s₁, hc'', hs₁, hk⟩ := exists_kill_open hZ v hv hvqc hZqc hZqs hc' (g' ≫ α')
    ((isZero_iff_isZero_obj _).2 hCv)
  let g'' := s₁ ≫ g'
  have hLg'' : IsIso (L.map g'') := by
    simp only [g'', Functor.map_comp]
    infer_instance
  obtain ⟨Dq, a, b, hT⟩ := distinguished_cocone_triangle₁ g''
  have hDv : IsZero (L.obj Dq) :=
    (Triangle.isZero₁_iff_isIso₂ _ (L.map_distinguished _ hT)).2 hLg''
  obtain ⟨γ, hγ⟩ := Triangle.yoneda_exact₃ _ hT α' (by
    change (s₁ ≫ g') ≫ α' = 0
    rw [Category.assoc]
    exact hk)
  -- the cone `D[1]`: pseudo-coherent, bounded below, zero on `V`
  let D' : D B S hS Z := (Dq⟦(1 : ℤ)⟧).obj
  have hD'v : IsZero ((pull v).obj D') := by
    have : IsZero (L.obj (Dq⟦(1 : ℤ)⟧)) :=
      ((shiftFunctor _ (1 : ℤ)).map_isZero hDv).of_iso ((L.commShiftIso (1 : ℤ)).app Dq)
    exact (isZero_iff_isZero_obj _).1 this
  obtain ⟨hc''pc, hc''b⟩ := isPseudoCoherent_isBoundedBelow_of_isCompactObject hZ hZqc hZqs c'' hc''
  let eP : ((P⟦(1 : ℤ)⟧).obj : D B S hS Z) ≅ P.obj⟦(1 : ℤ)⟧ :=
    ((ObjectProperty.ι (Spaces.Dqc Z)).commShiftIso (1 : ℤ)).app P
  have hP1pc : IsPseudoCoherent Z (P⟦(1 : ℤ)⟧).obj :=
    (RingedSite.isPseudoCoherentObject (smallEtaleRingedSite B S hS Z.1 Z.2)).prop_of_iso eP.symm
      (RingedSite.isPseudoCoherentObject_shift (smallEtaleRingedSite B S hS Z.1 Z.2) hPpc 1)
  have hP1b : DerivedCategoryB.IsBoundedBelow (P⟦(1 : ℤ)⟧).obj :=
    DerivedCategoryB.isBoundedBelow_of_iso eP.symm (DerivedCategoryB.isBoundedBelow_shift _ hPb)
  have hTE := (ObjectProperty.ι (Spaces.Dqc Z)).map_distinguished _
    (binaryBiproductTriangle_distinguished P (P⟦(1 : ℤ)⟧))
  have hE'pc : IsPseudoCoherent Z E'.obj :=
    (RingedSite.isPseudoCoherent_of_distinguished_general (smallEtaleRingedSite B S hS Z.1 Z.2) _
      hTE).2.1 hPpc hP1pc
  have hE'b : DerivedCategoryB.IsBoundedBelow E'.obj :=
    DerivedCategoryB.isBoundedBelow_mem_obj₂_of_distinguished _ hTE hPb hP1b
  have hTr := (ObjectProperty.ι (Spaces.Dqc Z)).map_distinguished _ (rot_of_distTriang _ hT)
  have hD'pc : IsPseudoCoherent Z D' :=
    (RingedSite.isPseudoCoherent_of_distinguished_general (smallEtaleRingedSite B S hS Z.1 Z.2) _
      hTr).1 hc''pc hE'pc
  have hD'b : DerivedCategoryB.IsBoundedBelow D' :=
    DerivedCategoryB.isBoundedBelow_mem_obj₂_of_distinguished _ (rot_of_distTriang _ hTr) hE'b
      (DerivedCategoryB.isBoundedBelow_shift _ hc''b)
  -- annihilate the identity of `D[1]` (Stacks 0A9C)
  obtain ⟨I, s, hIperf, hsv, hz⟩ := exists_annihilator hZ v hv hvqc hZqc hZqs hD'pc
    ⟨hD'b, (Dq⟦(1 : ℤ)⟧).property⟩ hD'v (𝟙 D')
  erw [Category.comp_id] at hz
  refine ⟨I, s, hIperf, hsv, ?_⟩
  let Po : D B S hS Z := P.obj
  let Co : D B S hS Z := C.obj
  let y : Po ⟶ D' := (biprod.inl ≫ b).hom
  let γ' : D' ⟶ Co := γ.hom
  have hγ' : α' = b ≫ γ := hγ
  have hα : α = y ≫ γ' := by
    have h1 : αq = (biprod.inl ≫ b) ≫ γ := by
      rw [Category.assoc, ← hγ']
      exact (biprod.inl_desc αq 0).symm
    exact congrArg (fun f => f.hom) h1
  have n1 : (tensorLeftUnitor Z).hom.app Po ≫ y =
      ((tensor Z).obj (structureObj Z)).map y ≫ (tensorLeftUnitor Z).hom.app D' :=
    ((tensorLeftUnitor Z).hom.naturality y).symm
  have n2 : ((tensor Z).map s).app Po ≫ ((tensor Z).obj (structureObj Z)).map y =
      ((tensor Z).obj I).map y ≫ ((tensor Z).map s).app D' :=
    (((tensor Z).map s).naturality y).symm
  have key : ((tensor Z).map s).app Po ≫ (tensorLeftUnitor Z).hom.app Po ≫ y = 0 := by
    rw [n1, ← Category.assoc, n2, Category.assoc, hz, comp_zero]
  have key' : ((tensor Z).map s).app Po ≫ (tensorLeftUnitor Z).hom.app Po ≫ y ≫ γ' = 0 := by
    rw [← Category.assoc ((tensorLeftUnitor Z).hom.app Po) y γ',
      ← Category.assoc (((tensor Z).map s).app Po), key, zero_comp]
  rw [hα]
  exact key'

end Annihilator

section Locality

variable (hZ : B.Contains (⊤_ Scheme.{u})) {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **`g^×` of an unbounded object supported off an open** (Neeman, arXiv:1406.7599,
Lemma 5.20 (i), for an open immersion): in a cartesian square `W = X ×_Z Y` with `g : X ⟶ Z`
proper between Noetherian spaces and `v : Y ⟶ Z` a quasi-compact open immersion, suppose that
`Lv^*Rg_*c` is perfect for every compact `c ∈ D_qc(X)`.  If `Q ∈ D_qc(Z)` vanishes on `Y`, then
`g^×Q` vanishes on `W`. -/
theorem isZero_pull_upperTimes_of_isPerfect_pull (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
    (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hperf : ∀ c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactObject.{u} c →
      Spaces.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj c).obj))
    (Q : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (hQv : IsZero ((pull v).obj Q.obj)) :
    IsZero ((quasicoherentDerivedModulePullback u).obj ((upperTimesQ g hg).obj Q)) := by
  refine isZero_pull_of_forall_exists_comp_eq_zero hZ u
    (isOpenImmersion_of_isPullback _ _ _ sq.flip hv) (isQuasiCompact_of_isPullback' sq.flip hvqc)
    hg.srcQc hg.srcQs _ fun c hc β => ?_
  refine exists_comp_eq_zero_upperTimes_of_annihilator hZ sq hg Q c ?_ β
  have hcperf := (isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs c).1 hc
  obtain ⟨a, -, ha, -⟩ := exists_isGE_isLE_of_isPerfect hg.srcQc c.obj hcperf
  have hb : DerivedCategoryB.IsBoundedBelow ((pushQc g hg.qc hg.qs).obj c).obj :=
    (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2
      ⟨a, isGE_derivedModulePushforward_obj_of_isGE B S hS g c.obj a ha⟩
  exact annihilates_of_isPerfect_pull hZ v hv hvqc hZN.1 hg.tgtQs hYqc hYqs _
    (isPseudoCoherent_pushQc_of_isCompactObject hZ hg hgp hXN hZN c hc) hb (hperf c hc) Q hQv

/-- **The base change map on all of `D_qc`** (GL26 `lem:neeman188`, second part, case (1), for an
open immersion `v` under the perfectness hypothesis below; Neeman, arXiv:1406.7599,
Lemma 5.20 (i)): in a cartesian square `W = X ×_Z Y` with `g : X ⟶ Z` proper between Noetherian
spaces and `v : Y ⟶ Z` a quasi-compact open immersion, if `Lv^*Rg_*c` is perfect for every
compact `c ∈ D_qc(X)`, then `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an isomorphism for every
`E ∈ D_qc(Z)`. -/
theorem isIso_upperTimesBaseChange_app_of_isPerfect_pull (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hvf : IsFlat B S hS v.hom)
    (hperf : ∀ c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactObject.{u} c →
      Spaces.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj c).obj))
    (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E) :=
  isIso_upperTimesBaseChange_app_of_isZero hZ sq hg hv hvqc hYqc hYqs hvf E fun C hCv _ =>
    isZero_pull_upperTimes_of_isPerfect_pull hZ sq hg hgp hXN hZN hv hvqc hYqc hYqs hperf C hCv

/-- **The perfectness hypothesis when `g` is an isomorphism over `Y`**: in a cartesian square
`W = X ×_Z Y` with `v` flat and `f : W ⟶ Y` an isomorphism, `Lv^*Rg_*c ≅ Rf_*Lu^*c`
(Tor-independent base change, Stacks 08IR, AxiomMath's
`isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`) is perfect for every compact `c`:
`Lu^*` preserves perfect objects (Stacks 08H5) and `Rf_*` is `L(f⁻¹)^*`. -/
theorem isPerfect_pull_push_of_isIso (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
    (hvf : IsFlat B S hS v.hom) (hf : IsIso f)
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hc : IsCompactObject.{u} c) :
    Spaces.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj c).obj) := by
  have hcperf := (isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs c).1 hc
  have hbc := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g v f u sq hg.qc hg.qs
    (torIndependent_of_isFlat g hvf) c.obj c.property
  let e := asIso f
  have h1 := isPerfect_smallEtaleDerivedModulePullback u c.obj hcperf
  have iso : push f ≅ smallEtaleDerivedModulePullback B S hS e.inv :=
    (pullPushAdj f).rightAdjointUniq
      (smallEtaleDerivedModulePullbackEquivalence B S hS e).toAdjunction
  have h2 := RingedSite.IsPerfect.of_iso _ (isPerfect_smallEtaleDerivedModulePullback e.inv _ h1)
    (iso.app ((pull u).obj c.obj)).symm
  exact RingedSite.IsPerfect.of_iso _ h2
    (asIso (smallEtaleDerivedModuleBaseChangeMap B S hS g v f u sq.w c.obj)).symm

/-- **`g^×` commutes with restriction to an open over which `g` is an isomorphism, on all of
`D_qc`** (the case of Neeman, arXiv:1406.7599, Lemma 5.20 (i), used for the independence of the
compactification, Neeman 2023, Construction 9.4): in a cartesian square `W = X ×_Z Y` with
`g : X ⟶ Z` proper between Noetherian spaces, `v : Y ⟶ Z` a quasi-compact open immersion and
`f : W ⟶ Y` an isomorphism, `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an isomorphism for every
`E ∈ D_qc(Z)`. -/
theorem isIso_upperTimesBaseChange_app_of_isIso (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hvf : IsFlat B S hS v.hom) (hf : IsIso f)
    (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E) :=
  isIso_upperTimesBaseChange_app_of_isPerfect_pull hZ sq hg hgp hXN hZN hv hvqc hYqc hYqs hvf
    (isPerfect_pull_push_of_isIso hZ sq hg hvf hf) E

end Locality

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.annihilates_of_isPerfect_pull
#print axioms RelativeFM.SpacesVerified.Duality.isZero_pull_upperTimes_of_isPerfect_pull
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isPerfect_pull
#print axioms RelativeFM.SpacesVerified.Duality.isPerfect_pull_push_of_isIso
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isIso
