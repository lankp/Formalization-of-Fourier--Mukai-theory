/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Kill
import SpacesVerified.LP26Inputs
import SpacesVerified.LocallySmall
import SpacesVerified.Supported
import Spaces.Duality.ProperShriek
import Spaces.Kernels.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectCompactQcqs
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedDirectSums
import StacksFrontier.AlgebraicGeometry.Spaces.DualityPullbackComparisonCanonical
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedDirectImage

/-!
# Restriction to an open subspace on `D_qc`: the kernel is detected by a compact object

A step of GL26 §2.3 (`sec:duality`) over algebraic spaces, towards the open locality of `p^×`
(Neeman 2023, Construction 9.4; Stacks 0A9N, 0A9P): for an open immersion `v : V ⟶ X` of
algebraic spaces, `X` quasi-compact and quasi-separated and `v` quasi-compact, with
`T = |X| ∖ |V|`,

* `isIso_openAdj_counit`: the counit of `Lv^* ⊣ Rv_*` on `D_qc` is invertible (`Rv_*` is fully
  faithful: Stacks 08GE, AxiomMath's `isIso_etaleDerivedModuleAdjunction_counit_of_mono`);
* `openKernel`: the kernel of `Lv^* : D_qc(X) ⥤ D_qc(V)` is detected by a single compact object
  `K` killed by `Lv^*`: if every map `K⟦n⟧ ⟶ E` vanishes, the unit `E ⟶ Rv_*Lv^*E` is invertible.
  `K` is the perfect generator of `D_{qc,T}(X)` of Stacks 0AEC (AxiomMath's
  `exists_isPerfect_generator_of_supported`), compact by Stacks 09M8 (AxiomMath's
  `isCompactObject_iff_isPerfect`); the cone of the unit is supported on `T` (Stacks 08GF,
  `Spaces.Duality.exists_triangle_unit`) and right orthogonal to the shifts of `K`;
* `exists_kill_open`: the core of **Stacks 0A9C** for spaces: a map `α : c ⟶ E` in `D_qc(X)`
  from a compact (= perfect) `c` to an `E` vanishing on `V` is killed by some `s : c' ⟶ c` with
  `c'` compact and `Lv^*s` invertible (`exists_kill_of_locallySmall`).

Nothing is assumed: every input is an AxiomMath theorem proved in `SpacesVerified`.

## Main results

* `isZero_iff_isZero_obj`: An object of a full subcategory of a preadditive category is zero iff its
  underlying object is.
* `offOpen`: `T = |X| ∖ |V|`, the closed complement of an open subspace.
* `openAdj`: `Lv^* ⊣ Rv_*` on `D_qc` (AxiomMath's `quasicoherentDerivedModuleAdjunction`).
* `isIso_openAdj_counit`: The counit of `Lv^* ⊣ Rv_*` on `D_qc` is invertible.
* `isCompact_compl_offOpen`: `|X| ∖ T = |V|` is quasi-compact (`V` is quasi-compact, `v` being
  quasi-compact).
* `openKernel`: The kernel of `Lv^* : D_qc(X) ⥤ D_qc(V)` is detected by one compact object killed by
  `Lv^*`.
* `exists_kill_open`: The core of Stacks 0A9C for algebraic spaces.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.LP26 RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An object of a full subcategory of a preadditive category is zero iff its underlying object
is. -/
theorem isZero_iff_isZero_obj {C : Type*} [Category* C] [Preadditive C] {P : ObjectProperty C}
    (E : P.FullSubcategory) : IsZero E ↔ IsZero E.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  constructor
  · intro h
    exact congrArg (fun f => f.hom) h
  · intro h
    exact ObjectProperty.hom_ext _ h

section Open

variable {V X : AlgebraicSpaces B S hS} (v : V ⟶ X)

/-- `T = |X| ∖ |V|`, the closed complement of an open subspace. -/
abbrev offOpen : Set (points B S hS X.1) := (Set.range (pointsMap B S hS V.1 v.hom))ᶜ

variable (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)

include hv in
theorem isClosed_offOpen : IsClosed (offOpen v) :=
  (isOpenMap_pointsMap_of_isOpenImmersion B S hS v.hom hv).isOpen_range.isClosed_compl

/-- `Lv^* ⊣ Rv_*` on `D_qc` (AxiomMath's `quasicoherentDerivedModuleAdjunction`). -/
abbrev openAdj :=
  quasicoherentDerivedModuleAdjunction B S hS v hvqc (isQuasiSeparated_of_isOpenImmersion v hv)

/-- **The counit of `Lv^* ⊣ Rv_*` on `D_qc` is invertible** for an open immersion `v`
(Stacks 08GE). -/
theorem isIso_openAdj_counit : IsIso (openAdj v hv hvqc).counit := by
  have : Mono v := mono_of_isOpenImmersion v hv
  have hét := isEtale_of_isOpenImmersion B S hS hv
  have hc := openImmersionCounit B S hS v hét
  have : ∀ F, IsIso ((openAdj v hv hvqc).counit.app F) := fun F => by
    have h := isIso_pullPushAdj_counit_app v hét F.obj inferInstance
    refine (ObjectProperty.isIso_hom_iff _).1 ?_
    rw [ι_map_quasicoherentDerivedModuleAdjunction_counit_app]
    exact h
  exact NatIso.isIso_of_isIso_app _

end Open

section Kernel

variable (hZ : B.Contains (⊤_ Scheme.{u})) {V X : AlgebraicSpaces B S hS} (v : V ⟶ X)
  (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)

include hvqc hXqc in
/-- `|X| ∖ T = |V|` is quasi-compact (`V` is quasi-compact, `v` being quasi-compact). -/
theorem isCompact_compl_offOpen : _root_.IsCompact (offOpen v)ᶜ := by
  rw [compl_compl]
  have hVqc : IsQuasiCompactSpace B S hS V.1 := quasiCompactSource B S hS X.2 hXqc v.hom hvqc
  have : CompactSpace (points B S hS V.1) :=
    compactSpace_points_of_isQuasiCompactSpace B S hS V.2 hVqc
  exact isCompact_range (continuous_pointsMap B S hS v.hom)

include hZ hXqc hXqs in
attribute [local instance] Dqc_isTriangulated in
/-- **The kernel of `Lv^* : D_qc(X) ⥤ D_qc(V)` is detected by one compact object killed by
`Lv^*`**: the perfect generator `K` of `D_{qc,T}(X)`, `T = |X| ∖ |V|` (Stacks 0AEC, 09M8); an
object `E` with `Hom(K⟦n⟧, E) = 0` for all `n` has invertible unit `E ⟶ Rv_*Lv^*E`. -/
theorem openKernel :
    ∃ K : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactObject.{u} K ∧
      IsZero ((quasicoherentDerivedModulePullback v).obj K) ∧
      ∀ E, (∀ (n : ℤ) (g : K⟦n⟧ ⟶ E), g = 0) → IsIso ((openAdj v hv hvqc).unit.app E) := by
  obtain ⟨P, hPperf, hPqc, hPT, hPgen⟩ := tag0AEC B S hS hZ X hXqc hXqs (offOpen v)
    (isClosed_offOpen v hv) (isCompact_compl_offOpen v hvqc hXqc)
  let K : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 := ⟨P, hPqc⟩
  have hLP : IsZero ((pull v).obj P) :=
    pullbackDisjoint B S hS v (offOpen v) P hPT disjoint_compl_right
  refine ⟨K, (isCompactObject_iff_isPerfect X hXqc hXqs K).2 hPperf,
    (isZero_iff_isZero_obj _).2 hLP, ?_⟩
  intro E hE
  let P' : D B S hS X := P
  let Eo : D B S hS X := E.obj
  have hE' : ∀ (n : ℤ) (g : P'⟦n⟧ ⟶ Eo), g = 0 := by
    intro n g
    let e : ((K⟦n⟧).obj : D B S hS X) ≅ P'⟦n⟧ := ((ObjectProperty.ι _).commShiftIso n).app K
    let g' : K⟦n⟧ ⟶ E := ObjectProperty.homMk (e.hom ≫ g)
    have h2 : e.hom ≫ g = 0 := congrArg (fun f => f.hom) (hE n g')
    exact (cancel_epi e.hom).1 (h2.trans comp_zero.symm)
  obtain ⟨C, a, b, hT, hCT⟩ := exists_triangle_unit v (openImmersionCounit B S hS)
    (etaleRestrictionSupport B S hS) hv Eo
  have hPC : ∀ (n : ℤ) (g : P'⟦n⟧ ⟶ C), g = 0 := by
    intro n g
    have hδ : g ≫ b = 0 := by
      let e := (shiftFunctorAdd' (D B S hS X) (n - 1) 1 n (by omega)).app P'
      obtain ⟨h', hh'⟩ := (shiftFunctor (D B S hS X) (1 : ℤ)).map_surjective (e.inv ≫ g ≫ b)
      rw [hE' (n - 1) h', Functor.map_zero] at hh'
      rw [← cancel_epi e.inv, ← hh', comp_zero]
    obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₃ _ hT g hδ
    have hz : IsZero ((pull v).obj (P'⟦n⟧)) :=
      ((shiftFunctor _ n).map_isZero hLP).of_iso (((pull v).commShiftIso n).app P')
    have h0 : h = 0 :=
      ((pullPushAdj v).homEquiv _ _).symm.injective (hz.eq_of_src _ _)
    rw [hh, h0, zero_comp]
  have hEqc : Spaces.Dqc X ((push v).obj ((pull v).obj E.obj)) :=
    tag08FA B S hS v hvqc (isQuasiSeparated_of_isOpenImmersion v hv) _
      (tag08F4 B S hS v E.obj E.property)
  obtain ⟨Z', hZ', ⟨eZ⟩⟩ := (Spaces.Dqc X).ext_of_isTriangulatedClosed₃' _ hT E.property hEqc
  have hCqc : Spaces.Dqc X C := Spaces.Kernels.Dqc_of_iso eZ.symm hZ'
  have hz : IsZero C := (hPgen ⟨C, hCqc⟩ hCT).2 fun n g => hPC n g
  have hη : IsIso ((pullPushAdj v).unit.app E.obj) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hz
  refine (ObjectProperty.isIso_hom_iff _).1 ?_
  rw [ι_map_quasicoherentDerivedModuleAdjunction_unit_app]
  exact hη

include hZ hv hvqc hXqc hXqs in
/-- **The core of Stacks 0A9C for algebraic spaces**: for an open immersion `v : V ⟶ X`, `X`
quasi-compact and quasi-separated, `v` quasi-compact, every morphism `α : c ⟶ E` of `D_qc(X)` from
a compact (equivalently perfect) object to an object vanishing on `V` is killed by a compact
`s : c' ⟶ c` invertible on `V`. -/
theorem exists_kill_open {c E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
    (hc : IsCompactObject.{u} c) (α : c ⟶ E)
    (hE : IsZero ((quasicoherentDerivedModulePullback v).obj E)) :
    ∃ (c' : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (s : c' ⟶ c),
      IsCompactObject.{u} c' ∧ IsIso ((quasicoherentDerivedModulePullback v).map s) ∧
        s ≫ α = 0 := by
  obtain ⟨K, hKc, hLK, hloc⟩ := openKernel hZ v hv hvqc hXqc hXqs
  have := isIso_openAdj_counit v hv hvqc
  have : (quasicoherentDerivedModulePullback v).IsTriangulated :=
    (openAdj v hv hvqc).isTriangulated_leftAdjoint
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1 V.2
  exact exists_kill_of_locallySmall (openAdj v hv hvqc) (fun _ : PUnit.{u + 1} => K)
    (fun _ => hKc) (fun _ => hLK) (fun E hE => hloc E fun n g => hE PUnit.unit n g) hc α hE

end Kernel

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isIso_openAdj_counit
#print axioms RelativeFM.SpacesVerified.Duality.openKernel
#print axioms RelativeFM.SpacesVerified.Duality.exists_kill_open
