/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.OpenKernel
import SpacesVerified.InternalHom
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackPerfect

/-!
# Stacks 0A9C for algebraic spaces: killing a map into an object supported off an open

A step of GL26 §2.3 (`sec:duality`) over algebraic spaces, towards the open locality of `p^×`
(Neeman 2023, Construction 9.4; Stacks 0A9P).  **Stacks 0A9C**, case (2): let `X` be a
quasi-compact and quasi-separated algebraic space, `v : V ⟶ X` a quasi-compact open immersion,
and `α : P ⟶ E` a morphism of `D(𝒪_X)` with `P` pseudo-coherent and `E ∈ D^+_qc(X)` vanishing on
`V`.  Then there are a perfect `I` and `s : I ⟶ 𝒪_X`, invertible on `V`, with
`I ⊗^L P ⟶ 𝒪_X ⊗^L P ≅ P ⟶ E` zero (`exists_annihilator`).

The proof is the source's.  `R = R𝓗om(P, E)` has quasi-coherent cohomology (Stacks 0A8A,
`tag0A8A`) and vanishes on `V` (`Lv^*R ≅ R𝓗om(Lv^*P, Lv^*E) = 0`, `v` étale: AxiomMath's
`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`).  The transpose `α' : 𝒪_X ⟶ R` of
`𝒪_X ⊗ P ≅ P ⟶ E` under `- ⊗ P ⊣ R𝓗om(P, -)` (Stacks 08J8, `Spaces.tensorSheafHomAdj`) goes out of
the compact object `𝒪_X` (Stacks 09M8; `isPerfect_unit`), so it is killed by a compact
`s : I ⟶ 𝒪_X` invertible on `V` (`exists_kill_open`, the core of 0A9C); naturality of the
adjunction turns `s ≫ α' = 0` into the vanishing of `I ⊗ P ⟶ P ⟶ E`.

Nothing is assumed.

## Main results

* `exists_annihilator`: Stacks 0A9C (case (2)).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.LP26 RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hZ : B.Contains (⊤_ Scheme.{u})) {V X : AlgebraicSpaces B S hS} (v : V ⟶ X)
  (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)

include hZ hv hvqc hXqc hXqs in
/-- **Stacks 0A9C** (case (2)) for algebraic spaces: a map `α : P ⟶ E` with `P` pseudo-coherent
and `E ∈ D^+_qc(X)` vanishing on the open `V` is killed by `I ⊗^L P ⟶ 𝒪_X ⊗^L P ≅ P` for some
perfect `I` with a map `s : I ⟶ 𝒪_X` invertible on `V`. -/
theorem exists_annihilator {P E : D B S hS X} (hP : IsPseudoCoherent X P) (hE : DplusQc X E)
    (hEV : IsZero ((pull v).obj E)) (α : P ⟶ E) :
    ∃ (I : D B S hS X) (s : I ⟶ structureObj X), Spaces.Perf X I ∧ IsIso ((pull v).map s) ∧
      ((tensor X).map s).app P ≫ (tensorLeftUnitor X).hom.app P ≫ α = 0 := by
  let adj := tensorSheafHomAdj P
  let R : D B S hS X := sheafHomObj P E
  have hRqc : Spaces.Dqc X R := sheafHomObj_mem_Dqc_of_isPseudoCoherent (tag0A8A B S hS) hP hE
  have hét := isEtale_of_isOpenImmersion B S hS hv
  have hRV : IsZero ((pull v).obj R) := by
    have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale v hét P E
    refine IsZero.of_iso ?_ (asIso (smallEtaleDerivedPullbackSheafHomMap v P E))
    have := (tensorSheafHomAdj ((pull v).obj P)).right_adjoint_additive
    exact ((sheafHom V).obj (op ((pull v).obj P))).map_isZero hEV
  let c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
    ⟨structureObj X, Dqc_structureObj X⟩
  let Rq : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 := ⟨R, hRqc⟩
  have hc : IsCompactObject.{u} c :=
    (isCompactObject_iff_isPerfect X hXqc hXqs c).2 (isPerfect_unit X)
  let α' : structureObj X ⟶ R := adj.homEquiv _ _ ((tensorLeftUnitor X).hom.app P ≫ α)
  obtain ⟨c', s, hc', hs, hsα⟩ := exists_kill_open hZ v hv hvqc hXqc hXqs hc
    (ObjectProperty.homMk α' : c ⟶ Rq) ((isZero_iff_isZero_obj _).2 hRV)
  let I : D B S hS X := c'.obj
  let sI : I ⟶ structureObj X := s.hom
  refine ⟨I, sI, (isCompactObject_iff_isPerfect X hXqc hXqs c').1 hc',
    (ObjectProperty.isIso_hom_iff _).2 hs, ?_⟩
  have h0 : sI ≫ α' = 0 := congrArg (fun f => f.hom) hsα
  have h1 := adj.homEquiv_naturality_left_symm sI α'
  rw [h0, Equiv.symm_apply_apply] at h1
  have h2 : (adj.homEquiv _ _).symm (0 : I ⟶ R) = 0 := by
    have := adj.right_adjoint_additive
    have := adj.left_adjoint_additive
    rw [Adjunction.homEquiv_counit]
    have h3 : ((tensor X).flip.obj P).map (0 : I ⟶ R) = 0 := Functor.map_zero _ _ _
    rw [h3, zero_comp]
  rw [h2] at h1
  exact h1.symm

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.exists_annihilator
