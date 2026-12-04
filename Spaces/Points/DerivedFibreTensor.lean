/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import StacksFrontier.Homology.Tor.DerivedTensorComparisonLeft

/-!
# Derived base change of any complex is its derived tensor product with the algebra

For a commutative ring `R`, a commutative `R`-algebra `S` (for instance a residue field `κ(p)`)
and **any** `K ∈ D(R)` (no boundedness), the degree-`i` cohomology of the derived base change
`K ⊗ᴸ_R S`, computed in `D(S)` by AxiomMath's `totalDerivedExtensionScalars`, vanishes iff that
of the canonical derived tensor product `K ⊗ᴸ_R S[0]` in `D(R)` does
(`isZero_homology_extendScalars_iff`).  AxiomMath proves this for pseudo-coherent `K` and
`S = κ(p)` (`StacksDraft.Perfect.nonempty_restrictScalars_homology_fibre_iso_homology_`
`derivedTensor_residueField`, `Homology/Perfect/DerivedTensorFibre.lean`); the argument is the
same with a K-flat representative of `K` (Stacks 06Y4) in place of a bounded-above finite free
one: both functors are computed on a K-flat complex termwise (Stacks 064K, 06Y5), and the two
termwise complexes agree after
restriction of scalars.  This is one ingredient of GL26 **Lemma 2.9**
(`lem:support_is_cohomological_for_finite_type_cohomology`).

The private helpers of `DerivedTensorFibre.lean` are reproduced here (they are not exported).

No inputs: AxiomMath definitions and theorems of the `Spaces` import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

attribute [local instance] HasDerivedCategory.standard

namespace RelativeFM.Spaces.Points.DerivedNakayama

/-- An `A`-algebra `B`, viewed as an `A`-module, is the restriction of scalars of `B`. -/
def algebraRestrictScalarsIso (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ModuleCat.of A B ≅
      (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B) :=
  LinearEquiv.toModuleIso
    (m₂ := ((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)).isModule)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Algebra.smul_def r x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Restricting the base change `S ⊗_R -` back to `R` is tensoring with `S`. -/
def extendRestrictScalarsTensorIso {R : Type u} [CommRing R] (S : Type u) [CommRing S]
    [Algebra R S] :
    ModuleCat.extendScalars (algebraMap R S) ⋙ ModuleCat.restrictScalars (algebraMap R S) ≅
      (curriedTensor (ModuleCat.{u} R)).obj (ModuleCat.of R S) :=
  (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
      ModuleCat.extendScalars (algebraMap R S) ⋙
          ModuleCat.restrictScalars (algebraMap R S) ≅
        (curriedTensor (ModuleCat.{u} R)).obj
          ((ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S))) ≪≫
    (curriedTensor (ModuleCat.{u} R)).mapIso (algebraRestrictScalarsIso R S).symm

/-- The termwise base change of `P` to `S`, restricted back to `R`, is `S` tensored termwise. -/
def extendRestrictScalarsComplexIso {R : Type u} [CommRing R] (S : Type u) [CommRing S]
    [Algebra R S] (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≅
      (((curriedTensor (ModuleCat.{u} R)).obj (ModuleCat.of R S)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P :=
  (NatIso.mapHomologicalComplex (extendRestrictScalarsTensorIso S) (ComplexShape.up ℤ)).app P

/-- Restriction of scalars does not change the vanishing of a cohomology module. -/
theorem isZero_homology_mapRestrictScalars_iff {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) (X : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) :
    IsZero ((((ModuleCat.restrictScalars f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X).homology i) ↔
      IsZero (X.homology i) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff, HomologicalComplex.exactAt_iff,
    ShortComplex.moduleCat_exact_iff, ShortComplex.moduleCat_exact_iff]
  rfl

/-- The derived tensor product of a K-flat complex with a module in degree zero is the module
tensored termwise into the complex. -/
theorem nonempty_derivedTensor_single_iso_tensorComplex {R : Type u} [CommRing R]
    (T : CochainComplex.DerivedTensor.DerivedTensorProduct R)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : CochainComplex.KFlat.{u, u} P)
    (N : ModuleCat.{u} R) :
    Nonempty ((T.tensor.obj (DerivedCategory.Q.obj P)).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N) ≅
        DerivedCategory.Q.obj
          ((((curriedTensor (ModuleCat.{u} R)).obj N).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)) := by
  refine (CochainComplex.DerivedTensor.OneSided.nonempty_comparisonLeft_of_kFlat T P
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N) hP).map fun e => ?_
  exact (T.tensor.obj (DerivedCategory.Q.obj P)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app N) ≪≫ e ≪≫
    DerivedCategory.Q.mapIso
      (HomologicalComplex.mapBifunctorSingleRightIso (curriedTensor (ModuleCat.{u} R)) P N ≪≫
        (NatIso.mapHomologicalComplex
          ((BraidedCategory.curriedBraidingNatIso (ModuleCat.{u} R)).app N).symm
          (ComplexShape.up ℤ)).app P)

/-- **Derived base change and the derived tensor product with `S[0]`, for any `K ∈ D(R)`**: for a
commutative `R`-algebra `S`, `Hⁱ(K ⊗ᴸ_R S)` (in `D(S)`, AxiomMath's
`totalDerivedExtensionScalars`) vanishes iff `Hⁱ(K ⊗ᴸ_R S[0])` (in `D(R)`) does. -/
theorem isZero_homology_extendScalars_iff {R : Type u} [CommRing R] (S : Type u) [CommRing S]
    [Algebra R S] (K : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap R S)).functor.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
        (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.obj K).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R S)))) := by
  obtain ⟨P, q, hP, -, hq, -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u} ((DerivedCategory.Q).objPreimage K)
  have : IsIso (DerivedCategory.Q.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  let e : DerivedCategory.Q.obj P ≅ K :=
    asIso (DerivedCategory.Q.map q) ≪≫ (DerivedCategory.Q).objObjPreimageIso K
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    (algebraMap R S)
  let PS := ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P
  have hc : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hP
  let eA : PS.homology i ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj (D.functor.obj K) :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).app PS).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).mapIso
        ((@asIso _ _ _ _ (D.comparison.app P) hc).symm ≪≫ D.functor.mapIso e)
  have e₂ := (nonempty_derivedTensor_single_iso_tensorComplex
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R) P hP (ModuleCat.of R S)).some
  let eB : (((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj PS).homology i ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
        (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.obj K).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R S))) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
        (extendRestrictScalarsComplexIso S P) ≪≫
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app _).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso
        (e₂.symm ≪≫ Iso.app
          ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.mapIso e) _)
  rw [← eA.isZero_iff, ← eB.isZero_iff,
    isZero_homology_mapRestrictScalars_iff (algebraMap R S)]

end RelativeFM.Spaces.Points.DerivedNakayama
