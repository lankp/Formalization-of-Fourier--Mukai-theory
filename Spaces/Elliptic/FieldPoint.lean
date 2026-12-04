/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.DerivedSplitting
import Spaces.Elliptic.ExtUnit
import Spaces.Elliptic.Inputs
import Spaces.Elliptic.SphericalFibre
import Spaces.Dbcoh.Reflecting

/-!
# `D^b_coh` of the spectrum of a field

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), proof of
**Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`): the twist argument on the fibre
`π : C ⟶ Spec k` uses two facts about `D(𝒪_{Spec k})`, for a field-valued point
`x : Spec k ⟶ X` of an algebraic space (`Representative X`):

* `homStructureObj_shift_eq_zero`: `Hom(𝒪, 𝒪[n]) = 0` for `n ≠ 0`;
* `exists_isColimit_cofan_of_dbCoh`: every object of `D^b_coh(Spec k)` is a finite coproduct of
  shifts `𝒪[n]`.

These are the premises `FieldPointExtStatement` and `FieldPointSplitStatement` of
`isEquivalenceOn_transformOver_diagIdeal_of_descentAscent_of_ellipticFibre`
(`Spaces/Elliptic/SphericalFibre.lean`): `fieldPointExt_of`, `fieldPointSplit_of`.

## Proof

* `Hom(𝒪, 𝒪[n]) = Hⁿ(Spec k, 𝒪)` on the small étale site for `n ≥ 0` (`homStructureObjAddEquiv`),
  which vanishes for `n > 0` because `Spec k` is affine (Stacks 03DW, the tagged input
  `AffineEtaleVanishingInput`); for `n < 0` it vanishes by the standard t-structure.
* For `V ∈ D^b_coh(Spec k)`: `Spec k` is Noetherian, so the cohomology sheaves of `V` are coherent
  (Stacks 08IK, `Dbcoh.dbCoh_iff_of_isNoetherian`); a coherent module on `Spec k` is a finite sum
  of copies of `𝒪` (the premise `FieldPointCoherentFreeStatement`); and a bounded complex whose
  cohomology objects are finite sums of `𝒪` splits as a finite sum of shifts of `𝒪`, because
  `Hom(𝒪, 𝒪[k]) = 0` for `k ≥ 2` (`DerivedSplitting.exists_isColimit_cofan_shift`).

## The premise `FieldPointCoherentFreeStatement`

Under the equivalence between quasi-coherent modules on the small étale site of an affine scheme
`Spec A` and `A`-modules (Stacks 03DX with 01I7), a coherent module on `Spec k` is a
finite-dimensional `k`-vector space, hence `k^r`.  The equivalence is AxiomMath's
`representedAffineAssociatedAdjunction` (`Spaces/AffineQuasicoherentDerivedEquivalence.lean`),
outside the `Spaces` import closure (2 400 modules more), so the statement is a premise, to be
discharged in `SpacesVerified` as `SpacesVerified/Equivalences/FieldDual.lean` discharges
`Equivalences.FieldDualStatement`.

## Inputs

`AffineEtaleVanishingInput` (Stacks 03DW); for the splitting also
`Supported.AffineQuasiSeparatedInput` (`Spec k` is quasi-separated) and `LP26.Tag08IKInput`
(Stacks 08IK).

## Non-vacuity

The hypotheses are about a representative `x` of a point, which exists for every point of every
algebraic space (Stacks 03BT); `FieldPointCoherentFreeStatement` holds for the zero module
(`fieldPointCoherentFree_of_isZero`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Kernels
  RelativeFM.Spaces.Elliptic.DerivedSplitting

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **A coherent module on the spectrum of a field is free of finite rank** (statement only; see
the module docstring): for a representative `x : Spec k ⟶ X` of a point of an algebraic space,
every coherent module on the small étale site of `Spec k` (`coh`: quasi-coherent and coherent) is
a finite coproduct of copies of the structure sheaf (`DerivedSplitting.IsFiniteSumOf`). -/
def FieldPointCoherentFreeStatement : Prop :=
  ∀ {X : AlgebraicSpaces B S hS} (x : Representative X)
    (M : Space.Modules.{u, u} B S hS x.space.1 x.space.2),
    coh x.space M → IsFiniteSumOf (SheafOfModules.unit _) M

/-- **Non-vacuity of `FieldPointCoherentFreeStatement`**: its conclusion holds for the zero
module (the empty coproduct). -/
theorem fieldPointCoherentFree_of_isZero {X : AlgebraicSpaces B S hS} (x : Representative X)
    {M : Space.Modules.{u, u} B S hS x.space.1 x.space.2} (hM : IsZero M) :
    IsFiniteSumOf (SheafOfModules.unit _) M :=
  .of_isZero _ hM

section Ext

variable (hV : AffineEtaleVanishingInput B S hS)

include hV in
/-- **`Hⁿ(Spec k, 𝒪) = 0` for `n > 0`** on the small étale site (Stacks 03DW), as an abelian
group (`globalSectionsAb`). -/
theorem isZero_rightDerived_globalSectionsAb_structure {X : AlgebraicSpaces B S hS}
    (x : Representative X) (n : ℕ) (hn : 0 < n) :
    IsZero (((globalSectionsAb B S hS x.space).rightDerived n).obj (SheafOfModules.unit _)) := by
  have h := hV (x.siteObject B S hS X.1) (inferInstanceAs (IsAffine (Spec (.of x.carrier))))
    (SheafOfModules.unit _) (SheafOfModules.isQuasicoherentOnSite_unit _) n hn
  let O := Stacks.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS x.space.1 x.space.2).O
  exact (Functor.map_isZero (forget₂ _ AddCommGrpCat.{u + 1}) h).of_iso
    ((Functor.rightDerivedCompIso
      (Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u} O)
      (forget₂ (ModuleCat.{u + 1} ↥(Stacks.Cohomology.SiteModules.GlobalSectionRing O))
        AddCommGrpCat.{u + 1}) n).app _)

include hV in
/-- **`Hom(𝒪, 𝒪[n]) = 0` for `n ≠ 0` on the spectrum of a field** (GL26, proof of Theorem 1.7,
`thm:elliptic_fibration_autoequivalence`): for a representative `x : Spec k ⟶ X` of a point of an
algebraic space, every morphism `𝒪_{Spec k} ⟶ 𝒪_{Spec k}[n]` in `D(𝒪_{Spec k})` with `n ≠ 0` is
zero.  For `n > 0` it is a class in `Hⁿ(Spec k, 𝒪) = 0` (`homStructureObjAddEquiv`, Stacks 03DW);
for `n < 0` the standard t-structure. -/
theorem homStructureObj_shift_eq_zero {X : AlgebraicSpaces B S hS} (x : Representative X)
    (n : ℤ) (hn : n ≠ 0) (g : structureObj x.space ⟶ (structureObj x.space)⟦n⟧) : g = 0 := by
  obtain ⟨m, rfl⟩ | hneg : (∃ m : ℕ, (m : ℤ) = n) ∨ n < 0 := by
    rcases le_or_gt 0 n with h | h
    · exact .inl ⟨n.toNat, Int.toNat_of_nonneg h⟩
    · exact .inr h
  · have hm : 0 < m := by lia
    let e := homStructureObjAddEquiv x.space (SheafOfModules.unit _) m
    have h0 : e g = 0 := by
      have := AddCommGrpCat.subsingleton_of_isZero
        (isZero_rightDerived_globalSectionsAb_structure hV x m hm)
      exact Subsingleton.elim _ _
    exact e.injective (h0.trans (map_zero e).symm)
  · have h₀ : (structureObj x.space).IsGE 0 := (DerivedCategory.isGE_iff _ 0).2
      fun i hi => isZero_homology_singleFunctor_obj _ (by lia)
    have h₁ : (structureObj x.space).IsLE 0 := (DerivedCategory.isLE_iff _ 0).2
      fun i hi => isZero_homology_singleFunctor_obj _ (by lia)
    have : ((structureObj x.space)⟦n⟧).IsGE (-n) :=
      (DerivedCategory.TStructure.t).isGE_shift _ 0 n (-n) (by lia)
    exact (DerivedCategory.TStructure.t).zero g 0 (-n) (by lia)

include hV in
/-- **`FieldPointExtStatement`** (`Spaces/Elliptic/SphericalFibre.lean`), from Stacks 03DW:
`homStructureObj_shift_eq_zero`. -/
theorem fieldPointExt_of : FieldPointExtStatement B S hS :=
  fun x n hn g => homStructureObj_shift_eq_zero hV x n hn g

end Ext

section Split

variable (hV : AffineEtaleVanishingInput B S hS) (hqsA : Supported.AffineQuasiSeparatedInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (hfree : FieldPointCoherentFreeStatement B S hS)

include hV hqsA h08IK hfree in
/-- **`D^b_coh` of the spectrum of a field is generated by `𝒪` as a semisimple category** (GL26,
proof of Theorem 1.7, `thm:elliptic_fibration_autoequivalence`): for a representative
`x : Spec k ⟶ X` of a point of an algebraic space, every `V ∈ D^b_coh(Spec k)` is a finite
coproduct in `D(𝒪_{Spec k})` of shifts `𝒪[n i]`.

Proof: the cohomology sheaves of `V` are coherent (Stacks 08IK on the Noetherian `Spec k`), hence
finite sums of `𝒪` (`FieldPointCoherentFreeStatement`), and `Hom(𝒪, 𝒪[k]) = 0` for `k ≥ 2`
(`homStructureObj_shift_eq_zero`), so `V` splits (`DerivedSplitting.exists_isColimit_cofan_shift`).
-/
theorem exists_isColimit_cofan_of_dbCoh (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (x : Representative X) (V : D B S hS x.space)
    (hVb : DbCoh x.space V) :
    ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (a : ∀ i, (structureObj x.space)⟦n i⟧ ⟶ V),
      Nonempty (IsColimit (Cofan.mk V a)) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hc⟩ := (Dbcoh.dbCoh_iff_of_isNoetherian h08IK hZ
    (Dbcoh.isNoetherianSpace_space hqsA hZ x) V).1 hVb
  exact exists_isColimit_cofan_shift (O := SheafOfModules.unit _)
    (fun k hk g => homStructureObj_shift_eq_zero hV x k (by lia) g) V a b
    ((DerivedCategory.isGE_iff V a).2 ha) ((DerivedCategory.isLE_iff V b).2 hb)
    (fun n => hfree x _ ⟨(hc n).toIsQuasicoherentOnSite, (hc n).toIsCoherentOnSite⟩)

include hV hqsA h08IK hfree in
/-- **`FieldPointSplitStatement`** (`Spaces/Elliptic/SphericalFibre.lean`), from Stacks 03DW,
Stacks 08IK and `FieldPointCoherentFreeStatement`: `exists_isColimit_cofan_of_dbCoh`. -/
theorem fieldPointSplit_of : FieldPointSplitStatement B S hS :=
  fun hZ {_} x V hVb => exists_isColimit_cofan_of_dbCoh hV hqsA h08IK hfree hZ x V hVb

end Split

end RelativeFM.Spaces.Elliptic
