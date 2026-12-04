/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.Discharge
import SpacesVerified.Mates
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorCoherence

/-!
# GL26 Lemma 2.13 (`Δ` and monoidal parts) and Lemma 10.2 over algebraic spaces, unconditional

Guisado Villalgordo–Lank (GL26):

* the tagged input `Spaces.Mates.PullTensorAssocInput` (Stacks 07A4 with 0FPT: the isomorphism of
  07A4 is compatible with the associators of `⊗^L`) is discharged by AxiomMath's
  `smallEtaleDerivedPullbackTensorIso_associativity` (`pullTensorAssoc`);
* **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal part: `Lg^*` is a monoidal functor on
  `D(𝒪)` and on `D_qc` (`pullMonoidal_unconditional`, `pullQcMonoidal_unconditional`, with the
  tensor structure the isomorphism of 07A4: `pullQcMonoidal_unconditional_δ_hom`);
* **Lemma 2.13**, `Δ` part: `Lf^*`, `Rf_*` are triangulated on `D_qc`, `Lf^* ⊣ Rf_*` commutes
  with shifts, and the pseudofunctoriality isomorphisms are `Δ`-isomorphisms
  (`lemma_2_13_delta_*_unconditional`);
* **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) on `D_qc`: the mate equation
  (`mateEquiv_alphaQc_eq_betaQc_unconditional`), the counit and unit squares, and the form from
  flatness
  (`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat_unconditional`: `α^K` (Lemma 6.11), `β^K` (Lemma
  10.1) are
  isomorphisms and mates), with non-vacuity
  `isIso_alphaQc_betaQc_and_mateEquiv_eq_id_unconditional`.

The statements are those of `Spaces/Mates/MonoidalPull.lean`, `Spaces/Mates/DeltaQc.lean` and
`Spaces/BaseChange/Lemma102.lean`, with their inputs proved in `SpacesVerified`.

## Main results

* `pullTensorAssoc`: Stacks 07A4 with 0FPT.
* `pullPushDataQc`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `pullMonoidal_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `pullQcMonoidal_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `pullQcMonoidal_unconditional_δ_hom`: The tensor structure map of `pullQcMonoidal_unconditional`
  is the isomorphism of Stacks 07A4.
* `dqcRestriction_pull_isTriangulated_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `dqcRestriction_push_isTriangulated_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `dqcRestriction_adj_commShift_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `dqcRestriction_pullComp_hom_commShift_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `dqcRestriction_pullId_hom_commShift_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `dqc_pushComp_hom_commShift_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `dqc_pushId_hom_commShift_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `counitSquare_alphaQc_betaQc_unconditional`: Lemma 10.2
  (`lem:integral_transform_is_morphism_of_adjoints`).
* `unitSquare_alphaQc_betaQc_unconditional`: Lemma 10.2.
* `isIso_alphaQc_betaQc_and_mateEquiv_eq_id_unconditional`: Lemma 10.2
  (`lem:integral_transform_is_morphism_of_adjoints`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

/- `pullPseudofunctor` is a `def` (see its docstring); the proofs of this file read its components
through instance search, so it is reducible here. -/
set_option allowUnsafeReducibility true in
attribute [local reducible] RelativeFM.Spaces.BaseChange.pullPseudofunctor

open RelativeFM.Spaces RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Input

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 07A4 with 0FPT**, proved: the isomorphism `Lg^*(A ⊗^L A') ≅ Lg^*A ⊗^L Lg^*A'` is
compatible with the associators (AxiomMath's `smallEtaleDerivedPullbackTensorIso_associativity`). -/
theorem pullTensorAssoc : Mates.PullTensorAssocInput B S hS := by
  intro X X' g A A' A''
  exact smallEtaleDerivedPullbackTensorIso_associativity g A A' A''

end Input

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 2.13, monoidal part -/

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the adjoint pair of pseudofunctors,
unconditional: on the category `Sp` of quasi-compact quasi-separated algebraic spaces,
`X ↦ D_qc(X)` with `f ↦ Lf^*`, `f ↦ Rf_*`, their composition isomorphisms, the adjunctions
`Lf^* ⊣ Rf_*` and the conjugacy of the composition isomorphisms form a `PullPushData`
(`Spaces.Mates.dqcPullPushData` with Stacks 08F4 and 08FA proved). -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(adjoint pair of pseudofunctors)"]
abbrev pullPushDataQc (hZ : B.Contains (⊤_ Scheme.{u})) :
    BaseChangeMates.PullPushData (Sp B S hS hZ) :=
  dqcPullPushData hZ (tag08F4 B S hS) (tag08FA B S hS)

section Monoidal

variable {X X' : AlgebraicSpaces B S hS}

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal, unconditional: `Lg^*` is a monoidal
functor on `D(𝒪)` (`Spaces.Mates.pullMonoidal` with its input proved). -/
@[instance_reducible]
def pullMonoidal_unconditional (g : X' ⟶ X) :
    @Functor.Monoidal (D B S hS X) _ (monoidalD X) (D B S hS X') _ (monoidalD X') (pull g) :=
  pullMonoidal (pullTensorAssoc B S hS) g

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal, unconditional: `Lg^*` is a monoidal
functor on `D_qc` (`Spaces.Mates.pullQcMonoidal` with its inputs proved). -/
@[instance_reducible, paper GL26 "lem:spacey_Lipman_Hashimoto" "(monoidal, f^*)"]
def pullQcMonoidal_unconditional (g : X' ⟶ X) :
    @Functor.Monoidal _ _ (monoidalDqc X (tag08F5 B S hS)) _ _ (monoidalDqc X' (tag08F5 B S hS))
      (Spaces.pullQc (tag08F4 B S hS) g) :=
  pullQcMonoidal (pullTensorAssoc B S hS) (tag08F4 B S hS) (tag08F5 B S hS) g

/-- The tensor structure map of `pullQcMonoidal_unconditional` is the isomorphism of Stacks
07A4. -/
theorem pullQcMonoidal_unconditional_δ_hom (g : X' ⟶ X) (K L : (Spaces.Dqc X).FullSubcategory) :
    (@Functor.OplaxMonoidal.δ _ _ (monoidalDqc X (tag08F5 B S hS)) _ _
        (monoidalDqc X' (tag08F5 B S hS)) _
        (pullQcMonoidal_unconditional g).toOplaxMonoidal K L).hom =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (K.obj, L.obj) :=
  rfl

end Monoidal

/-! ### Lemma 2.13, `Δ` part -/

section Delta

variable {hZ : B.Contains (⊤_ Scheme.{u})} {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`, unconditional: `Lf^*` is triangulated on
`D_qc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, f^*)"]
theorem dqcRestriction_pull_isTriangulated_unconditional :
    haveI := dqcRestriction_isTriangulated hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS)
    ((dqcRestriction hZ (tag08F4 B S hS) (tag08FA B S hS)).pull f).IsTriangulated :=
  dqcRestriction_pull_isTriangulated hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS) f

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`, unconditional: `Rf_*` is triangulated on
`D_qc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, f_*)"]
theorem dqcRestriction_push_isTriangulated_unconditional :
    haveI := dqcRestriction_isTriangulated hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS)
    ((dqcRestriction hZ (tag08F4 B S hS) (tag08FA B S hS)).push f).IsTriangulated :=
  dqcRestriction_push_isTriangulated hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS) f

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`, unconditional: `Lf^* ⊣ Rf_*` on `D_qc`
commutes with the shifts. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, adjunction)"]
theorem dqcRestriction_adj_commShift_unconditional :
    haveI := dqcRestriction_isTriangulated hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS)
    ((dqcRestriction hZ (tag08F4 B S hS) (tag08FA B S hS)).adj f).CommShift ℤ :=
  dqcRestriction_adj_commShift hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS) f

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`, unconditional: `L(f ≫ g)^* ≅ Lf^* Lg^*`
on `D_qc` is a `Δ`-isomorphism. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, d_{f,g})"]
theorem dqcRestriction_pullComp_hom_commShift_unconditional :
    haveI := dqcRestriction_isTriangulated hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS)
    NatTrans.CommShift ((dqcRestriction hZ (tag08F4 B S hS) (tag08FA B S hS)).pullComp f g).hom ℤ :=
  dqcRestriction_pullComp_hom_commShift hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS) f g

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`, unconditional: `L(𝟙)^* ≅ 𝟭` on `D_qc` is
a `Δ`-isomorphism. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, d for identities)"]
theorem dqcRestriction_pullId_hom_commShift_unconditional (X : Sp B S hS hZ) :
    haveI := dqcRestriction_isTriangulated hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS)
    NatTrans.CommShift ((dqcRestriction hZ (tag08F4 B S hS) (tag08FA B S hS)).pullId X).hom ℤ :=
  dqcRestriction_pullId_hom_commShift hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS) X

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`, unconditional: `R(f ≫ g)_* ≅ Rg_* Rf_*`
on `D_qc` is a `Δ`-isomorphism. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, c_{f,g})"]
theorem dqc_pushComp_hom_commShift_unconditional :
    haveI := dqcRestriction_isTriangulated hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS)
    NatTrans.CommShift (((dqc hZ (tag08F4 B S hS) (tag08FA B S hS)).pushComp f g).hom :
      (dqcRestriction hZ (tag08F4 B S hS) (tag08FA B S hS)).push (f ≫ g) ⟶
        (dqcRestriction hZ (tag08F4 B S hS) (tag08FA B S hS)).push f ⋙
          (dqcRestriction hZ (tag08F4 B S hS) (tag08FA B S hS)).push g) ℤ :=
  dqc_pushComp_hom_commShift hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS) f g

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`, unconditional: `R(𝟙)_* ≅ 𝟭` on `D_qc` is
a `Δ`-isomorphism. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, c for identities)"]
theorem dqc_pushId_hom_commShift_unconditional (X : Sp B S hS hZ) :
    haveI := dqcRestriction_isTriangulated hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS)
    NatTrans.CommShift (((dqc hZ (tag08F4 B S hS) (tag08FA B S hS)).pushId X).hom :
      (dqcRestriction hZ (tag08F4 B S hS) (tag08FA B S hS)).push (𝟙 X) ⟶
        𝟭 (Spaces.Dqc X.obj).FullSubcategory) ℤ :=
  dqc_pushId_hom_commShift hZ (tag08F4 B S hS) (tag08FA B S hS) (tag06UQ B S hS) X

end Delta

/-! ### Lemma 10.2 -/

section Lemma102

variable {C : FMCube (AlgebraicSpaces B S hS)} (hC : PushQcqs C) {K : D B S hS C.Y₁₂}
  (hK : Spaces.Dqc C.Y₁₂ K)

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`), the mate equation on
`D_qc`, unconditional: `β^K` is the right mate of `α^K`
(`Spaces.BaseChange.mateEquiv_alphaQc_eq_betaQc` with
its inputs proved). -/
@[paper GL26 "lem:integral_transform_is_morphism_of_adjoints"
  "cube hypotheses in place of Setup 2.20"]
theorem mateEquiv_alphaQc_eq_betaQc_unconditional :
    mateEquiv (adjQc (tag08F4 B S hS) (tag08FA B S hS) C.t₁ hC.qc_t₁ hC.qs_t₁)
        (adjQc (tag08F4 B S hS) (tag08FA B S hS) C.t₂ hC.qc_t₂ hC.qs_t₂)
        (alphaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK) =
      betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK :=
  mateEquiv_alphaQc_eq_betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK

/-- **Lemma 10.2**, the counit square (condition (2) of Lemma 7.4, `lem:morph_adj`), unconditional.
-/
theorem counitSquare_alphaQc_betaQc_unconditional :
    CounitSquare (adjQc (tag08F4 B S hS) (tag08FA B S hS) C.t₁ hC.qc_t₁ hC.qs_t₁)
      (adjQc (tag08F4 B S hS) (tag08FA B S hS) C.t₂ hC.qc_t₂ hC.qs_t₂)
      (alphaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK)
      (betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK) :=
  counitSquare_alphaQc_betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK

/-- **Lemma 10.2**, the unit square (condition (3) of Lemma 7.4, `lem:morph_adj`), unconditional. -/
theorem unitSquare_alphaQc_betaQc_unconditional :
    UnitSquare (adjQc (tag08F4 B S hS) (tag08FA B S hS) C.t₁ hC.qc_t₁ hC.qs_t₁)
      (adjQc (tag08F4 B S hS) (tag08FA B S hS) C.t₂ hC.qc_t₂ hC.qs_t₂)
      (alphaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK)
      (betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK) :=
  unitSquare_alphaQc_betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) for algebraic spaces,
unconditional: in a cube of algebraic spaces with `f'₁`, `f'₂` flat and `f'₁`, `g'₁`, `t₁`, `t₂`,
`t'` quasi-compact and quasi-separated, for `K ∈ D_qc(Y₁ ×_S Y₂)`, `α^K` (Lemma 6.11) and `β^K`
(Lemma 10.1) are isomorphisms of functors between the categories `D_qc` and are mates
(`Spaces.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat` with its inputs proved). -/
@[paper GL26 "lem:integral_transform_is_morphism_of_adjoints"
  "cube hypotheses in place of Setup 2.20, with α^K and β^K invertible"]
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat_unconditional (hfl₁ : IsFlat B S hS
    C.f'₁.hom)
    (hfl₂ : IsFlat B S hS C.f'₂.hom) (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) :
    IsIso (alphaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK) ∧
      IsIso (betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK) ∧
      mateEquiv (adjQc (tag08F4 B S hS) (tag08FA B S hS) C.t₁ hC.qc_t₁ hC.qs_t₁)
          (adjQc (tag08F4 B S hS) (tag08FA B S hS) C.t₂ hC.qc_t₂ hC.qs_t₂)
          (alphaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK) =
        betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS)
      hC hK
    (flatBaseChange B S hS) (compIsoAgree B S hS) (tag08IR B S hS) (torIndependentOfFlat B S hS)
    (torIndependentSymm B S hS) (tag08IN B S hS) hfl₁ hfl₂ hqc hqs

end Lemma102

/-- **Lemma 10.2 applies**, unconditional: the identity cube on a quasi-compact quasi-separated
algebraic space at the zero kernel (`Spaces.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq_id`).
-/
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_id_unconditional {hZ : B.Contains (⊤_ Scheme.{u})} (X
    : Sp B S hS hZ) :
    IsIso (alphaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) (pushQcqs_constFMCube X)
        (Spaces.Dqc_of_isZero (isZero_zeroObj X.obj))) ∧
      IsIso (betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) (pushQcqs_constFMCube X)
        (Spaces.Dqc_of_isZero (isZero_zeroObj X.obj))) ∧
      mateEquiv (adjQc (tag08F4 B S hS) (tag08FA B S hS) _ (pushQcqs_constFMCube X).qc_t₁
            (pushQcqs_constFMCube X).qs_t₁)
          (adjQc (tag08F4 B S hS) (tag08FA B S hS) _ (pushQcqs_constFMCube X).qc_t₂
            (pushQcqs_constFMCube X).qs_t₂)
          (alphaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) (pushQcqs_constFMCube X)
            (Spaces.Dqc_of_isZero (isZero_zeroObj X.obj))) =
        betaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) (pushQcqs_constFMCube X)
          (Spaces.Dqc_of_isZero (isZero_zeroObj X.obj)) :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq_id (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) X

end RelativeFM.SpacesVerified
