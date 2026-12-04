/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.Inputs
import Spaces.BaseChangeAdjoints.MonoidalMate
import Spaces.Mates.MonoidalPull
import Spaces.BaseChange.Cube
import Spaces.Mates.Qcqs

/-!
# The base change map `θ_□` is monoidal (Stacks 0H9A, cup products)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), proof of
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`): the left boundary of the diagram
`diag:relative_dual_base_change_compatibility` uses that the base change map
`α = θ_□ : Lg^* Rf_* ⟶ Rf'_* L(g')^*` (Stacks 07A7) is compatible with the relative cup products
`Rf_*A ⊗ Rf_*A' ⟶ Rf_*(A ⊗ A')` (Stacks 0B6C, 0H9A).  This is formal once the pseudofunctoriality
of `L(-)^*` is monoidal (GL26 Lemma 2.13, `lem:spacey_Lipman_Hashimoto`, monoidal part):

* `isMonoidal_moduleCompIso_hom`: the compositor `d_{f,g} : Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks
  0D6D is a monoidal natural isomorphism, for the monoidal structures `pullMonoidal` (Stacks 07A4);
* `isMonoidal_pullComp_hom`, `isMonoidal_pullComp_qc`: hence so are the composition isomorphisms of
  `pullPushData` on `D(𝒪)` (`pullComp_hom_eq`) and of `dqcPullPushData` on `D_qc`;
* `isMonoidal_lam_qc`: hence so is `λ_□` of `dqcPullPushData`;
* `isMonoidal_theta_qc`: hence (doctrinal adjunction, `isMonoidal_mateEquiv`) `θ_□` of
  `dqcPullPushData`, the mate of `λ_□`, is monoidal for the lax monoidal structures of `Rf_*`,
  `Rf'_*` as right adjoints (`Adjunction.rightAdjointLaxMonoidal`, whose tensorator is the relative
  cup product, `pushPairing_eq_μ`).

## Inputs

* `Mates.PullTensorCompInput` (`Spaces/Mates/Inputs.lean`): Stacks 07A4 is compatible with the
  compositors of 0D6D;
  AxiomMath's `smallEtaleDerivedPullbackTensorIso_comp`.
* `Mates.PullTensorAssocInput` (for `pullMonoidal`), `BaseChange.CompIsoAgreeInput` (two
  spellings of 0D6D), Stacks 08F4, 08F5, 08FA (for `D_qc`).

## Non-vacuity

The hypotheses are statements of AxiomMath theorems and a commutative square of `Sp`; the identity
square is one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space Functor.LaxMonoidal Functor.OplaxMonoidal

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hassoc : PullTensorAssocInput B S hS) (hcomp : PullTensorCompInput B S hS)

include hcomp in
/-- **The composition isomorphism of derived pullback is monoidal** (GL26 Lemma 2.13,
`lem:spacey_Lipman_Hashimoto`, monoidal part: `d_{f,g}` is a monoidal natural isomorphism): for
`f : X ⟶ Y`, `g : Y ⟶ Z`, the compositor `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks 0D6D
(`BaseChange.moduleCompIso`) is a monoidal natural transformation for the monoidal structures
`pullMonoidal` (Stacks 07A4).  The compatibility with `δ` is `PullTensorCompInput`; the one with
the units follows (`isMonoidal_of_δ`). -/
theorem isMonoidal_moduleCompIso_hom {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := monoidalD X; letI := monoidalD Y; letI := monoidalD Z
    letI := pullMonoidal hassoc f; letI := pullMonoidal hassoc g
    letI := pullMonoidal hassoc (f ≫ g)
    NatTrans.IsMonoidal (moduleCompIso f g).hom := by
  let := monoidalD X; let := monoidalD Y; let := monoidalD Z
  let := pullMonoidal hassoc f; let := pullMonoidal hassoc g
  let := pullMonoidal hassoc (f ≫ g)
  refine isMonoidal_of_δ _ fun A A' => ?_
  have h := NatTrans.congr_app (hcomp f g) (A, A')
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] at h
  rw [OplaxMonoidal.comp_δ, pullMonoidal_δ, pullMonoidal_δ, pullMonoidal_δ, Category.assoc]
  exact h

variable (hA : CompIsoAgreeInput B S hS)

include hA in
/-- The composition isomorphism `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` of `pullPushData` (AxiomMath's canonical
0D6D datum) is the inverse of the compositor `BaseChange.moduleCompIso` (the two spellings of 0D6D
agree, `CompIsoAgreeInput`). -/
theorem pullComp_hom_eq {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (BaseChange.pullComp B S hS f g).hom = (moduleCompIso f g).inv := by
  rw [BaseChange.pullComp, Iso.symm_hom, canon_iso_eq_compIso, ← hA]
  simp

include hcomp hA in
/-- **GL26 Lemma 2.13, monoidal (`d_{f,g}`), on `D(𝒪)`**: the composition isomorphism
`L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` of `pullPushData` is monoidal (`isMonoidal_moduleCompIso_hom`). -/
theorem isMonoidal_pullComp_hom {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := monoidalD X; letI := monoidalD Y; letI := monoidalD Z
    letI := pullMonoidal hassoc f; letI := pullMonoidal hassoc g
    letI := pullMonoidal hassoc (f ≫ g)
    NatTrans.IsMonoidal (BaseChange.pullComp B S hS f g).hom := by
  let := monoidalD X; let := monoidalD Y; let := monoidalD Z
  let := pullMonoidal hassoc f; let := pullMonoidal hassoc g
  let := pullMonoidal hassoc (f ≫ g)
  have := isMonoidal_moduleCompIso_hom hassoc hcomp f g
  rw [pullComp_hom_eq hA]
  infer_instance


variable (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  {hZ : B.Contains (⊤_ Scheme.{u})}

include hcomp hA in
/-- **GL26 Lemma 2.13, monoidal (`d_{f,g}`), on `D_qc`**: the composition isomorphism
`L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` of `dqcPullPushData` is monoidal for the monoidal structures
`pullQcMonoidal`.  Componentwise `isMonoidal_pullComp_hom`. -/
theorem isMonoidal_pullComp_qc {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := monoidalDqc X.obj h08F5; letI := monoidalDqc Y.obj h08F5
    letI := monoidalDqc Z.obj h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 f.hom
    letI := pullQcMonoidal hassoc h08F4 h08F5 g.hom
    letI := pullQcMonoidal hassoc h08F4 h08F5 (f ≫ g).hom
    NatTrans.IsMonoidal (F₁ := pullQc h08F4 (f ≫ g).hom)
      (F₂ := pullQc h08F4 g.hom ⋙ pullQc h08F4 f.hom)
      ((dqcPullPushData hZ h08F4 h08FA).pullComp f g).hom := by
  let := monoidalDqc X.obj h08F5; let := monoidalDqc Y.obj h08F5
  let := monoidalDqc Z.obj h08F5
  let := pullQcMonoidal hassoc h08F4 h08F5 f.hom
  let := pullQcMonoidal hassoc h08F4 h08F5 g.hom
  let := pullQcMonoidal hassoc h08F4 h08F5 (f ≫ g).hom
  have : IsIso (C := (Dqc X.obj).FullSubcategory)
      (((dqcPullPushData hZ h08F4 h08FA).pullComp f g).hom.app (𝟙_ (Dqc Z.obj).FullSubcategory)) :=
    Iso.isIso_hom (((dqcPullPushData hZ h08F4 h08FA).pullComp f g).app _)
  refine @isMonoidal_of_δ _ _ _ _ _ _ (pullQc h08F4 (f ≫ g).hom)
    (pullQc h08F4 g.hom ⋙ pullQc h08F4 f.hom) _ _ _ this fun A A' => ?_
  let := monoidalD X.obj; let := monoidalD Y.obj; let := monoidalD Z.obj
  let := pullMonoidal hassoc f.hom; let := pullMonoidal hassoc g.hom
  let := pullMonoidal hassoc (f.hom ≫ g.hom)
  have := isMonoidal_pullComp_hom hassoc hcomp hA f.hom g.hom
  have hD := NatTrans.IsMonoidal.app_tensor_comp_δ (BaseChange.pullComp B S hS f.hom g.hom).hom
    A.obj A'.obj
  apply ObjectProperty.hom_ext
  exact hD


/-- The identification `Lk₁^* = Lk₂^*` of `D_qc` along an equality `k₁ = k₂` is monoidal. -/
theorem isMonoidal_eqToHom_pullQc {X Y : AlgebraicSpaces B S hS} {k₁ k₂ : X ⟶ Y} (h : k₁ = k₂) :
    letI := monoidalDqc X h08F5; letI := monoidalDqc Y h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 k₁; letI := pullQcMonoidal hassoc h08F4 h08F5 k₂
    NatTrans.IsMonoidal (eqToHom (congrArg (fun k => pullQc h08F4 k) h)) := by
  subst h
  let := monoidalDqc X h08F5; let := monoidalDqc Y h08F5
  let := pullQcMonoidal hassoc h08F4 h08F5 k₁
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (pullQc h08F4 k₁)))

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

include hcomp hA in
/-- **`λ_□` of `D_qc` is monoidal**: for a commutative square of quasi-compact quasi-separated
spaces, the pseudofunctoriality isomorphism `λ_□ : Lq^* ⋙ L(p')^* ≅ Lp^* ⋙ L(q')^*` of
`dqcPullPushData` (composition isomorphisms of Stacks 0D6D) is a monoidal natural transformation for
the monoidal structures `pullQcMonoidal` (`isMonoidal_pullComp_qc`). -/
theorem isMonoidal_lam_qc (sq : CommSq p' q' q p) :
    letI := monoidalDqc X.obj h08F5; letI := monoidalDqc Z.obj h08F5
    letI := monoidalDqc X'.obj h08F5; letI := monoidalDqc Z'.obj h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 p.hom; letI := pullQcMonoidal hassoc h08F4 h08F5 q.hom
    letI := pullQcMonoidal hassoc h08F4 h08F5 p'.hom
    letI := pullQcMonoidal hassoc h08F4 h08F5 q'.hom
    NatTrans.IsMonoidal (F₁ := pullQc h08F4 q.hom ⋙ pullQc h08F4 p'.hom)
      (F₂ := pullQc h08F4 p.hom ⋙ pullQc h08F4 q'.hom)
      ((dqcPullPushData hZ h08F4 h08FA).lam sq).hom := by
  let := monoidalDqc X.obj h08F5; let := monoidalDqc Z.obj h08F5
  let := monoidalDqc X'.obj h08F5; let := monoidalDqc Z'.obj h08F5
  let := pullQcMonoidal hassoc h08F4 h08F5 p.hom; let := pullQcMonoidal hassoc h08F4 h08F5 q.hom
  let := pullQcMonoidal hassoc h08F4 h08F5 p'.hom; let := pullQcMonoidal hassoc h08F4 h08F5 q'.hom
  let := pullQcMonoidal hassoc h08F4 h08F5 (p' ≫ q).hom
  let := pullQcMonoidal hassoc h08F4 h08F5 (q' ≫ p).hom
  let c₁ : pullQc h08F4 (p' ≫ q).hom ≅ pullQc h08F4 q.hom ⋙ pullQc h08F4 p'.hom :=
    (dqcPullPushData hZ h08F4 h08FA).pullComp p' q
  let c₂ : pullQc h08F4 (q' ≫ p).hom ≅ pullQc h08F4 p.hom ⋙ pullQc h08F4 q'.hom :=
    (dqcPullPushData hZ h08F4 h08FA).pullComp q' p
  have : NatTrans.IsMonoidal c₁.hom := isMonoidal_pullComp_qc hassoc hcomp hA h08F4 h08F5 h08FA p' q
  have : NatTrans.IsMonoidal c₂.hom := isMonoidal_pullComp_qc hassoc hcomp hA h08F4 h08F5 h08FA q' p
  have := isMonoidal_eqToHom_pullQc hassoc h08F4 h08F5 (congrArg (fun k => k.hom) sq.w)
  have hlam : ((dqcPullPushData hZ h08F4 h08FA).lam sq).hom =
      c₁.inv ≫ eqToHom (congrArg (fun k => pullQc h08F4 k) (congrArg (fun k => k.hom) sq.w)) ≫
        c₂.hom := rfl
  rw [hlam]
  infer_instance

include hcomp hA in
/-- **The base change map `θ_□` of `D_qc` is monoidal** (Stacks 0H9A, the cup product part): for a
commutative square of quasi-compact quasi-separated spaces, `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of
`dqcPullPushData` (GL26 Lemma-Definition 7.13) is a monoidal natural transformation for the monoidal
structures `pullQcMonoidal` of the pullbacks and the lax monoidal structures
`Adjunction.rightAdjointLaxMonoidal` of `Rp_*`, `Rp'_*` (the relative cup products,
`pushPairing_eq_μ`).  Doctrinal adjunction (`isMonoidal_mateEquiv`) for `θ_□ = mate(λ_□)`, with
`λ_□` monoidal (`isMonoidal_lam_qc`).  (Comparing the components of `θ_□` on `D_qc` with those on
`D(𝒪)` instead makes the kernel unfold `PullPushData.theta`; see `Mates.isIso_theta_of_forall_app`.)
-/
theorem isMonoidal_theta_qc (sq : CommSq p' q' q p) :
    letI := monoidalDqc X.obj h08F5; letI := monoidalDqc Z.obj h08F5
    letI := monoidalDqc X'.obj h08F5; letI := monoidalDqc Z'.obj h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 p.hom; letI := pullQcMonoidal hassoc h08F4 h08F5 q.hom
    letI := pullQcMonoidal hassoc h08F4 h08F5 p'.hom
    letI := pullQcMonoidal hassoc h08F4 h08F5 q'.hom
    letI := @Adjunction.rightAdjointLaxMonoidal _ _ _ _ _ _ (pullQc h08F4 p.hom)
      (pushQc h08FA p.hom (isQcqsHom p).qc (isQcqsHom p).qs) ((dqcPullPushData hZ h08F4 h08FA).adj
          p) _
    letI := @Adjunction.rightAdjointLaxMonoidal _ _ _ _ _ _ (pullQc h08F4 p'.hom)
      (pushQc h08FA p'.hom (isQcqsHom p').qc (isQcqsHom p').qs)
      ((dqcPullPushData hZ h08F4 h08FA).adj p') _
    NatTrans.IsMonoidal
      (F₁ := pushQc h08FA p.hom (isQcqsHom p).qc (isQcqsHom p).qs ⋙ pullQc h08F4 q.hom)
      (F₂ := pullQc h08F4 q'.hom ⋙ pushQc h08FA p'.hom (isQcqsHom p').qc (isQcqsHom p').qs)
      ((dqcPullPushData hZ h08F4 h08FA).theta sq) := by
  let := monoidalDqc X.obj h08F5; let := monoidalDqc Z.obj h08F5
  let := monoidalDqc X'.obj h08F5; let := monoidalDqc Z'.obj h08F5
  let := pullQcMonoidal hassoc h08F4 h08F5 p.hom; let := pullQcMonoidal hassoc h08F4 h08F5 q.hom
  let := pullQcMonoidal hassoc h08F4 h08F5 p'.hom; let := pullQcMonoidal hassoc h08F4 h08F5 q'.hom
  have := isMonoidal_lam_qc hassoc hcomp hA h08F4 h08F5 h08FA sq
  exact isMonoidal_mateEquiv (G := pullQc h08F4 q.hom) (H := pullQc h08F4 q'.hom)
    (L₁ := pullQc h08F4 p.hom) (L₂ := pullQc h08F4 p'.hom) ((dqcPullPushData hZ h08F4 h08FA).adj p)
    ((dqcPullPushData hZ h08F4 h08FA).adj p') ((dqcPullPushData hZ h08F4 h08FA).lam sq).hom

end RelativeFM.Spaces.BaseChangeAdjoints
