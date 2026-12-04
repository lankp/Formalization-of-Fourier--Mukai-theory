/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.RelPerfect.Bounded
import Spaces.Conservative.QuasiAffine

/-!
# GL26 Lemma 4.4 (`lem:quasi_affine_reflects_boundedness`) over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §4,
**Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`): for a quasi-affine morphism
`f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`,
`Rf_*E ∈ D^b_qc(X)` implies `E ∈ D^b_qc(Y)`.

## What is proved

"`Rf_*` reflects boundedness on `D_qc(Y)`" is `PushReflectsBounded f`.

* `pushReflectsBounded_of_isAffineHom`: for `p` affine (Stacks 073H: `Rp_*` is `t`-exact and
  conservative on `D_qc`).
* `pushReflectsBounded_of_isOpenImmersion`: for `j` an open immersion (`Lj^* Rj_* ≅ id`, `j` flat).
* `pushReflectsBounded_comp_of_factorization`: **Lemma 4.4 for a morphism given with a
  factorization** `f = j ≫ p`, `j` a quasi-compact open immersion and `p` affine.  This is GL26's
  proof after Stacks 081X.
* `QuasiAffinePushReflectsBoundedStatement`: the paper's statement, proved in `SpacesVerified`
  (`quasiAffinePushReflectsBoundedStatement_unconditional`; see "Lemma 4.4 as stated").

## Lemma 4.4 as stated

As for Lemma 3.2 (`Spaces/Conservative/QuasiAffine.lean`, "Lemma 3.2 as stated"): the canonical
factorization `Y ⟶ \underline{Spec}_X(f_*𝒪_Y) ⟶ X` of a quasi-affine morphism (Stacks 081X, 086S;
AxiomMath's `directImageSpec`, `toDirectImageSpec`,
`isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec`) lives in AxiomMath modules whose import
closure contains `StacksFrontier.RingTheory.MilnorPatching.Relative`, outside the `Spaces` closure.
In `SpacesVerified`: for `f` quasi-affine and qcqs take `j = (toDirectImageSpec f).left` and `p` the
structure morphism of `directImageSpec f`, and apply `pushReflectsBounded_comp_of_factorization`;
this proves `QuasiAffinePushReflectsBoundedStatement`
(`SpacesVerified.quasiAffinePushReflectsBoundedStatement_unconditional`).

## Proof

*Affine `p`.*  On `D_qc(P)`, `Rp_*` preserves `D^{≤ n}` (Stacks 08F7/073H, `AffinePushIsLEInput`,
applied to `Rp_*` as a right derived functor of `p_*`: `pushUnit`) and `D^{≥ n}`
(`isGE_push`), and it reflects zero objects (Stacks 0E4R,
`Conservative.AffinePushforwardConservativeInput`); `D_qc(P)` is stable under the truncations
(Stacks 06UQ: `QuasiPerfect.QcohTruncLEInput`, `Tag06UQInput`).  By `isLE_of_isLE_obj` and
`isGE_of_isGE_obj` (`Spaces/RelPerfect/Bounded.lean`), `Rp_*` reflects `D^{≤ n}` and `D^{≥ n}` on
`D_qc(P)`.  GL26 says: "`Rf'_*` is conservative and `t`-exact".

*Open immersion `j`.*  The counit `Lj^* Rj_* E ⟶ E` is invertible (`LP26.OpenImmersionCounitInput`)
and `Lj^*` commutes with cohomology sheaves (`j` is étale), so `Rj_*E ∈ D^b_qc` gives
`E ≅ Lj^*Rj_*E ∈ D^b_qc` (Stacks 08F4).  No hypothesis on `E`.

*Factorization.*  `R(j ≫ p)_* ≅ Rp_* Rj_*` (Stacks 0D6E) and `Rj_*E ∈ D_qc(P)` (Stacks 08FA).

## Rendering

`pushReflectsBounded_comp_of_factorization` needs no quasi-compactness or quasi-separatedness of
`Y`, `X`.

## Assumptions

AxiomMath theorems only, as tagged inputs: `Tag06UQInput`, `Tag08F4Input`, `Tag08FAInput`,
`QuasiPerfect.QcohTruncLEInput`, `AffinePushIsLEInput`,
`Conservative.AffinePushforwardConservativeInput`, `LP26.OpenImmersionCounitInput`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.RelPerfect

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] modulePushforward_additive

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Rf_*` reflects boundedness on `D_qc`**: every `E ∈ D_qc(Y)` with `Rf_*E ∈ D^b_qc(X)` lies
in `D^b_qc(Y)` (the conclusion of GL26 Lemma 4.4, `lem:quasi_affine_reflects_boundedness`). -/
def PushReflectsBounded {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) : Prop :=
  ∀ E : D B S hS Y, Dqc Y E → Dbqc X ((push f).obj E) → Dbqc Y E

/-- **Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`), as stated in GL26: for a quasi-affine
morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces, `Rf_*` reflects boundedness
on `D_qc(Y)`.  Proved in `SpacesVerified` (`quasiAffinePushReflectsBoundedStatement_unconditional`;
module docstring, "Lemma 4.4
as stated"); `pushReflectsBounded_comp_of_factorization` is the case of a morphism given with its
factorization. -/
def QuasiAffinePushReflectsBoundedStatement (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (hZ : B.Contains (⊤_ Scheme.{u})) : Prop :=
  ∀ {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X), Duality.IsQcqsHom hZ f →
    IsQuasiCompactSpace B S hS X.1 → Statements.IsQuasiAffineHom f → PushReflectsBounded f

/-! ### `Rg_*` as a right derived functor of `g_*` -/

section RightDerived

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules

variable {W Y : AlgebraicSpaces B S hS}

/-- `Rg_* = Spaces.push g`, typed in the spelling `D(𝒪) = DerivedCategory (Modules …)` in which
AxiomMath states the right derived functors of the direct image of modules (as
`LP26.push_commShift` does; the two spellings are definitionally equal,
`Spaces.D_eq_derivedModules`). -/
abbrev pushM (g : W ⟶ Y) : DerivedCategory (Space.Modules.{u, u} B S hS W.1 W.2) ⥤
    DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2) :=
  push g

/-- The comparison `Q ∘ K(g_*) ⟶ Rg_* ∘ Q` exhibiting `Rg_* = Spaces.push g` as a right derived
functor of the direct image of modules `modulePushforward B S hS g`: the unit of the total right
derived functor, transported along AxiomMath's `smallEtaleDerivedModulePushforwardIso`. -/
def pushUnit (g : W ⟶ Y) :
    (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ pushM g :=
  (Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS g)).totalRightDerivedUnit
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) ≫
    Functor.whiskerLeft DerivedCategory.Qh (smallEtaleDerivedModulePushforwardIso B S hS g).inv

/-- `Rg_*`, with `pushUnit g`, is a right derived functor of `g_*` (Mathlib's
`Functor.isLeftKanExtension_iff_of_iso`). -/
instance pushUnit_isRightDerivedFunctor (g : W ⟶ Y) :
    (pushM g).IsRightDerivedFunctor (pushUnit g)
      (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) := by
  have h : (Stacks.DerivedFunctor.totalRightDerived
        (modulePushforward B S hS g)).IsRightDerivedFunctor
      ((Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS g)).totalRightDerivedUnit
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) :=
    inferInstance
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension] at h ⊢
  exact (Functor.isLeftKanExtension_iff_of_iso
    (smallEtaleDerivedModulePushforwardIso B S hS g).symm _ _ rfl).1 h

/-- **`Rg_*` preserves `D_qc ∩ D^{≤ c}` for `g` affine** (Stacks 08F7, 073H;
`AffinePushIsLEInput` at `Rg_* = Spaces.push g`). -/
theorem isLE_push_of_isAffineHom (hle : AffinePushIsLEInput B S hS) (g : W ⟶ Y)
    (hg : IsAffineHom B S hS g.hom) (E : D B S hS W) (hE : Dqc W E) (c : ℤ) (hc : E.IsLE c) :
    ((push g).obj E).IsLE c :=
  hle g (pushM g) (pushUnit g) hg E hE c hc

end RightDerived

/-! ### Affine morphisms -/

/-- **`Rp_*` reflects boundedness on `D_qc` for `p` affine** (GL26, proof of Lemma 4.4: "`Rf'_*` is
conservative and `t`-exact", Stacks 0E4R and 073H). -/
theorem pushReflectsBounded_of_isAffineHom (h06UQ : Tag06UQInput B S hS)
    (htr : QuasiPerfect.QcohTruncLEInput B S hS) (hle : AffinePushIsLEInput B S hS)
    (haff : Conservative.AffinePushforwardConservativeInput B S hS)
    {P X : AlgebraicSpaces B S hS} (p : P ⟶ X) (hp : IsAffineHom B S hS p.hom) :
    PushReflectsBounded p := by
  intro E hE h
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (Perfectness.dbqc_iff _).1 h
  have := Dqc_isTriangulated h06UQ P
  have : (Dqc P).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived P
  have htr' : ∀ (K : D B S hS P) (n : ℤ), Dqc P K →
      Dqc P ((DerivedCategory.TStructure.t.truncLE n).obj K) ∧
        Dqc P ((DerivedCategory.TStructure.t.truncGT n).obj K) := fun K n hK =>
    have h₁ := htr (X := P.1) (hX := P.2) K n hK
    ⟨h₁, (Dqc P).ext_of_isTriangulatedClosed₃
      ((DerivedCategory.TStructure.t.triangleLEGT n).obj K)
      (DerivedCategory.TStructure.t.triangleLEGT_distinguished n K) h₁ hK⟩
  have hle' : ∀ (K : D B S hS P) (n : ℤ), Dqc P K → K.IsLE n → ((push p).obj K).IsLE n :=
    fun K n hK hn => isLE_push_of_isAffineHom hle p hp K hK n hn
  have hge' : ∀ (K : D B S hS P) (n : ℤ), Dqc P K → K.IsGE n → ((push p).obj K).IsGE n :=
    fun K n _ hn => isGE_push p K n hn
  have hzero : ∀ K : D B S hS P, Dqc P K → IsZero ((push p).obj K) → IsZero K :=
    fun K hK hz => haff p hp K hK hz
  exact (Perfectness.dbqc_iff _).2 ⟨⟨a, b,
    isGE_of_isGE_obj DerivedCategory.TStructure.t DerivedCategory.TStructure.t (push p) (Dqc P)
      htr' hle' hge' hzero E hE a ha,
    isLE_of_isLE_obj DerivedCategory.TStructure.t DerivedCategory.TStructure.t (push p) (Dqc P)
      htr' hle' hge' hzero E hE b hb⟩, hE⟩

/-! ### Open immersions -/

/-- **`Rj_*` reflects boundedness for `j` an open immersion**: `E ≅ Lj^* Rj_* E`
(`LP26.OpenImmersionCounitInput`) and `Lj^*` preserves `D^b_qc` (`j` is étale).  For every
`E ∈ D(𝒪_Y)`. -/
theorem pushReflectsBounded_of_isOpenImmersion (h08F4 : Tag08F4Input B S hS)
    (hcounit : LP26.OpenImmersionCounitInput B S hS) {Y P : AlgebraicSpaces B S hS} (j : Y ⟶ P)
    (hj : IsOpenImmersion B S hS j.hom) : PushReflectsBounded j := by
  intro E _ h
  have hét := isEtale_of_isOpenImmersion B S hS hj
  have := LP26.mono_of_isOpenImmersion j hj
  have : IsIso ((pullPushAdj j).counit.app E) :=
    LP26.isIso_pullPushAdj_counit_app j hét E
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (hcounit j hét) E)
  refine Perfectness.dbqc_of_iso (asIso ((pullPushAdj j).counit.app E)) ?_
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩ := h
  exact ⟨⟨⟨a, fun i hi => LP26.isZero_homology_pull_of_isEtale j hét _ i (ha i hi)⟩,
    ⟨b, fun i hi => LP26.isZero_homology_pull_of_isEtale j hét _ i (hb i hi)⟩⟩,
    h08F4 j _ hq⟩

/-! ### Lemma 4.4 -/

/-- **Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`), **for a morphism given with its
factorization** `f = j ≫ p` through a quasi-compact open immersion `j : Y ⟶ P` and an affine
morphism `p : P ⟶ X`: for `E ∈ D_qc(Y)`, `R(j ≫ p)_*E ∈ D^b_qc(X)` implies `E ∈ D^b_qc(Y)`.  This is
GL26's proof after Stacks 081X; that every quasi-affine morphism of qcqs spaces has such a
factorization is proved in `SpacesVerified`, which gives GL26's Lemma 4.4
(`QuasiAffinePushReflectsBoundedStatement`,
`quasiAffinePushReflectsBoundedStatement_unconditional`). -/
theorem pushReflectsBounded_comp_of_factorization (h06UQ : Tag06UQInput B S hS) (h08F4 :
    Tag08F4Input B S hS)
    (h08FA : Tag08FAInput B S hS) (htr : QuasiPerfect.QcohTruncLEInput B S hS)
    (hle : AffinePushIsLEInput B S hS)
    (haff : Conservative.AffinePushforwardConservativeInput B S hS)
    (hcounit : LP26.OpenImmersionCounitInput B S hS) {Y P X : AlgebraicSpaces B S hS}
    (j : Y ⟶ P) (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom) :
    PushReflectsBounded (j ≫ p) := by
  intro E hE h
  have hqc : Dqc P ((push j).obj E) :=
    h08FA j hjqc (LP26.isQuasiSeparated_of_isOpenImmersion j hj) E hE
  have h₁ : Dbqc X ((push p).obj ((push j).obj E)) :=
    Perfectness.dbqc_of_iso ((smallEtaleDerivedPushforwardCompIso B S hS j p).app E).symm h
  exact pushReflectsBounded_of_isOpenImmersion h08F4 hcounit j hj E hE
    (pushReflectsBounded_of_isAffineHom h06UQ htr hle haff p hp _ hqc h₁)

end RelativeFM.Spaces.RelPerfect
