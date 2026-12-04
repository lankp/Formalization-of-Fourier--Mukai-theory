/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Perfectness.Inputs
import Spaces.BaseChange.Inputs
import Spaces.BoxGeneration.Lemma54

/-!
# GL26 Lemmas 3.1 and 3.3 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §3
(`sec:perfectness`), for a representative `i : Spec k ⟶ X` of a point of a quasi-separated
algebraic space `X` (`Statements.Representative`):

* **Lemma 3.1** (`lem:23`): `Ri_*E ∈ D^b_qc(X)` for every `E ∈ D^b_qc(Spec k)`
  (`dbqc_push_representative`); in particular `Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`
  (`dbqc_push_representative_unitD`).
* **Lemma 3.3** (`lem:34`): if `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` then `Li^*E ∈ D^b_qc(Spec k)`
  (`dbqc_pull_representative_of_dbqc_tensorObj_push`).

## Proofs

Both follow GL26.  `i` is affine because `X` is quasi-separated (Stacks 09TF, AxiomMath's
`isAffineHom_of_isArtinianRing`, imported).  For an affine `f`, `Rf_*` maps `D_qc` into `D_qc`
(Stacks 08FA, an affine morphism being quasi-compact and separated), preserves upper bounds on
`D_qc` (Stacks 08D5 (2), 073H: `AffinePushforwardLEInput`) and lower bounds
(`PushforwardGEInput`); this gives Lemma 3.1 directly, without GL26's decomposition of an object
of `D^b_qc(Spec k)` into shifts of `𝒪_{Spec k}`.  For Lemma 3.3 GL26 combines the projection
formula `Ri_*Li^*E ≅ E ⊗^L Ri_*𝒪_{Spec k}` (Stacks 08IN, `BaseChange.Tag08INInput`) with the fact
that `Ri_*` *reflects* boundedness on `D_qc` (GL26: "affineness of `i` implies
`𝓗^j(Ri_*A) ≅ i_*𝓗^j(A)`; thus Lemma 3.2 gives the boundedness").  Here the reflection is
`isLE_of_isLE_push` / `isGE_of_isGE_push`: for `F ∈ D_qc` and `Rf_*F ∈ D^{≤ b}`, the truncation
triangle `τ^{≤ b}F → F → τ^{≥ b+1}F →` is sent by the exact functor `Rf_*` to a triangle whose
third term lies in `D^{≤ b} ∩ D^{≥ b+1}`, hence vanishes, so `τ^{≥ b+1}F = 0` by the
conservativity of `Rf_*` on `D_qc` for affine `f`
(`Conservative.AffinePushforwardConservativeInput`, which is GL26 Lemma 3.2 for an affine
morphism); dually for lower bounds.

## Rendering

* The field `k` of a representative is one whose spectrum lies in the site (AxiomMath's model of
  `|X|`, see `Spaces/Statements/Notions.lean`).

## Inputs

`Spaces.Tag08F4Input`, `Spaces.Tag08FAInput`, `BaseChange.Tag08INInput`,
`Conservative.AffinePushforwardConservativeInput`, `QuasiPerfect.StructureSheafQcohInput`, and
`AffinePushforwardLEInput`, `PushforwardGEInput` (`Spaces/Perfectness/Inputs.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Perfectness

open RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Bounded objects -/

section Bounded

variable {X : AlgebraicSpaces B S hS}

/-- `E ∈ D^b_qc(X)` iff `E ∈ D_qc(X)` and `E ∈ D^{≥ a} ∩ D^{≤ b}` for some `a, b`. -/
theorem dbqc_iff (E : D B S hS X) :
    Dbqc X E ↔ (∃ a b : ℤ, E.IsGE a ∧ E.IsLE b) ∧ Dqc X E := by
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩
    exact ⟨⟨a, b, (DerivedCategory.isGE_iff E a).2 ha, (DerivedCategory.isLE_iff E b).2 hb⟩, hq⟩
  · rintro ⟨⟨a, b, ha, hb⟩, hq⟩
    exact ⟨⟨⟨a, fun n hn => DerivedCategory.isZero_of_isGE E a n hn⟩,
      ⟨b, fun n hn => DerivedCategory.isZero_of_isLE E b n hn⟩⟩, hq⟩

/-- `D_qc(X)` is closed under isomorphisms. -/
theorem dqc_of_iso {E F : D B S hS X} (e : E ≅ F) (hE : Dqc X E) : Dqc X F := fun n =>
  (SheafOfModules.isQuasicoherentOnSite _).prop_of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso e) (hE n)

/-- `D^b_qc(X)` is closed under isomorphisms. -/
theorem dbqc_of_iso {E F : D B S hS X} (e : E ≅ F) (hE : Dbqc X E) : Dbqc X F := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (dbqc_iff E).1 hE
  exact (dbqc_iff F).2 ⟨⟨a, b, DerivedCategory.TStructure.t.isGE_of_iso e a,
    DerivedCategory.TStructure.t.isLE_of_iso e b⟩, dqc_of_iso e hq⟩

/-- The truncation `τ^{≤ n}E` of `E ∈ D_qc(X)` lies in `D_qc(X)`. -/
theorem dqc_truncLE {E : D B S hS X} (hE : Dqc X E) (n : ℤ) :
    Dqc X ((DerivedCategory.TStructure.t.truncLE n).obj E) := fun i =>
  Stacks.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj
    (SheafOfModules.isQuasicoherentOnSite _) E hE n i

/-- The truncation `τ^{≥ n}E` of `E ∈ D_qc(X)` lies in `D_qc(X)`. -/
theorem dqc_truncGE {E : D B S hS X} (hE : Dqc X E) (n : ℤ) :
    Dqc X ((DerivedCategory.TStructure.t.truncGE n).obj E) := fun i =>
  Stacks.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj
    (SheafOfModules.isQuasicoherentOnSite _) E hE n i

end Bounded

/-! ### The derived direct image along an affine morphism -/

section Affine

variable {X Y : AlgebraicSpaces B S hS}

/-- An affine morphism of algebraic spaces is quasi-compact (AxiomMath's
`isQuasiCompact_of_isAffineHom'`). -/
theorem isQuasiCompact_of_isAffineHom (f : X ⟶ Y) (hf : Space.IsAffineHom B S hS f.hom) :
    IsQuasiCompact B S hS f.hom :=
  isQuasiCompact_of_isAffineHom' B S hS f.hom X.2 Y.2 hf

/-- An affine morphism of algebraic spaces is quasi-separated (it is separated, AxiomMath's
`isSeparated_of_isAffineHom`). -/
theorem isQuasiSeparated_of_isAffineHom (f : X ⟶ Y) (hf : Space.IsAffineHom B S hS f.hom) :
    IsQuasiSeparated B S hS f.hom :=
  isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isAffineHom B S hS f.hom X.2 Y.2 hf)

/-- `Rf_*` commutes with shifts (Mathlib's instance for a total right derived functor, as in
`Spaces/LP26/Recollement.lean`). -/
instance push_commShift' (f : X ⟶ Y) : (push f).CommShift ℤ :=
  inferInstanceAs ((smallEtaleDerivedModulePushforward B S hS f).CommShift ℤ)

/-- `Rf_*` is exact: the right adjoint of the exact `Lf^*`, the adjunction being compatible with
the shifts (AxiomMath's `smallEtaleDerivedModuleAdjunction_commShift`). -/
instance push_isTriangulated' (f : X ⟶ Y) : (push f).IsTriangulated :=
  (smallEtaleDerivedModuleAdjunction B S hS f).isTriangulated_rightAdjoint

/-- `Rf_*` maps `D_qc(X)` into `D_qc(Y)` for `f` affine (Stacks 08FA). -/
theorem dqc_push_of_isAffineHom (h08FA : Tag08FAInput B S hS) (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {E : D B S hS X} (hE : Dqc X E) :
    Dqc Y ((push f).obj E) :=
  h08FA f (isQuasiCompact_of_isAffineHom f hf) (isQuasiSeparated_of_isAffineHom f hf) E hE

/-- `Rf_*` preserves upper bounds on `D_qc(X)` for `f` affine (Stacks 08D5 (2), 073H). -/
theorem isLE_push_of_isAffineHom (hLE : AffinePushforwardLEInput B S hS) (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {E : D B S hS X} (hE : Dqc X E) (b : ℤ)
    (hb : E.IsLE b) : ((push f).obj E).IsLE b := by
  have := isGrothendieckAbelian_modules B S hS X.1 X.2
  have h := hLE f hf (Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    ((Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) E (fun i => hE i) b hb
  rw [DerivedCategory.isLE_iff] at h ⊢
  exact fun q hq => (h q hq).of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app E))

/-- `Rf_*` preserves lower bounds, for every `f`. -/
theorem isGE_push (hGE : PushforwardGEInput B S hS) (f : X ⟶ Y) (E : D B S hS X) (a : ℤ)
    (ha : E.IsGE a) : ((push f).obj E).IsGE a := by
  have := isGrothendieckAbelian_modules B S hS X.1 X.2
  have h := hGE f (Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    ((Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) E a ha
  rw [DerivedCategory.isGE_iff] at h ⊢
  exact fun q hq => (h q hq).of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app E))

/-- `Rf_*` maps `D^b_qc(X)` into `D^b_qc(Y)` for `f` affine. -/
theorem dbqc_push_of_isAffineHom (h08FA : Tag08FAInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS) (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {E : D B S hS X} (hE : Dbqc X E) :
    Dbqc Y ((push f).obj E) := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (dbqc_iff E).1 hE
  exact (dbqc_iff _).2 ⟨⟨a, b, isGE_push hGE f E a ha, isLE_push_of_isAffineHom hLE f hf hq b hb⟩,
    dqc_push_of_isAffineHom h08FA f hf hq⟩

/-- `A ∈ D^{≤ b}` gives `A[1] ∈ D^{≤ b}`. -/
theorem isLE_shift_one {Z : AlgebraicSpaces B S hS} (A : D B S hS Z) (b : ℤ) (h : A.IsLE b) :
    (A⟦(1 : ℤ)⟧).IsLE b := by
  have : (A⟦(1 : ℤ)⟧).IsLE (b - 1) := DerivedCategory.TStructure.t.isLE_shift A b 1 (b - 1)
  exact DerivedCategory.TStructure.t.isLE_of_le _ (b - 1) b

/-- `A ∈ D^{≥ a}` gives `A[-1] ∈ D^{≥ a}`. -/
theorem isGE_shift_neg_one {Z : AlgebraicSpaces B S hS} (A : D B S hS Z) (a : ℤ)
    (h : A.IsGE a) : (A⟦(-1 : ℤ)⟧).IsGE a := by
  have : (A⟦(-1 : ℤ)⟧).IsGE (a + 1) := DerivedCategory.TStructure.t.isGE_shift A a (-1) (a + 1)
  exact DerivedCategory.TStructure.t.isGE_of_ge _ a (a + 1)

/-- An object of `D^{≤ b} ∩ D^{≥ b + 1}` is zero. -/
theorem isZero_of_isLE_of_isGE {Z : AlgebraicSpaces B S hS} (A : D B S hS Z) (b : ℤ)
    (h₁ : A.IsLE b) (h₂ : A.IsGE (b + 1)) : IsZero A :=
  DerivedCategory.TStructure.t.isZero A b (b + 1)

/-- **`Rf_*` reflects upper bounds on `D_qc` for `f` affine**: if `F ∈ D_qc(X)` and
`Rf_*F ∈ D^{≤ b}` then `F ∈ D^{≤ b}`. -/
theorem isLE_of_isLE_push (hcons : Conservative.AffinePushforwardConservativeInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS) (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {F : D B S hS X} (hF : Dqc X F) (b : ℤ)
    (h : ((push f).obj F).IsLE b) : F.IsLE b := by
  set F₁ := (DerivedCategory.TStructure.t.truncLE b).obj F
  set F₃ := (DerivedCategory.TStructure.t.truncGE (b + 1)).obj F
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished b (b + 1) rfl F
  have hT' := rot_of_distTriang _ ((push f).map_distinguished _ hT)
  have h₁ : ((push f).obj F₁).IsLE b :=
    isLE_push_of_isAffineHom hLE f hf (dqc_truncLE hF b) b inferInstance
  have hle : ((push f).obj F₃).IsLE b :=
    DerivedCategory.TStructure.t.isLE₂ _ hT' b h (isLE_shift_one _ b h₁)
  have hz : IsZero ((push f).obj F₃) :=
    isZero_of_isLE_of_isGE _ b hle (isGE_push hGE f F₃ (b + 1) inferInstance)
  exact (DerivedCategory.TStructure.t.isLE_iff_isZero_truncGE_obj b (b + 1) rfl F).2
    (hcons f hf F₃ (dqc_truncGE hF (b + 1)) hz)

/-- Step of `isGE_of_isGE_push`: if `Rf_*F ∈ D^{≥ c + 1}` then `Rf_*τ^{≤ c}F ∈ D^{≥ c + 1}`
(the triangle `(Rf_*τ^{≥ c+1}F)[-1] → Rf_*τ^{≤ c}F → Rf_*F →`). -/
theorem isGE_push_truncLE (hGE : PushforwardGEInput B S hS) (f : X ⟶ Y) {F : D B S hS X}
    (c : ℤ) (h : ((push f).obj F).IsGE (c + 1)) :
    ((push f).obj ((DerivedCategory.TStructure.t.truncLE c).obj F)).IsGE (c + 1) := by
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished c (c + 1) rfl F
  have hT' := inv_rot_of_distTriang _ ((push f).map_distinguished _ hT)
  have h₃ : ((push f).obj ((DerivedCategory.TStructure.t.truncGE (c + 1)).obj F)).IsGE (c + 1) :=
    isGE_push hGE f _ (c + 1) inferInstance
  exact DerivedCategory.TStructure.t.isGE₂ _ hT' (c + 1) (isGE_shift_neg_one _ (c + 1) h₃) h

/-- Step of `isGE_of_isGE_push`: if `Rf_*τ^{≤ c}F ∈ D^{≥ c + 1}` then `τ^{≤ c}F = 0`, so
`F ∈ D^{≥ c + 1}`. -/
theorem isGE_succ_of_truncLE (hcons : Conservative.AffinePushforwardConservativeInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (f : X ⟶ Y) (hf : Space.IsAffineHom B S hS f.hom)
    {F : D B S hS X} (hF : Dqc X F) (c : ℤ)
    (hge : ((push f).obj ((DerivedCategory.TStructure.t.truncLE c).obj F)).IsGE (c + 1)) :
    F.IsGE (c + 1) := by
  have hle : ((push f).obj ((DerivedCategory.TStructure.t.truncLE c).obj F)).IsLE c :=
    isLE_push_of_isAffineHom hLE f hf (dqc_truncLE hF c) c inferInstance
  have hz0 := isZero_of_isLE_of_isGE _ c hle hge
  have hz : IsZero ((DerivedCategory.TStructure.t.truncLE c).obj F) :=
    hcons f hf _ (dqc_truncLE hF c) hz0
  exact (DerivedCategory.TStructure.t.isGE_iff_isZero_truncLE_obj c (c + 1) rfl F).2 hz

/-- **`Rf_*` reflects lower bounds on `D_qc` for `f` affine**: if `F ∈ D_qc(X)` and
`Rf_*F ∈ D^{≥ a}` then `F ∈ D^{≥ a}`. -/
theorem isGE_of_isGE_push (hcons : Conservative.AffinePushforwardConservativeInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS) (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {F : D B S hS X} (hF : Dqc X F) (a : ℤ)
    (h : ((push f).obj F).IsGE a) : F.IsGE a := by
  have e : a - 1 + 1 = a := by lia
  rw [← e] at h ⊢
  exact isGE_succ_of_truncLE hcons hLE f hf hF (a - 1) (isGE_push_truncLE hGE f (a - 1) h)

/-- **`Rf_*` reflects `D^b_qc` for `f` affine**: if `F ∈ D_qc(X)` and `Rf_*F ∈ D^b_qc(Y)` then
`F ∈ D^b_qc(X)`. -/
theorem dbqc_of_dbqc_push (hcons : Conservative.AffinePushforwardConservativeInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS) (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {F : D B S hS X} (hF : Dqc X F)
    (h : Dbqc Y ((push f).obj F)) : Dbqc X F := by
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (dbqc_iff _).1 h
  exact (dbqc_iff F).2 ⟨⟨a, b, isGE_of_isGE_push hcons hLE hGE f hf hF a ha,
    isLE_of_isLE_push hcons hLE hGE f hf hF b hb⟩, hF⟩

end Affine

/-! ### Representatives of points are affine -/

section Representatives

variable {X : AlgebraicSpaces B S hS}

/-- **A representative `Spec k ⟶ X` of a point of a quasi-separated algebraic space is
affine** (Stacks 09TF, AxiomMath's `isAffineHom_of_isArtinianRing`; GL26 uses it in the proofs of
Lemmas 3.1, 3.3 and 3.6). -/
theorem isAffineHom_representative (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (x : Representative X) :
    Space.IsAffineHom B S hS x.hom.hom :=
  isAffineHom_of_isArtinianRing B S hS hZ X.1 X.2 hXqs (CommRingCat.of x.carrier) x.contained
    ⟨x.toBase⟩ (yonedaEquiv.symm x.value)

end Representatives

/-! ### Lemma 3.1 -/

section Lemma31

variable {X : AlgebraicSpaces B S hS}

/-- **Lemma 3.1** (`lem:23`): let `X` be a quasi-separated algebraic space and
`i : Spec k ⟶ X` a representative of a point of `X`.  Then `Ri_*E ∈ D^b_qc(X)` for every
`E ∈ D^b_qc(Spec k)`.

The proof: `i` is affine (Stacks 09TF), and `Ri_*` maps `D^b_qc` into `D^b_qc` along an affine
morphism. -/
theorem dbqc_push_representative (h08FA : Tag08FAInput B S hS) (hLE : AffinePushforwardLEInput B S
    hS)
    (hGE : PushforwardGEInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (x : Representative X)
    {E : D B S hS x.space} (hE : Dbqc x.space E) : Dbqc X ((push x.hom).obj E) :=
  dbqc_push_of_isAffineHom h08FA hLE hGE x.hom (isAffineHom_representative hZ hXqs x) hE

/-- `𝒪_X[0] ∈ D^b_qc(X)` (Stacks 03DL(6) for `𝒪_X`, `QuasiPerfect.StructureSheafQcohInput`). -/
theorem dbqc_unitD (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
    (Y : AlgebraicSpaces B S hS) : Dbqc Y (unitD Y) :=
  (dbqc_iff _).2 ⟨⟨0, 0, inferInstance, inferInstance⟩, hO (X := Y.1) (hX := Y.2)⟩

/-- **Lemma 3.1** (`lem:23`) for `E = 𝒪_{Spec k}`, the case GL26 uses afterwards:
`Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`. -/
theorem dbqc_push_representative_unitD (h08FA : Tag08FAInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (x : Representative X) :
    Dbqc X ((push x.hom).obj (unitD x.space)) :=
  dbqc_push_representative h08FA hLE hGE hZ hXqs x (dbqc_unitD hO x.space)

end Lemma31

/-! ### Lemma 3.3 -/

section Lemma33

variable {X : AlgebraicSpaces B S hS}

/-- The projection formula for a representative: `E ⊗^L Ri_*𝒪_{Spec k} ≅ Ri_*Li^*E` for
`E ∈ D_qc(X)` (Stacks 08IN for the affine, hence quasi-compact and quasi-separated, `i`; the
braiding of `⊗^L`; `𝒪 ⊗^L K ≅ K`). -/
def projectionIso (h08IN : BaseChange.Tag08INInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (x : Representative X) (E : D B S hS X)
    (hE : Dqc X E) :
    tensorObj E ((push x.hom).obj (unitD x.space)) ≅ (push x.hom).obj ((pull x.hom).obj E) :=
  have hi := isAffineHom_representative hZ hXqs x
  haveI := h08IN x.hom (isQuasiCompact_of_isAffineHom x.hom hi)
    (isQuasiSeparated_of_isAffineHom x.hom hi) (unitD x.space) (hO (X := x.space.1)
      (hX := x.space.2)) E hE
  ((tensorBraiding X).app E).app _ ≪≫
    asIso (BaseChange.projectionFormulaMap x.hom (unitD x.space) E) ≪≫
    (push x.hom).mapIso (leftUnitIso _)

/-- **Lemma 3.3** (`lem:34`): let `X` be a quasi-separated algebraic space and
`i : Spec k ⟶ X` a representative of a point of `X`.  If `E ∈ D_qc(X)` and
`E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`, then `Li^*E ∈ D^b_qc(Spec k)`.

The proof is GL26's: the
projection formula gives `Ri_*Li^*E ∈ D^b_qc(X)`, and `Ri_*` reflects boundedness on `D_qc` since
`i` is affine. -/
theorem dbqc_pull_representative_of_dbqc_tensorObj_push (h08F4 : Tag08F4Input B S hS) (h08IN :
    BaseChange.Tag08INInput B S hS)
    (hcons : Conservative.AffinePushforwardConservativeInput B S hS)
    (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
    (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (x : Representative X) {E : D B S hS X}
    (hE : Dqc X E) (h : Dbqc X (tensorObj E ((push x.hom).obj (unitD x.space)))) :
    Dbqc x.space ((pull x.hom).obj E) :=
  dbqc_of_dbqc_push hcons hLE hGE x.hom (isAffineHom_representative hZ hXqs x)
    (h08F4 x.hom E hE) (dbqc_of_iso (projectionIso h08IN hO hZ hXqs x E hE) h)

end Lemma33

end RelativeFM.Spaces.Perfectness
