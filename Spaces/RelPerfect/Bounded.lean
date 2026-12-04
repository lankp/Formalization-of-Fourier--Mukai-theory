/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.RelPerfect.Inputs
import Spaces.Perfectness.Affine
import Spaces.BaseChange.PullPush
import Spaces.BoxGeneration.Lemma54
import Spaces.Conservative.Flat
import Spaces.QuasiPerfect.Bounded
import Spaces.RelativePerfect

/-!
# GL26 §4: boundedness in `D_qc`, Lemma 4.3 and Remark 4.2 (1), over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §4
(`sec:relative_perfect`).

* **Lemma 4.3** (`lem:finite_coh_dim_implies_restriction_to_bounded`): for a quasi-compact
  quasi-separated morphism `f : Y ⟶ X` of algebraic spaces with `X` quasi-compact,
  `Rf_* D^b_qc(Y) ⊆ D^b_qc(X)` (`dbqc_push_of_isQuasiCompact_of_isQuasiSeparated`;
  `dbqc_push_of_isQcqsHom` is the special case of a morphism of quasi-compact quasi-separated
  algebraic spaces).
* **Remark 4.2 (1)** (`rmk:relative_perfects1`): an `f`-perfect object lies in `D^b_qc(Y)`
  (`dbqc_of_isRelativelyPerfect`).
* The tools the rest of §4 uses: `D^b_qc` as "`D_qc`, in `D^{≥ a} ∩ D^{≤ b}` for some `a`, `b`"
  (`Perfectness.dbqc_iff`), its invariance under isomorphism (`Perfectness.dbqc_of_iso`), flat
  pullback preserves
  `D^b_qc` (`dbqc_pull_of_isFlat`), faithfully flat pullback reflects it on `D_qc`
  (`dbqc_of_dbqc_pull`, GL26 Lemma 2.15), the compatibility of `⊗^L` and `Lf^*` with a commutative
  square (`pullTensorSquareIso`), and an abstract criterion for a triangulated functor to reflect
  the `t`-structure (`isLE_of_isLE_obj`, `isGE_of_isGE_obj`).

## Proofs

*Lemma 4.3.*  GL26 reduces to quasi-coherent modules by the truncation triangles and applies Stacks
08FA.  Here the two bounds are AxiomMath's statements for complexes: `Rf_*` is left `t`-exact
(`isGE_push`, proved here from AxiomMath's left `t`-exactness of total right derived functors,
`Stacks.DerivedFunctor.isGE_totalRightDerived_obj`, and `smallEtaleDerivedModulePushforwardIso`,
both in the import closure), and Stacks 08FA (2) gives `N` with `Rf_*(D_qc ∩ D^{≤ c}) ⊆ D^{≤ c + N}`
(`LP26.Tag08FABoundInput`; this is where `f` quasi-compact quasi-separated and `X` quasi-compact are
used); `Rf_* D_qc ⊆ D_qc` is Stacks 08FA (1) (`Tag08FAInput`).

*Remark 4.2 (1).*  Take `A = 𝒪_X ∈ D^b_qc(X)`: `E ⊗^L Lf^*𝒪_X ≅ E ⊗^L 𝒪_Y ≅ E`.

*Flat pullback.*  For flat `f`, `Hⁱ(Lf^*M) ≅ f^*Hⁱ(M)` (`Conservative.homologyPullIsoOfIsFlat`), so
`Lf^*` preserves the vanishing of cohomology sheaves; for `f` flat and surjective it reflects it on
quasi-coherent cohomology
(`Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective`, GL26 Lemma 2.15).

## Scope

Remark 4.2 (2) is a comment; (3) and (4) (the characterization by quasi-coherent modules, and
finite Tor dimension) are not used in §4 and are not proved here.

## Assumptions

AxiomMath theorems only, as tagged inputs: `Tag08FAInput`, `LP26.Tag08FABoundInput` (4.3);
`Tag08F4Input`, `Conservative.FlatPullbackExactInput`,
`Conservative.FlatPullbackSupportInput`, `LP26.SupportEmptyInput` (flat pullback);
`QuasiPerfect.StructureSheafQcohInput` (4.2 (1)).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.RelPerfect

open RelativeFM.Spaces RelativeFM.Spaces.Statements

/-! ### A triangulated functor that reflects the `t`-structure -/

section TReflect

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (t₁ : TStructure C) (t₂ : TStructure D)
  (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] (P : ObjectProperty C)

include t₁ t₂ in
/-- Let `G` be a triangulated functor between pretriangulated categories with `t`-structures and
`P` a property of objects stable under the truncations, such that on `P` the functor `G` preserves
`D^{≤ n}` and `D^{≥ n}` and reflects zero objects.  Then `G` reflects `D^{≤ n}` on `P`:
`G(τ_{> n} X)` is in `D^{≥ n + 1}`, and in `D^{≤ n}` as the third vertex of the image of the
truncation triangle, hence zero. -/
theorem isLE_of_isLE_obj
    (htr : ∀ (X : C) (n : ℤ), P X → P ((t₁.truncLE n).obj X) ∧ P ((t₁.truncGT n).obj X))
    (hle : ∀ (X : C) (n : ℤ), P X → t₁.IsLE X n → t₂.IsLE (G.obj X) n)
    (hge : ∀ (X : C) (n : ℤ), P X → t₁.IsGE X n → t₂.IsGE (G.obj X) n)
    (hzero : ∀ X : C, P X → IsZero (G.obj X) → IsZero X)
    (X : C) (hX : P X) (n : ℤ) (h : t₂.IsLE (G.obj X) n) : t₁.IsLE X n := by
  rw [t₁.isLE_iff_isZero_truncGT_obj]
  refine hzero _ (htr X n hX).2 ?_
  have h₁ : t₂.IsGE (G.obj ((t₁.truncGT n).obj X)) (n + 1) :=
    hge _ _ (htr X n hX).2 inferInstance
  have h₂ : t₂.IsLE (G.obj ((t₁.truncLE n).obj X)) n := hle _ _ (htr X n hX).1 inferInstance
  have hT := rot_of_distTriang _ (G.map_distinguished _ (t₁.triangleLEGT_distinguished n X))
  have h₃ : t₂.IsLE ((G.obj ((t₁.truncLE n).obj X))⟦(1 : ℤ)⟧) n :=
    have := t₂.isLE_shift (G.obj ((t₁.truncLE n).obj X)) n 1 (n - 1)
    t₂.isLE_of_le _ (n - 1) n
  have h₄ : t₂.IsLE (G.obj ((t₁.truncGT n).obj X)) n := t₂.isLE₂ _ hT n h h₃
  exact t₂.isZero _ n (n + 1)

include t₁ t₂ in
/-- In the situation of `isLE_of_isLE_obj`, `G` reflects `D^{≥ n}` on `P`. -/
theorem isGE_of_isGE_obj
    (htr : ∀ (X : C) (n : ℤ), P X → P ((t₁.truncLE n).obj X) ∧ P ((t₁.truncGT n).obj X))
    (hle : ∀ (X : C) (n : ℤ), P X → t₁.IsLE X n → t₂.IsLE (G.obj X) n)
    (hge : ∀ (X : C) (n : ℤ), P X → t₁.IsGE X n → t₂.IsGE (G.obj X) n)
    (hzero : ∀ X : C, P X → IsZero (G.obj X) → IsZero X)
    (X : C) (hX : P X) (n : ℤ) (h : t₂.IsGE (G.obj X) n) : t₁.IsGE X n := by
  rw [t₁.isGE_iff_isZero_truncLE_obj (n - 1) n (by lia)]
  refine hzero _ (htr X (n - 1) hX).1 ?_
  have h₁ : t₂.IsGE (G.obj ((t₁.truncGT (n - 1)).obj X)) n :=
    hge _ _ (htr X (n - 1) hX).2 inferInstance
  have h₂ : t₂.IsLE (G.obj ((t₁.truncLE (n - 1)).obj X)) (n - 1) :=
    hle _ _ (htr X (n - 1) hX).1 inferInstance
  have hT := inv_rot_of_distTriang _
    (G.map_distinguished _ (t₁.triangleLEGT_distinguished (n - 1) X))
  have h₃ : t₂.IsGE ((G.obj ((t₁.truncGT (n - 1)).obj X))⟦(-1 : ℤ)⟧) n :=
    have := t₂.isGE_shift (G.obj ((t₁.truncGT (n - 1)).obj X)) n (-1) (n + 1)
    t₂.isGE_of_ge _ n (n + 1)
  have h₄ : t₂.IsGE (G.obj ((t₁.truncLE (n - 1)).obj X)) n := t₂.isGE₂ _ hT n h₃ h
  exact t₂.isZero _ (n - 1) n

end TReflect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D^b_qc` -/

/- `D^b_qc(X)` as "`D_qc(X)`, in `D^{≥ a} ∩ D^{≤ b}` for some `a`, `b`", its invariance under
isomorphism and `𝒪_X[0] ∈ D^b_qc(X)` are `Perfectness.dbqc_iff`, `Perfectness.dbqc_of_iso`,
`Perfectness.dbqc_unitD` (`Spaces/Perfectness/Affine.lean`). -/

/-! ### Lemma 4.3 -/

section LeftTExact

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance 5000] modulePushforward_additive

/-- **`Rf_*` is left `t`-exact** for every morphism `f : Y ⟶ X` of algebraic spaces: if
`K ∈ D^{≥ n}(𝒪_Y)` then `Rf_*K ∈ D^{≥ n}(𝒪_X)`.  `Rf_*` is the total right derived functor of the
direct image of modules (AxiomMath's `smallEtaleDerivedModulePushforwardIso`), and such a functor
is left `t`-exact (AxiomMath's `Stacks.DerivedFunctor.isGE_totalRightDerived_obj`).  This is the
proof of AxiomMath's `isGE_derivedModulePushforward_obj_of_isGE`, whose module is outside the
import closure. -/
theorem isGE_push {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (K : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2)) (n : ℤ) (hK : K.IsGE n) :
    ((push f).obj K).IsGE n := by
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have := hK
  have h := Stacks.DerivedFunctor.isGE_totalRightDerived_obj (modulePushforward B S hS f) K n
  exact ⟨(DerivedCategory.TStructure.t.ge n).prop_of_iso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app K).symm h.ge⟩

end LeftTExact

/-- **Lemma 4.3** (`lem:finite_coh_dim_implies_restriction_to_bounded`):
`Rf_* D^b_qc(Y) ⊆ D^b_qc(X)` for `f : Y ⟶ X` quasi-compact and quasi-separated with `X`
quasi-compact. -/
theorem dbqc_push_of_isQuasiCompact_of_isQuasiSeparated (h08FA : Tag08FAInput B S hS) (h08FAb :
    LP26.Tag08FABoundInput B S hS)
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : Dbqc Y E) :
    Dbqc X ((push f).obj E) := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (Perfectness.dbqc_iff E).1 hE
  obtain ⟨N, hN⟩ := h08FAb f hfqc hfqs hXqc
  exact (Perfectness.dbqc_iff _).2
    ⟨⟨a, b + N, isGE_push f E a ha, hN E hq b hb⟩, h08FA f hfqc hfqs E hq⟩

/-- **Lemma 4.3** (`lem:finite_coh_dim_implies_restriction_to_bounded`), the special case of a
morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces
(`Duality.IsQcqsHom hZ f` and `X` quasi-compact): `Rf_* D^b_qc(Y) ⊆ D^b_qc(X)`. -/
theorem dbqc_push_of_isQcqsHom (h08FA : Tag08FAInput B S hS)
    (h08FAb : LP26.Tag08FABoundInput B S hS)
    {hZ : B.Contains (⊤_ Scheme.{u})} {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : Duality.IsQcqsHom hZ f) (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y}
    (hE : Dbqc Y E) : Dbqc X ((push f).obj E) :=
  dbqc_push_of_isQuasiCompact_of_isQuasiSeparated h08FA h08FAb f hf.qc hf.qs hXqc hE

/-! ### Flat pullback and boundedness -/

section Flat

variable (h08F4 : Tag08F4Input B S hS) (hex : Conservative.FlatPullbackExactInput B S hS)

include h08F4 hex in
/-- **Flat pullback preserves `D^b_qc`**: for `f : Y ⟶ X` flat, `Lf^* D^b_qc(X) ⊆ D^b_qc(Y)`
(Stacks 08F4, and `Hⁱ(Lf^*E) ≅ f^*Hⁱ(E)`). -/
theorem dbqc_pull_of_isFlat {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsFlatHom f)
    {E : D B S hS X} (hE : Dbqc X E) : Dbqc Y ((pull f).obj E) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩ := hE
  have := Conservative.modulePullback_additive' f
  exact ⟨⟨⟨a, fun i hi => ((modulePullback B S hS f).map_isZero (ha i hi)).of_iso
      (Conservative.homologyPullIsoOfIsFlat hex f hf i E)⟩,
    ⟨b, fun i hi => ((modulePullback B S hS f).map_isZero (hb i hi)).of_iso
      (Conservative.homologyPullIsoOfIsFlat hex f hf i E)⟩⟩, h08F4 f E hq⟩

variable (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)

include hex hsupp hempty in
/-- **Faithfully flat pullback reflects boundedness on `D_qc`** (GL26 Lemma 2.15,
`lem:zero_object_via_covers`, last clause): for `f : Y ⟶ X` flat and surjective and
`E ∈ D_qc(X)`, `Lf^*E ∈ D^b_qc(Y)` implies `E ∈ D^b_qc(X)`. -/
theorem dbqc_of_dbqc_pull {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) {E : D B S hS X} (hE : Dqc X E)
    (h : Dbqc Y ((pull f).obj E)) : Dbqc X E := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := h
  exact ⟨⟨⟨a, fun i hi =>
      Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective hex hsupp
          hempty f hf hs E i (hE i) (ha i hi)⟩,
    ⟨b, fun i hi =>
      Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective hex hsupp
          hempty f hf hs E i (hE i) (hb i hi)⟩⟩, hE⟩

end Flat

/-! ### `⊗^L`, `Lf^*` and a commutative square -/

/-- `Lq^*(E ⊗^L F) ≅ Lq^*E ⊗^L Lq^*F` (Stacks 07A4, AxiomMath's
`smallEtaleDerivedPullbackTensorIso`). -/
def pullTensorIso {V Y : AlgebraicSpaces B S hS} (q : V ⟶ Y) (E F : D B S hS Y) :
    (pull q).obj (tensorObj E F) ≅ tensorObj ((pull q).obj E) ((pull q).obj F) :=
  (smallEtaleDerivedPullbackTensorIso q).app (E, F)

/-- For a commutative square `q ≫ f = g ≫ p`, `Lq^* Lf^* A ≅ Lg^* Lp^* A` (Stacks 0D6D,
`BaseChange.pullComp`). -/
def pullSquareIso {V U Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} {p : U ⟶ X} {q : V ⟶ Y}
    {g : V ⟶ U} (w : q ≫ f = g ≫ p) (A : D B S hS X) :
    (pull q).obj ((pull f).obj A) ≅ (pull g).obj ((pull p).obj A) :=
  ((BaseChange.pullComp B S hS q f).app A).symm ≪≫ eqToIso (by rw [w]) ≪≫
    (BaseChange.pullComp B S hS g p).app A

/-- For a commutative square `q ≫ f = g ≫ p` of algebraic spaces,
`Lq^*(E ⊗^L Lf^*A) ≅ Lq^*E ⊗^L Lg^*(Lp^*A)`. -/
def pullTensorSquareIso {V U Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} {p : U ⟶ X}
    {q : V ⟶ Y} {g : V ⟶ U} (w : q ≫ f = g ≫ p) (E : D B S hS Y) (A : D B S hS X) :
    (pull q).obj (tensorObj E ((pull f).obj A)) ≅
      tensorObj ((pull q).obj E) ((pull g).obj ((pull p).obj A)) :=
  pullTensorIso q E ((pull f).obj A) ≪≫
    ((tensor V).obj ((pull q).obj E)).mapIso (pullSquareIso w A)

/-! ### Remark 4.2 (1) -/

/-- **Remark 4.2 (1)** (`rmk:relative_perfects1`): an `f`-perfect object of `D_qc(Y)` lies in
`D^b_qc(Y)` (take `A = 𝒪_X`: `E ⊗^L Lf^*𝒪_X ≅ E ⊗^L 𝒪_Y ≅ E`).  For every morphism `f`
(Definition 4.1). -/
theorem dbqc_of_isRelativelyPerfect (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS Y}
    (hE : IsRelativelyPerfect f E) : Dbqc Y E :=
  Perfectness.dbqc_of_iso
    (((tensor Y).obj E).mapIso (BoxGeneration.pullUnitIso f) ≪≫
      (smallEtaleDerivedTensorProduct B S hS Y).unitIso E)
    (hE.2 _ (Perfectness.dbqc_unitD hO X))

end RelativeFM.Spaces.RelPerfect
