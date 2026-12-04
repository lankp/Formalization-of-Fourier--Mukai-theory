/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.BaseChange
import Spaces.Mates.SplitUnit
import Spaces.Conservative.Flat

/-!
# Two complementary open and closed subspaces split `D_qc`

The derived-category step of **Lank 2026c, Proposition 1.4**, as used in GL26 Lemma 7.20
(`lem:characterize_tor-independence`), (1) ⟹ (3) (`Spaces/Mates/EssentiallyDense.lean`).

## Result

`exists_section_unit_of_clopen_pair`: let `i : U ⟶ W`, `j : V ⟶ W` be monomorphisms of algebraic
spaces, flat, quasi-compact and quasi-separated, whose images in `|W|` are disjoint and cover
`|W|` (two complementary open and closed subspaces).  Then for every `G ∈ D_qc(W)` the unit
`G ⟶ Ri_* Li^* G` has a section; indeed the pair of units `G ⟶ Ri_* Li^* G ⊞ Rj_* Lj^* G` is an
isomorphism (`isIso_unitPair_of_clopen_pair`).

## Proof

All in `D(𝒪)` and `D_qc`, with no computation on sheaves:

1. `isIso_counit_app_of_mono`: for a flat quasi-compact quasi-separated monomorphism `i`, the
   counit `Li^* Ri_* E ⟶ E` is invertible on `D_qc(U)`: the square `𝟙 ≫ i = 𝟙 ≫ i` is cartesian,
   flat base change (Stacks 08IR) makes its base change map invertible, and that map is the
   counit up to isomorphisms (`PullPushData.isIso_counit_app_of_isIso_theta_app`).
2. `isZero_pull_push_of_disjoint`: `Li^* Rj_* N = 0` for `N ∈ D_qc(V)`: by flat base change it is
   `Rp_* Lq^* N` for the projections of `U ×_W V`, an algebraic space without points, on which
   every object of `D(𝒪)` is zero (`isZero_of_isEmpty_points`: cohomology sheaves have empty
   support, Stacks 04K5).
3. `isIso_of_isIso_pull_pair`: `(Li^*, Lj^*)` jointly reflect isomorphisms of `D_qc(W)`
   (`isZero_of_isZero_pull_pair`: the proof of GL26 Lemma 2.14 in `Spaces/Conservative/Flat.lean`,
   for a jointly surjective pair instead of one surjective morphism).
4. So the pair of units `G ⟶ Ri_*Li^*G ⊞ Rj_*Lj^*G` is invertible (`isIso_map_unitPair`), and the
   first unit has a section (`exists_section_unit_of_isIso_unitPair`,
   `Spaces/Mates/SplitUnit.lean`).

## Assumptions

Tagged AxiomMath inputs only, all already in the tree: `Tag08IRInput`, `CompIsoAgreeInput`,
`TorIndependentOfFlatInput`, `TorIndependentSymmInput` (flat base change, as in
`isIso_theta_app_of_isFlat`), `Tag08F4Input`, `Tag08FAInput`, `Tag06UQInput`,
`Conservative.FlatPullbackExactInput`, `Conservative.FlatPullbackSupportInput`,
`LP26.SupportEmptyInput`.

## Non-vacuity

The hypotheses hold for the diagonal of a separated étale morphism and its complement
(`SepEtale.exists_complement`, `Spaces/Mates/EssentiallyDense.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.Mates

/- `tensorPullPushData` is a `def` (see its docstring); the proofs of this file read its
components through instance search, so it is reducible here. -/
set_option allowUnsafeReducibility true in
attribute [local reducible] RelativeFM.Spaces.BaseChange.tensorPullPushData

/- `pullPseudofunctor` is a `def` (see its docstring); the proofs of this file read its components
through instance search, so it is reducible here. -/
set_option allowUnsafeReducibility true in
attribute [local reducible] RelativeFM.Spaces.BaseChange.pullPseudofunctor

open RelativeFM.Spaces RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Empty

variable (hempty : LP26.SupportEmptyInput B S hS)

include hempty in
/-- On an algebraic space without points, every object of `D(𝒪)` is zero. -/
theorem isZero_of_isEmpty_points (P : AlgebraicSpaces B S hS)
    (hP : IsEmpty (points B S hS P.1)) (E : D B S hS P) : IsZero E :=
  Conservative.isZero_of_isZero_homology E fun _ =>
    (hempty P _).1 (Set.eq_empty_of_isEmpty _)

end Empty

section Pair

variable (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)

variable {W U V : AlgebraicSpaces B S hS} (i : U ⟶ W) (j : V ⟶ W)

include hex hsupp hempty in
/-- Two flat morphisms that are jointly surjective on points detect zero objects of `D_qc(W)`
(GL26 Lemma 2.14, `lem:faithfully_flat_is_conservative`, for a pair). -/
theorem isZero_of_isZero_pull_pair (hi : IsFlatHom i) (hj : IsFlatHom j)
    (hcov : ∀ x : points B S hS W.1, x ∈ Set.range (pointsMap B S hS U.1 i.hom) ∨
      x ∈ Set.range (pointsMap B S hS V.1 j.hom))
    (E : D B S hS W) (hE : Dqc W E) (h₁ : IsZero ((pull i).obj E))
    (h₂ : IsZero ((pull j).obj E)) : IsZero E := by
  refine Conservative.isZero_of_isZero_homology E fun n => (hempty W _).1 ?_
  have e₁ := (hempty U _).2 (((DerivedCategory.homologyFunctor _ n).map_isZero h₁).of_iso
    (Conservative.homologyPullIsoOfIsFlat hex i hi n E).symm)
  have e₂ := (hempty V _).2 (((DerivedCategory.homologyFunctor _ n).map_isZero h₂).of_iso
    (Conservative.homologyPullIsoOfIsFlat hex j hj n E).symm)
  have e₁' := (hsupp i hi _ (hE n)).symm.trans e₁
  have e₂' := (hsupp j hj _ (hE n)).symm.trans e₂
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  rcases hcov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (Set.eq_empty_iff_forall_notMem.1 e₁') y hx
  · exact (Set.eq_empty_iff_forall_notMem.1 e₂') y hx

include hex hsupp hempty in
/-- Two flat morphisms that are jointly surjective on points jointly reflect isomorphisms between
objects of `D_qc(W)`. -/
theorem isIso_of_isIso_pull_pair (h06UQ : Tag06UQInput B S hS) (hi : IsFlatHom i)
    (hj : IsFlatHom j)
    (hcov : ∀ x : points B S hS W.1, x ∈ Set.range (pointsMap B S hS U.1 i.hom) ∨
      x ∈ Set.range (pointsMap B S hS V.1 j.hom))
    {E F : D B S hS W} (φ : E ⟶ F) (hE : Dqc W E) (hF : Dqc W F)
    (h₁ : IsIso ((pull i).map φ)) (h₂ : IsIso ((pull j).map φ)) : IsIso φ := by
  have := Dqc_isTriangulated h06UQ W
  obtain ⟨G, g, δ, hT⟩ := distinguished_cocone_triangle φ
  have : (Dqc W).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived W
  have hG : Dqc W G := (Dqc W).ext_of_isTriangulatedClosed₃ _ hT hE hF
  have z₁ : IsZero ((pull i).obj G) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((pull i).map_distinguished _ hT)).2 h₁
  have z₂ : IsZero ((pull j).obj G) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((pull j).map_distinguished _ hT)).2 h₂
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_of_isZero_pull_pair hex hsupp hempty i j hi hj hcov G hG z₁ z₂)

end Pair

section Split

variable (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (hTF : TorIndependentOfFlatInput B S hS) (hTS : TorIndependentSymmInput B S hS)

variable {W U V : AlgebraicSpaces B S hS} (i : U ⟶ W) (j : V ⟶ W)

include h08IR hA hTF hTS in
/-- For a flat, quasi-compact, quasi-separated monomorphism `i`, the counit `Li^* Ri_* E ⟶ E` is
invertible for `E ∈ D_qc(U)` (flat base change along the kernel pair `U = U ×_W U`). -/
theorem isIso_counit_app_of_mono [Mono i] (hfl : IsFlatHom i)
    (hqc : IsQuasiCompact B S hS i.hom) (hqs : IsQuasiSeparated B S hS i.hom)
    (E : D B S hS U) (hE : Dqc U E) : IsIso ((pullPushAdj i).counit.app E) := by
  have sq : IsPullback (𝟙 U) (𝟙 U) i i := IsKernelPair.id_of_mono i
  have h := isIso_theta_app_of_isFlat h08IR hA hTF hTS sq hqc hqs hfl E hE
  exact (tensorPullPushData B S hS).toPullPushData.isIso_counit_app_of_isIso_theta_app i
    sq.toCommSq.flip E h

variable (hempty : LP26.SupportEmptyInput B S hS)

include h08IR hA hTF hTS hempty in
/-- If the images of `i` and `j` in `|W|` are disjoint, `Li^* Rj_* N = 0` for `N ∈ D_qc(V)`: flat
base change over `U ×_W V`, which has no points. -/
theorem isZero_pull_push_of_disjoint (hfl : IsFlatHom i)
    (hqc : IsQuasiCompact B S hS j.hom) (hqs : IsQuasiSeparated B S hS j.hom)
    (hdisj : ∀ (x : points B S hS U.1) (y : points B S hS V.1),
      pointsMap B S hS U.1 i.hom x ≠ pointsMap B S hS V.1 j.hom y)
    (N : D B S hS V) (hN : Dqc V N) : IsZero ((pull i).obj ((push j).obj N)) := by
  have sq : IsPullback (pullback.snd i j) (pullback.fst i j) j i :=
    (IsPullback.of_hasPullback i j).flip
  have h := isIso_theta_app_of_isFlat h08IR hA hTF hTS sq hqc hqs hfl N hN
  have hP : IsEmpty (points B S hS (pullback i j).1) := ⟨fun x =>
    hdisj (pointsMap B S hS _ (pullback.fst i j).hom x)
      (pointsMap B S hS _ (pullback.snd i j).hom x) (by
        have hw := congrArg (fun m : pullback i j ⟶ W => pointsMap B S hS _ m.hom x)
          (pullback.condition (f := i) (g := j))
        simpa only [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp,
          Function.comp_apply] using hw)⟩
  have z : IsZero ((pull (pullback.snd i j)).obj N) := isZero_of_isEmpty_points hempty _ hP _
  have := delta_push (pullback.fst i j)
  exact ((push (pullback.fst i j)).map_isZero z).of_iso
    (asIso (((tensorPullPushData B S hS).theta sq.toCommSq.flip).app N))

variable (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h06UQ : Tag06UQInput B S hS) (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)

include h08IR hA hTF hTS hempty h08F4 h08FA h06UQ hex hsupp in
/-- For flat, quasi-compact, quasi-separated monomorphisms `i : U ⟶ W`, `j : V ⟶ W` with
disjoint images covering `|W|`, the pair of units `G ⟶ Ri_* Li^* G ⊞ Rj_* Lj^* G` is invertible,
for every `G ∈ D_qc(W)`. -/
theorem isIso_unitPair_of_clopen_pair [Mono i] [Mono j] (hi : IsFlatHom i)
    (hiqc : IsQuasiCompact B S hS i.hom) (hiqs : IsQuasiSeparated B S hS i.hom)
    (hj : IsFlatHom j) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom)
    (hcov : ∀ x : points B S hS W.1, x ∈ Set.range (pointsMap B S hS U.1 i.hom) ∨
      x ∈ Set.range (pointsMap B S hS V.1 j.hom))
    (hdisj : ∀ (x : points B S hS U.1) (y : points B S hS V.1),
      pointsMap B S hS U.1 i.hom x ≠ pointsMap B S hS V.1 j.hom y)
    (G : D B S hS W) (hG : Dqc W G) :
    IsIso (unitPair (pullPushAdj i) (pullPushAdj j) G) := by
  have := delta_pull i
  have := delta_pull j
  have hGi : Dqc U ((pull i).obj G) := h08F4 i G hG
  have hGj : Dqc V ((pull j).obj G) := h08F4 j G hG
  have hci := isIso_counit_app_of_mono h08IR hA hTF hTS i hi hiqc hiqs _ hGi
  have hcj := isIso_counit_app_of_mono h08IR hA hTF hTS j hj hjqc hjqs _ hGj
  have z₁ : IsZero ((pull i).obj ((push j).obj ((pull j).obj G))) :=
    isZero_pull_push_of_disjoint h08IR hA hTF hTS i j hempty hi hjqc hjqs hdisj _ hGj
  have z₂ : IsZero ((pull j).obj ((push i).obj ((pull i).obj G))) :=
    isZero_pull_push_of_disjoint h08IR hA hTF hTS j i hempty hj hiqc hiqs
      (fun y x h => hdisj x y h.symm) _ hGi
  have e₁ := isIso_map_unitPair (pullPushAdj i) (pullPushAdj j) G z₁
  have e₂ := isIso_map_unitPair' (pullPushAdj i) (pullPushAdj j) G z₂
  have := Dqc_isTriangulated h06UQ W
  have : (Dqc W).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived W
  have hT : Dqc W ((push i).obj ((pull i).obj G) ⊞ (push j).obj ((pull j).obj G)) :=
    (Dqc W).prop_of_iso (biprod.isoProd _ _).symm
      ((Dqc W).prop_prod _ _ (h08FA i hiqc hiqs _ hGi) (h08FA j hjqc hjqs _ hGj))
  exact isIso_of_isIso_pull_pair hex hsupp hempty i j h06UQ hi hj hcov
    (unitPair (pullPushAdj i) (pullPushAdj j) G) hG hT e₁ e₂

include h08IR hA hTF hTS hempty h08F4 h08FA h06UQ hex hsupp in
/-- **Two complementary open and closed subspaces split `D_qc`**: for flat, quasi-compact,
quasi-separated monomorphisms `i : U ⟶ W`, `j : V ⟶ W` with disjoint images covering `|W|`, the
unit `G ⟶ Ri_* Li^* G` has a section, for every `G ∈ D_qc(W)`. -/
theorem exists_section_unit_of_clopen_pair [Mono i] [Mono j] (hi : IsFlatHom i)
    (hiqc : IsQuasiCompact B S hS i.hom) (hiqs : IsQuasiSeparated B S hS i.hom)
    (hj : IsFlatHom j) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom)
    (hcov : ∀ x : points B S hS W.1, x ∈ Set.range (pointsMap B S hS U.1 i.hom) ∨
      x ∈ Set.range (pointsMap B S hS V.1 j.hom))
    (hdisj : ∀ (x : points B S hS U.1) (y : points B S hS V.1),
      pointsMap B S hS U.1 i.hom x ≠ pointsMap B S hS V.1 j.hom y)
    (G : D B S hS W) (hG : Dqc W G) :
    ∃ τ : (push i).obj ((pull i).obj G) ⟶ G, τ ≫ (pullPushAdj i).unit.app G = 𝟙 _ := by
  have := isIso_unitPair_of_clopen_pair h08IR hA hTF hTS i j hempty h08F4 h08FA h06UQ hex hsupp
    hi hiqc hiqs hj hjqc hjqs hcov hdisj G hG
  exact exists_section_unit_of_isIso_unitPair (pullPushAdj i) (pullPushAdj j) G

end Split

end RelativeFM.Spaces.Mates
