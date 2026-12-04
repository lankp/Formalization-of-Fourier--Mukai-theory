/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.RhoProper

/-!
# GL26 Lemma 2.21, case (3): `ρ(f,g)` is invertible when `g ∘ f` is proper

Guisado Villalgordo–Lank (GL26), **Lemma 2.21** (`lem:neeman186`; Neeman 2023, Theorem 1.8 (iii)),
**case (3)**: for composable `f : Z ⟶ Y`, `g : Y ⟶ X` with `g ∘ f` proper, `ρ(f,g)` is an
isomorphism on all of `D_qc(X)`.

## Main results

* `hom_eq_zero_of_supported`: For an adjunction `L ⊣ R`, `homEquiv (L.map ψ) = ψ ≫ η`.
* `isZero_upperTimes_of_range_subset`: `h^×` kills what vanishes on an open containing the image of
  `h`.
* `isIso_pull_upperTimesBaseChange_app_of_isZero`: The reduction of Stacks 0A9N, after a
  restriction.
* `isIso_rho_app_of_isProper_comp`: Lemma 2.21, case (3) (`lem:neeman186`; Neeman 2023, Theorem 1.8
  (iii)).

## Proof

* `hom_eq_zero_of_supported`: a morphism from an object supported on a closed `T` to an object
  supported off an open `W₀ ⊇ T` vanishes (the elementary distinguished square `(W₀, |X| ∖ T)`;
  Stacks 08GG, 0AFJ, 08GF; the argument of `Spaces.Duality.hom_push_eq_zero`).
* `isZero_upperTimes_of_range_subset`: for `h : Z ⟶ X̄` with closed image contained in the image of
  an open immersion `j : Y ⟶ X̄`, `h^×C = 0` whenever `Lj^*C = 0`: the counit `Rh_*h^×C ⟶ C` goes
  from an object supported on `h(|Z|)` (0AFJ) to one supported off `j(|Y|)` (08GF), so it vanishes,
  and then so does `𝟙_{h^×C}` (a triangle identity).
* `ρ` (`Rho.lean`) is invertible as soon as `Lk^*` of the base change map `γ` of the square
  `(u', p', p₃, j₂)` is, `k = i ∘ j₁ : Z ⟶ U'`.  By the reduction of Stacks 0A9N applied after
  `Lk^*` (`isIso_pull_upperTimesBaseChange_app_of_isZero`), it suffices that
  `Lk^*Lu'^*p₃^×C = 0` whenever `Lj₂^*C = 0`.  Now `u' ∘ k = j₃ ∘ j₁ =: m` is an open immersion
  which is proper (`g ∘ f = (p₂ ∘ p₃) ∘ m` is proper; Stacks 04NX), so
  `Lm^* ≅ m^×` (`upperTimesIsoPullQc`) and `Lm^*p₃^×C ≅ (p₃ ∘ m)^×C`, with
  `p₃ ∘ m = j₂ ∘ f` proper and its image inside `j₂(|Y|)`: the previous point applies.

Nothing is assumed: every input is an AxiomMath theorem.  As for the other cases, the statement
is for any datum `RhoData`; such a datum exists for composable separated morphisms of finite type
between quasi-compact quasi-separated spaces (Nagata, Stacks 0F4D: `nonempty_rhoData`,
`Duality/Nagata.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.LP26 RelativeFM.Spaces.Kernels RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For an adjunction `L ⊣ R`, `homEquiv (L.map ψ) = ψ ≫ η`. -/
private theorem homEquiv_map_eq' {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {P Q : C} (ψ : P ⟶ Q) :
    adj.homEquiv _ _ (L.map ψ) = ψ ≫ adj.unit.app Q := by
  rw [Adjunction.homEquiv_unit]
  exact (adj.unit.naturality ψ).symm

/-- **A morphism from an object supported on a closed `T` to an object supported off an open
`W₀ ⊇ T` vanishes** (Stacks 08GG (1)(a), 0AFJ, 08GF): the elementary distinguished square
`(W₀, |X| ∖ T)` covers `X`, the target is `Rv_*` of its restriction to `V = |X| ∖ T`, and the
source restricts to zero on `V`. -/
theorem hom_eq_zero_of_supported {X : AlgebraicSpaces B S hS} (T W₀ : Set (points B S hS X.1))
    (hT : IsClosed T) (hW₀ : IsOpen W₀) (hTW : T ⊆ W₀) {A N : D B S hS X}
    (hA : CohomologySupportedOn B S hS X.1 X.2 T A)
    (hN : CohomologySupportedOn B S hS X.1 X.2 W₀ᶜ N) (φ : A ⟶ N) : φ = 0 := by
  have hUo := isOpenSubspace_openSubspaceOfPoints B S hS X.2 W₀ hW₀
  have hVo := isOpenSubspace_openSubspaceOfPoints B S hS X.2 Tᶜ hT.isOpen_compl
  have hrU := range_pointsMap_ι_openSubspaceOfPoints B S hS (F := X.1) W₀
  have hrV := range_pointsMap_ι_openSubspaceOfPoints B S hS (F := X.1) Tᶜ
  have hsq := edsOfComplSubset B S hS X.2 (openSubspaceOfPoints B S hS X.1 W₀) hUo hVo.1
    (openSubspaceOfPoints B S hS X.1 Tᶜ).ι hVo.2 (by
      rw [hrU, hrV]; exact Set.compl_subset_compl.2 hTW)
  let v := edsEtaleMap hsq
  let adjv := etaleDerivedModuleAdjunction B S hS v (isEtale_edsEtaleMap hsq)
  have hη : IsIso (adjv.unit.app N) := tag08GGUnit B S hS hsq adjv N (by rwa [hrU])
  have h0 : IsZero ((smallEtaleDerivedModulePullback B S hS v).obj A) :=
    pullbackDisjoint B S hS v T _ hA (by
      change Disjoint (Set.range (pointsMap B S hS _ (openSubspaceOfPoints B S hS X.1 Tᶜ).ι)) T
      rw [hrV]
      exact disjoint_compl_left)
  have h0' : IsZero ((etaleModulePullback.{u, u} B S hS v
      (isEtale_edsEtaleMap hsq)).mapDerivedCategory.obj A) :=
    h0.of_iso ((smallEtaleDerivedModulePullbackIsoEtale B S hS v _).app _).symm
  have hcomp : φ ≫ adjv.unit.app N = 0 ≫ adjv.unit.app N := by
    have e1 := homEquiv_map_eq' adjv φ
    have e2 := homEquiv_map_eq' adjv (0 : A ⟶ N)
    have e3 : (etaleModulePullback.{u, u} B S hS v (isEtale_edsEtaleMap hsq)).mapDerivedCategory.map
        φ = (etaleModulePullback.{u, u} B S hS v (isEtale_edsEtaleMap hsq)).mapDerivedCategory.map
          (0 : A ⟶ N) := h0'.eq_of_src _ _
    rw [e3] at e1
    exact e1.symm.trans e2
  exact (Iso.cancel_iso_hom_right φ 0 (@asIso _ _ _ _ _ hη)).1 hcomp

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- **`h^×` kills what vanishes on an open containing the image of `h`**: for `h : Z ⟶ X̄` with
closed image contained in the image of an open immersion `j : Y ⟶ X̄`, and `C ∈ D_qc(X̄)` with
`Lj^*C = 0`, `h^×C = 0`. -/
theorem isZero_upperTimes_of_range_subset {Z Y X : AlgebraicSpaces B S hS} (h : Z ⟶ X)
    (hh : IsQcqsHom hZ h) (hcl : IsClosed (Set.range (pointsMap B S hS Z.1 h.hom)))
    (j : Y ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hsub : Set.range (pointsMap B S hS Z.1 h.hom) ⊆ Set.range (pointsMap B S hS Y.1 j.hom))
    (C : (Spaces.Dqc X).FullSubcategory) (hC : IsZero ((pull j).obj C.obj)) :
    IsZero ((upperTimes h hh).obj C) := by
  have hét := isEtale_of_isOpenImmersion B S hS hj
  have hCs : CohomologySupportedOn B S hS X.1 X.2
      (Set.range (pointsMap B S hS Y.1 j.hom))ᶜ C.obj :=
    etaleRestrictionSupport B S hS j hét C.obj
      (hC.of_iso ((smallEtaleDerivedModulePullbackIsoEtale B S hS j hét).app C.obj).symm)
  let adj := upperTimesAdj h hh
  have hA : CohomologySupportedOn B S hS X.1 X.2 (Set.range (pointsMap B S hS Z.1 h.hom))
      ((pushQc h hh.qc hh.qs).obj ((upperTimes h hh).obj C)).obj :=
    push_supported (tag0AFJ B S hS) _ h hcl (fun i => by
      rw [Set.preimage_range]
      exact Set.subset_univ _)
  have h1 : (adj.counit.app C).hom = 0 :=
    hom_eq_zero_of_supported _ _ hcl
      (isOpenMap_pointsMap_of_isOpenImmersion B S hS j.hom hj).isOpen_range hsub hA hCs _
  have hε : adj.counit.app C = 0 := ObjectProperty.hom_ext _ (by rw [h1]; rfl)
  have : (upperTimes h hh).IsRightAdjoint := adj.isRightAdjoint
  rw [IsZero.iff_id_eq_zero]
  have htri := adj.right_triangle_components C
  rw [hε, Functor.map_zero, comp_zero] at htri
  exact htri.symm

section Reduction

variable {W X Y Z V : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

attribute [local instance] Dqc_isTriangulated in
/-- **The reduction of Stacks 0A9N, after a restriction**: in a cartesian square `W = X ×_Z Y`
with `v` a quasi-compact open immersion, and `k : V ⟶ W` a quasi-compact open immersion,
`Lk^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is invertible as soon as `Lk^*Lu^*g^×C = 0`
for every `C` vanishing on `Y` that is bounded below when `E` is
(`isIso_upperTimesBaseChange_app_of_isZero` is the case `k = 𝟙`). -/
theorem isIso_pull_upperTimesBaseChange_app_of_isZero (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hvf : IsFlat B S hS v.hom)
    (k : V ⟶ W) (hk : IsOpenImmersion B S hS k.hom) (hkqc : IsQuasiCompact B S hS k.hom)
    (E : (Spaces.Dqc Z).FullSubcategory)
    (hker : ∀ C : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2,
      IsZero ((pull v).obj C.obj) →
        (DerivedCategoryB.IsBoundedBelow E.obj → DerivedCategoryB.IsBoundedBelow C.obj) →
          IsZero ((quasicoherentDerivedModulePullback k).obj
            ((quasicoherentDerivedModulePullback u).obj ((upperTimesQ g hg).obj C)))) :
    IsIso ((pullQc k).map ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E)) := by
  have hu : IsOpenImmersion B S hS u.hom := isOpenImmersion_of_isPullback _ _ _ sq.flip hv
  have huqc : IsQuasiCompact B S hS u.hom := isQuasiCompact_of_isPullback' sq.flip hvqc
  have hét : IsEtale B S hS v.hom := isEtale_of_isOpenImmersion B S hS hv
  unfold upperTimesBaseChange quasicoherentDerivedRightAdjointBaseChangeMap
  erw [RightAdjointBaseChange.map_app]
  erw [Functor.map_comp, Functor.map_comp]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_)
  rotate_left
  · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    refine @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ ?_ _
    exact @IsIso.inv_isIso _ _ _ _ _ (isIso_quasicoherentDerivedRightAdjointBaseChange hZ sq
      hg.srcQc hg.srcQs hg.tgtQs hYqc hYqs (torIndependent_of_isFlat g hvf))
  · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_openAdj_counit u hu huqc) _
  -- `Lk^*Lu^*g^×` inverts the unit `E ⟶ Rv_*Lv^*E`
  let adjV := squareAdjG hZ (g := v) hg.tgtQs hYqc hYqs
  have := isIso_openAdj_counit v hv hvqc
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v).IsTriangulated :=
    (openAdj v hv hvqc).isTriangulated_leftAdjoint
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) u).IsTriangulated :=
    (openAdj u hu huqc).isTriangulated_leftAdjoint
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) k).IsTriangulated :=
    (openAdj k hk hkqc).isTriangulated_leftAdjoint
  have : (quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction hZ g hg.srcQc hg.srcQs hg.tgtQs).isTriangulated_rightAdjoint
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle₁ (adjV.unit.app E)
  have hCv : IsZero ((quasicoherentDerivedModulePullback v).obj C) := by
    have hT' := (quasicoherentDerivedModulePullback v).map_distinguished _ hT
    refine (Triangle.isZero₁_iff_isIso₂ _ hT').2 ?_
    change IsIso ((quasicoherentDerivedModulePullback v).map (adjV.unit.app E))
    have h := adjV.left_triangle_components E
    have : IsIso (adjV.counit.app ((quasicoherentDerivedModulePullback v).obj E)) :=
      @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_openAdj_counit v hv hvqc) _
    have : IsIso ((quasicoherentDerivedModulePullback v).map (adjV.unit.app E) ≫
        adjV.counit.app ((quasicoherentDerivedModulePullback v).obj E)) := by
      rw [h]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ (adjV.counit.app _)
  have hCb : DerivedCategoryB.IsBoundedBelow E.obj → DerivedCategoryB.IsBoundedBelow C.obj := by
    intro hEb
    have hpush : DerivedCategoryB.IsBoundedBelow
        ((quasicoherentDerivedPushforward B S hS v
          (isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Z.2 hg.tgtQs hYqc v.hom)
          (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs v.hom)).obj
            ((quasicoherentDerivedModulePullback v).obj E)).obj := by
      obtain ⟨n, hn⟩ := (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).1
        (isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale v hét E.obj hEb)
      exact (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2
        ⟨n, isGE_derivedModulePushforward_obj_of_isGE B S hS v _ n hn⟩
    have hTD := (ObjectProperty.ι (Spaces.Dqc Z)).map_distinguished _ hT
    have hinv := inv_rot_of_distTriang _ hTD
    exact DerivedCategoryB.isBoundedBelow_mem_obj₂_of_distinguished _ hinv
      (DerivedCategoryB.isBoundedBelow_shift _ hpush) hEb
  have hZero := hker C ((isZero_iff_isZero_obj _).1 hCv) hCb
  have hT1 := (quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs).map_distinguished
    _ hT
  have hT2 := (quasicoherentDerivedModulePullback u).map_distinguished _ hT1
  have hT3 := (quasicoherentDerivedModulePullback k).map_distinguished _ hT2
  exact (Triangle.isZero₁_iff_isIso₂ _ hT3).1 hZero

end Reduction

section Rho

variable {hZ}
variable {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X} (D : RhoData f g)
  (hXN : IsNoetherian B S hS hZ X.1) (hYN : IsNoetherian B S hS hZ Y.1)

include hXN hYN in
/-- **Lemma 2.21, case (3)** (`lem:neeman186`; Neeman 2023, Theorem 1.8 (iii)): for `g ∘ f`
proper, `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` is an isomorphism on all of `D_qc(X)`. -/
@[paper GL26 "lem:neeman186" "(3)"]
theorem isIso_rho_app_of_isProper_comp (hgf : IsProper B S hS (f ≫ g).hom)
    (E : (Spaces.Dqc X).FullSubcategory) : IsIso ((rho D hXN hYN).app E) := by
  have hF := D.facts hXN hYN
  have hp₂ := pQcqs hZ D.c₂ hXN.1 hXN.2.1
  have hp₃ : IsQcqsHom hZ D.c₃.p := isQcqsHom_of_qcqs hZ _ hF.2.2.1.1 hF.2.2.1.2.1 hF.2.1.2.1
  have hj₂f : IsFlat B S hS D.c₂.j.hom :=
    isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS D.c₂.isOpenImmersion_j)
  have hj₂qc : IsQuasiCompact B S hS D.c₂.j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ D.c₂.space.2 hF.2.1.2.1 hYN.1 D.c₂.j.hom
  have hZN := isNoetherian_of_isProper' hZ (f ≫ g) hXN hgf
  have hsq := IsPullback.of_hasPullback D.c₃.p D.c₂.j
  -- `k = i ∘ j₁ : Z ⟶ U'` and `m = j₃ ∘ j₁ = u' ∘ k : Z ⟶ W`
  let k : Z ⟶ D.U' := D.c₁.j ≫ D.i
  have hk : IsOpenImmersion B S hS k.hom :=
    isOpenImmersion_comp B S hS _ _ D.c₁.isOpenImmersion_j hF.2.2.2.2.2.2.1
  have hkqc : IsQuasiCompact B S hS k.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ D.U'.2 hF.2.2.2.1.2.1 hZN.1 k.hom
  let m : Z ⟶ D.c₃.space := D.c₁.j ≫ D.c₃.j
  have hkm : k ≫ pullback.fst D.c₃.p D.c₂.j = m := by
    simp only [k, m, Category.assoc, pullback.lift_fst]
  have hmfac : m ≫ (D.c₃.p ≫ D.c₂.p) = f ≫ g := D.comp.fac
  have hmo : IsOpenImmersion B S hS m.hom := D.comp.isOpenImmersion_j
  -- `m` and `p₃ ∘ m = j₂ ∘ f` are proper (Stacks 04NX), so they have closed image
  have hmp : IsProper B S hS m.hom :=
    tag04NX B S hS Z.2 D.c₃.space.2 X.2 m.hom (D.c₃.p ≫ D.c₂.p).hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, hmfac]; exact hgf)
      D.comp.isProper_p.1
  have hmcl : IsClosed (Set.range (pointsMap B S hS Z.1 m.hom)) :=
    (isClosedMap_pointsMap_of_pullback_fst_id B S hS m.hom
      (hmp.2.2 _ D.c₃.space.2 (𝟙 _))).isClosed_range
  have hhfac : m ≫ D.c₃.p = f ≫ D.c₂.j := by
    change (D.c₁.j ≫ D.c₃.j) ≫ D.c₃.p = f ≫ D.c₂.j
    rw [Category.assoc, D.c₃.fac, ← Category.assoc, D.c₁.fac]
  have hhp : IsProper B S hS (m ≫ D.c₃.p).hom :=
    tag04NX B S hS Z.2 D.c₂.space.2 X.2 (m ≫ D.c₃.p).hom D.c₂.p.hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hmfac]; exact hgf)
      D.c₂.isProper_p.1
  have hhcl : IsClosed (Set.range (pointsMap B S hS Z.1 (m ≫ D.c₃.p).hom)) :=
    (isClosedMap_pointsMap_of_pullback_fst_id B S hS (m ≫ D.c₃.p).hom
      (hhp.2.2 _ D.c₂.space.2 (𝟙 _))).isClosed_range
  have hsub : Set.range (pointsMap B S hS Z.1 (m ≫ D.c₃.p).hom) ⊆
      Set.range (pointsMap B S hS Y.1 D.c₂.j.hom) := by
    rw [hhfac, ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp]
    exact Set.range_comp_subset_range _ _
  have hm : IsQcqsHom hZ m := isQcqsHom_of_qcqs hZ _ hZN.1 hZN.2.1 hF.2.2.1.2.1
  have hmp₃ : IsQcqsHom hZ (m ≫ D.c₃.p) := isQcqsHom_of_qcqs hZ _ hZN.1 hZN.2.1 hF.2.1.2.1
  have hγ : IsIso ((pullQc k).map ((upperTimesBaseChange hsq hp₃ hYN.1 hYN.2.1 hj₂f).app
      ((upperTimes D.c₂.p hp₂).obj E))) := by
    refine isIso_pull_upperTimesBaseChange_app_of_isZero hZ hsq hp₃ D.c₂.isOpenImmersion_j hj₂qc
      hYN.1 hYN.2.1 hj₂f k hk hkqc _ (fun C hC _ => ?_)
    have h0 := isZero_upperTimes_of_range_subset hZ (m ≫ D.c₃.p) hmp₃ hhcl D.c₂.j
      D.c₂.isOpenImmersion_j hsub C hC
    let eM : upperTimes m hm ≅ pullQc m :=
      Spaces.Duality.upperTimesIsoPullQc m (openImmersionCounit B S hS)
        (etaleRestrictionSupport B S hS) (supportTriangulated B S hS) (edsOfComplSubset B S hS)
        (tag08GGUnit B S hS) (pullbackDisjoint B S hS) (tag0AFJ B S hS) (tag08FA B S hS)
        (tag08F4 B S hS) (tag0E55 B S hS) hm hmo hmcl
    let eF : pullQc (pullback.fst D.c₃.p D.c₂.j) ⋙ pullQc k ≅ pullQc m :=
      quasicoherentDerivedModulePullbackCompIso k (pullback.fst D.c₃.p D.c₂.j) ≪≫
        eqToIso (by rw [hkm]; rfl)
    let e : (pullQc k).obj ((pullQc (pullback.fst D.c₃.p D.c₂.j)).obj
        ((upperTimes D.c₃.p hp₃).obj C)) ≅ (upperTimes (m ≫ D.c₃.p) hmp₃).obj C :=
      eF.app _ ≪≫ (eM.app _).symm ≪≫
        ((Spaces.Duality.upperTimesCompIso (tag08FA B S hS) (tag0E55 B S hS) m D.c₃.p hm hp₃
          hmp₃).app C).symm
    exact h0.of_iso e
  have hγ' := (NatIso.isIso_map_iff (quasicoherentDerivedModulePullbackCompIso D.c₁.j D.i) _).2 hγ
  simp only [rho]
  refine IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' ?_ (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)))
  exact hγ'

end Rho

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.hom_eq_zero_of_supported
#print axioms RelativeFM.SpacesVerified.Duality.isZero_upperTimes_of_range_subset
#print axioms RelativeFM.SpacesVerified.Duality.isIso_pull_upperTimesBaseChange_app_of_isZero
#print axioms RelativeFM.SpacesVerified.Duality.isIso_rho_app_of_isProper_comp
