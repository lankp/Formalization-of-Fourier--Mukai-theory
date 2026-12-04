/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Rho

/-!
# GL26 Lemma 2.21, case (2): `ρ(f,g)` is invertible when `g` is proper

Guisado Villalgordo–Lank (GL26), **Lemma 2.21** (`lem:neeman186`; Neeman 2023, Theorem 1.8 (iii)),
**case (2)**: for composable `f : Z ⟶ Y`, `g : Y ⟶ X` with `g` proper, `ρ(f,g) : (g ∘ f)^! ⟶
f^! ∘ g^!` is an isomorphism on all of `D_qc(X)`.

## Main results

* `isIso_upperTimesBaseChange_app_of_isClosed`: The base change map along an open and closed
  immersion is invertible on all of `D_qc`.
* `isIso_rho_app_of_isProper`: Lemma 2.21, case (2) (`lem:neeman186`; Neeman 2023, Theorem 1.8
  (iii)).

## Proof

The only constituent of `ρ` (`Rho.lean`) that is not an isomorphism by construction is
`Lj₁^*Li^*` of the base change map of the cartesian square `(u', p', p₃, j₂)` (Stacks 0E5D).  When
`g = p₂ ∘ j₂` is proper, the open immersion `j₂` is proper (Stacks 04NX), so it has closed image,
and so has its base change `u'`.  The base change map of a cartesian square whose open immersion
`v` and its base change `u` both have closed image is invertible on all of `D_qc`
(`isIso_upperTimesBaseChange_app_of_isClosed`): by the reduction of Stacks 0A9N
(`isIso_upperTimesBaseChange_app_of_isZero`) it suffices that `Lu^*g^×C = 0` whenever
`Lv^*C = 0`, and for such `u`, `v` one has `u^× ≅ Lu^*`, `v^× ≅ Lv^*` (`upperTimesIsoPullQc`,
the step of GL26 Lemma 2.22), so that

`Lu^*g^×C ≅ u^×g^×C ≅ (g ∘ u)^×C = (v ∘ f)^×C ≅ f^×v^×C ≅ f^×Lv^*C = 0`.

Nothing is assumed: every input is an AxiomMath theorem.  As for `isIso_rho_app_of_dplusQc`, the
statement is for any datum `RhoData` (the compactifications defining `ρ(f,g)`); such a datum
exists for composable separated morphisms of finite type between quasi-compact quasi-separated
spaces (Nagata, Stacks 0F4D: `nonempty_rhoData`, `Duality/Nagata.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Clopen

variable (hZ : B.Contains (⊤_ Scheme.{u})) {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **The base change map along an open and closed immersion is invertible on all of `D_qc`**:
in a cartesian square `W = X ×_Z Y` whose open immersion `v : Y ⟶ Z` and its base change
`u : W ⟶ X` have closed image, `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an isomorphism for every
`E ∈ D_qc(Z)`. -/
theorem isIso_upperTimesBaseChange_app_of_isClosed (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hvf : IsFlat B S hS v.hom)
    (hu' : IsQcqsHom hZ u) (hf' : IsQcqsHom hZ f) (hv' : IsQcqsHom hZ v)
    (hug : IsQcqsHom hZ (u ≫ g)) (hfv : IsQcqsHom hZ (f ≫ v))
    (hvcl : IsClosed (Set.range (pointsMap B S hS Y.1 v.hom)))
    (hucl : IsClosed (Set.range (pointsMap B S hS W.1 u.hom)))
    (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E) := by
  have hu : IsOpenImmersion B S hS u.hom := isOpenImmersion_of_isPullback _ _ _ sq.flip hv
  refine isIso_upperTimesBaseChange_app_of_isZero hZ sq hg hv hvqc hYqc hYqs hvf E
    (fun C hC _ => ?_)
  let eU : upperTimes u hu' ≅ pullQc u :=
    Spaces.Duality.upperTimesIsoPullQc u (openImmersionCounit B S hS)
      (etaleRestrictionSupport B S hS) (supportTriangulated B S hS) (edsOfComplSubset B S hS)
      (tag08GGUnit B S hS) (pullbackDisjoint B S hS) (tag0AFJ B S hS) (tag08FA B S hS)
      (tag08F4 B S hS) (tag0E55 B S hS) hu' hu hucl
  let eV : upperTimes v hv' ≅ pullQc v :=
    Spaces.Duality.upperTimesIsoPullQc v (openImmersionCounit B S hS)
      (etaleRestrictionSupport B S hS) (supportTriangulated B S hS) (edsOfComplSubset B S hS)
      (tag08GGUnit B S hS) (pullbackDisjoint B S hS) (tag0AFJ B S hS) (tag08FA B S hS)
      (tag08F4 B S hS) (tag0E55 B S hS) hv' hv hvcl
  let e : (pullQc u).obj ((upperTimes g hg).obj C) ≅
      (upperTimes f hf').obj ((pullQc v).obj C) :=
    (eU.app _).symm ≪≫
      ((Spaces.Duality.upperTimesCompIso (tag08FA B S hS) (tag0E55 B S hS) u g hu' hg
        hug).app C).symm ≪≫
      (upperTimesCongr sq.w hug hfv).app C ≪≫
      (Spaces.Duality.upperTimesCompIso (tag08FA B S hS) (tag0E55 B S hS) f v hf' hv'
        hfv).app C ≪≫
      (upperTimes f hf').mapIso (eV.app C)
  have hz : IsZero ((pullQc v).obj C) := (isZero_iff_isZero_obj _).2 hC
  have : (upperTimes f hf').IsRightAdjoint :=
    (Spaces.Duality.upperTimesAdj (tag08FA B S hS) (tag0E55 B S hS) f hf').isRightAdjoint
  exact (Functor.map_isZero (upperTimes f hf') hz).of_iso e

end Clopen

section Rho

variable {hZ : B.Contains (⊤_ Scheme.{u})}
variable {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X} (D : RhoData f g)
  (hXN : IsNoetherian B S hS hZ X.1) (hYN : IsNoetherian B S hS hZ Y.1)

include hXN hYN in
/-- **Lemma 2.21, case (2)** (`lem:neeman186`; Neeman 2023, Theorem 1.8 (iii)): for `g`
proper, `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` is an isomorphism on all of `D_qc(X)`. -/
@[paper GL26 "lem:neeman186" "(2)"]
theorem isIso_rho_app_of_isProper (hg : IsProper B S hS g.hom) (E : (Spaces.Dqc
    X).FullSubcategory) :
    IsIso ((rho D hXN hYN).app E) := by
  have hF := D.facts hXN hYN
  have hp₂ := pQcqs hZ D.c₂ hXN.1 hXN.2.1
  have hp₃ : IsQcqsHom hZ D.c₃.p := isQcqsHom_of_qcqs hZ _ hF.2.2.1.1 hF.2.2.1.2.1 hF.2.1.2.1
  have hj₂f : IsFlat B S hS D.c₂.j.hom :=
    isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS D.c₂.isOpenImmersion_j)
  have hj₂qc : IsQuasiCompact B S hS D.c₂.j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ D.c₂.space.2 hF.2.1.2.1 hYN.1 D.c₂.j.hom
  -- `j₂` is proper (Stacks 04NX), hence so is its base change `u'`; both have closed image
  have hj₂p : IsProper B S hS D.c₂.j.hom :=
    tag04NX B S hS Y.2 D.c₂.space.2 X.2 D.c₂.j.hom D.c₂.p.hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, D.c₂.fac]; exact hg)
      D.c₂.isProper_p.1
  have hsq := IsPullback.of_hasPullback D.c₃.p D.c₂.j
  have hu'p : IsProper B S hS (pullback.fst D.c₃.p D.c₂.j).hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback hsq.flip hj₂p
  have hj₂cl : IsClosed (Set.range (pointsMap B S hS Y.1 D.c₂.j.hom)) :=
    (isClosedMap_pointsMap_of_pullback_fst_id B S hS D.c₂.j.hom
      (hj₂p.2.2 _ D.c₂.space.2 (𝟙 _))).isClosed_range
  have hu'cl : IsClosed (Set.range (pointsMap B S hS D.U'.1
      (pullback.fst D.c₃.p D.c₂.j).hom)) :=
    (isClosedMap_pointsMap_of_pullback_fst_id B S hS (pullback.fst D.c₃.p D.c₂.j).hom
      (hu'p.2.2 _ D.c₃.space.2 (𝟙 _))).isClosed_range
  have hγ : IsIso ((upperTimesBaseChange hsq hp₃ hYN.1 hYN.2.1 hj₂f).app
      ((upperTimes D.c₂.p hp₂).obj E)) :=
    isIso_upperTimesBaseChange_app_of_isClosed hZ hsq hp₃ D.c₂.isOpenImmersion_j hj₂qc hYN.1
      hYN.2.1 hj₂f (isQcqsHom_of_qcqs hZ _ hF.2.2.2.1.1 hF.2.2.2.1.2.1 hF.2.2.1.2.1)
      (isQcqsHom_of_qcqs hZ _ hF.2.2.2.1.1 hF.2.2.2.1.2.1 hYN.2.1)
      (isQcqsHom_of_qcqs hZ _ hYN.1 hYN.2.1 hF.2.1.2.1)
      (isQcqsHom_of_qcqs hZ _ hF.2.2.2.1.1 hF.2.2.2.1.2.1 hF.2.1.2.1)
      (isQcqsHom_of_qcqs hZ _ hF.2.2.2.1.1 hF.2.2.2.1.2.1 hF.2.1.2.1) hj₂cl hu'cl _
  simp only [rho]
  refine IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' ?_ (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)))
  exact @Functor.map_isIso _ _ _ _ _ _ (pullQc D.i ⋙ pullQc D.c₁.j) _ hγ

end Rho

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isClosed
#print axioms RelativeFM.SpacesVerified.Duality.isIso_rho_app_of_isProper
