/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.ShriekBaseChange
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.UnramifiedDiagonal

/-!
# `t^! ≅ Lt^*` for an étale `t` on `D^+_qc` (Stacks 0FWI), over algebraic spaces

A step of GL26 **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`; its proof cites Stacks
0FWI): for `t : V ⟶ Y` étale and quasi-affine between Noetherian algebraic spaces, with a
compactification `c` (`t^! = Lj^*p^×`), and `E ∈ D^+_qc(Y)`,

`upperShriekIsoPullQcOfIsEtale : t^!E ≅ Lt^*E`.

## Main results

* `selfFibre`: `V ×_Y V`, the fibre product of presheaves, as an algebraic space.
* `selfFibreFst`: The first projection `V ×_Y V ⟶ V`.
* `selfFibreSnd`: The second projection `V ×_Y V ⟶ V`.
* `selfFibreDiag`: The diagonal `V ⟶ V ×_Y V`.
* `isPullback_selfFibre`: `V ×_Y V` is the fibre product in algebraic spaces.
* `pullQcIdIso`: `L𝟙^* ≅ 𝟭` on `D_qc` (AxiomMath's `smallEtaleDerivedModulePullbackIdIso`).
* `selfFibreFstIso`: `LΔ^*Lpr₁^* ≅ L𝟙^*`.
* `selfFibreSndIso`: `LΔ^*pr₂^! ≅ L𝟙^*` for the base-changed compactification `pr₂ = p' ∘ j'`:
  `m = j' ∘ Δ` is an open immersion …
* `upperShriekIsoPullQcOfIsEtale`: Stacks 0FWI for algebraic spaces, on `D^+_qc` (a step of GL26
  `lem:upper_shriek_coherent_cohomology`).

## Proof

Let `W = V ×_Y V` (the fibre product of presheaves, an algebraic space) with projections
`pr₁, pr₂` and diagonal `Δ`, an open immersion because `t` is unramified (Stacks 05W1, 06CR;
AxiomMath's `isOpenImmersion_diagonal_of_isUnramified`).  Base change of `c` along `t` gives the
compactification `pr₂ = p' ∘ j'` (`compactificationBaseChange`), and

* `Lpr₁^*t^!E ≅ pr₂^!Lt^*E` (GL26 Lemma 2.23, `isIso_shriekBaseChange_app_of_isEtale`; `E ∈ D^+`);
* `m = j' ∘ Δ : V ⟶ W̄` is an open immersion and a section of the proper `p'`
  (`p' ∘ m = pr₂ ∘ Δ = 𝟙`), hence proper (Stacks 04NX) with closed image, so `Lm^* ≅ m^×`
  (`upperTimesIsoPullQc`) and `LΔ^*pr₂^!F = Lm^*p'^×F ≅ m^×p'^×F ≅ (p' ∘ m)^×F = 𝟙^×F ≅ F`;
* `LΔ^*Lpr₁^* ≅ L(pr₁ ∘ Δ)^* = L𝟙^* ≅ 𝟭`.

So `t^!E ≅ LΔ^*Lpr₁^*t^!E ≅ LΔ^*pr₂^!Lt^*E ≅ Lt^*E`.  No `ρ` and no further compactification is
needed.  Nothing is assumed: every input is an AxiomMath theorem.

The pieces are `pullQcIdIso` (`L𝟙^* ≅ 𝟭`), `selfFibreFstIso` (`LΔ^*Lpr₁^* ≅ L𝟙^*`) and
`selfFibreSndIso` (`LΔ^*pr₂^! ≅ L𝟙^*`).  The statement is an isomorphism of objects at each `E`
(all that Lemma 5.15 uses); its naturality in `E` is not stated.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable {V Y : AlgebraicSpaces B S hS} (t : V ⟶ Y)

/-- `V ×_Y V`, the fibre product of presheaves, as an algebraic space. -/
abbrev selfFibre : AlgebraicSpaces B S hS :=
  ⟨pullback t.hom t.hom, isAlgebraicSpace_pullback B S hS t.hom t.hom V.2 V.2 Y.2⟩

/-- The first projection `V ×_Y V ⟶ V`. -/
abbrev selfFibreFst : selfFibre t ⟶ V := ObjectProperty.homMk (pullback.fst t.hom t.hom)

/-- The second projection `V ×_Y V ⟶ V`. -/
abbrev selfFibreSnd : selfFibre t ⟶ V := ObjectProperty.homMk (pullback.snd t.hom t.hom)

/-- The diagonal `V ⟶ V ×_Y V`. -/
abbrev selfFibreDiag : V ⟶ selfFibre t := ObjectProperty.homMk (pullback.diagonal t.hom)

/-- `V ×_Y V` is the fibre product in algebraic spaces. -/
theorem isPullback_selfFibre :
    IsPullback (selfFibreFst t) (selfFibreSnd t) t t :=
  IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) (IsPullback.of_hasPullback t.hom t.hom)

theorem selfFibreDiag_fst : selfFibreDiag t ≫ selfFibreFst t = 𝟙 V :=
  ObjectProperty.hom_ext _ (pullback.diagonal_fst t.hom)

theorem selfFibreDiag_snd : selfFibreDiag t ≫ selfFibreSnd t = 𝟙 V :=
  ObjectProperty.hom_ext _ (pullback.diagonal_snd t.hom)

variable (hYN : IsNoetherian B S hS hZ Y.1) (hVN : IsNoetherian B S hS hZ V.1)
  (c : Compactification t)

/-- `L𝟙^* ≅ 𝟭` on `D_qc` (AxiomMath's `smallEtaleDerivedModulePullbackIdIso`). -/
def pullQcIdIso (X : AlgebraicSpaces B S hS) : pullQc (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => (ObjectProperty.fullyFaithfulι _).preimageIso
      ((smallEtaleDerivedModulePullbackIdIso B S hS X).app A.obj))
    (fun φ => ObjectProperty.hom_ext _
      ((smallEtaleDerivedModulePullbackIdIso B S hS X).hom.naturality φ.hom))

/-- `LΔ^*Lpr₁^* ≅ L𝟙^*`. -/
def selfFibreFstIso : pullQc (selfFibreFst t) ⋙ pullQc (selfFibreDiag t) ≅ pullQc (𝟙 V) :=
  quasicoherentDerivedModulePullbackCompIso (selfFibreDiag t) (selfFibreFst t) ≪≫
    eqToIso (by rw [selfFibreDiag_fst]; rfl)

variable {t} in
/-- `LΔ^*pr₂^! ≅ L𝟙^*` for the base-changed compactification `pr₂ = p' ∘ j'`: `m = j' ∘ Δ` is an
open immersion and a section of the proper `p'`. -/
def selfFibreSndIso (hét : IsEtale B S hS t.hom) :
    upperShriek (compactificationBaseChange (isPullback_selfFibre t) c) hVN.1 hVN.2.1 ⋙
      pullQc (selfFibreDiag t) ≅ pullQc (𝟙 V) := by
  let cB := compactificationBaseChange (isPullback_selfFibre t) c
  have hNB := isNoetherian_of_isProper' hZ cB.p hVN cB.isProper_p
  have hp' := pQcqs hZ cB hVN.1 hVN.2.1
  have hΔo : IsOpenImmersion B S hS (selfFibreDiag t).hom :=
    isOpenImmersion_diagonal_of_isUnramified B S hS V.2 Y.2 t.hom
      (isUnramified_of_isEtale B S hS hét)
  let m : V ⟶ cB.space := selfFibreDiag t ≫ cB.j
  have hm1 : m ≫ cB.p = 𝟙 V := by
    change selfFibreDiag t ≫ cB.j ≫ cB.p = 𝟙 V
    rw [cB.fac]; exact selfFibreDiag_snd t
  have hmo : IsOpenImmersion B S hS m.hom :=
    isOpenImmersion_comp B S hS _ _ hΔo cB.isOpenImmersion_j
  have hid : IsProper B S hS (𝟙 V : V ⟶ V).hom :=
    Statements.isProperHom_id B S hS (tag06LT B S hS) (isQuasiCompactOfIsIso B S hS)
      (universallyClosedOfIsIso B S hS) _
  have hmp : IsProper B S hS m.hom :=
    tag04NX B S hS V.2 cB.space.2 V.2 m.hom cB.p.hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, hm1]; exact hid) cB.isProper_p.1
  have hmcl : IsClosed (Set.range (pointsMap B S hS V.1 m.hom)) :=
    (isClosedMap_pointsMap_of_pullback_fst_id B S hS m.hom
      (hmp.2.2 _ cB.space.2 (𝟙 _))).isClosed_range
  have hm : IsQcqsHom hZ m := isQcqsHom_of_qcqs hZ _ hVN.1 hVN.2.1 hNB.2.1
  have hmq : IsQcqsHom hZ (m ≫ cB.p) := isQcqsHom_of_qcqs hZ _ hVN.1 hVN.2.1 hVN.2.1
  have hidq : IsQcqsHom hZ (𝟙 V) := isQcqsHom_of_qcqs hZ _ hVN.1 hVN.2.1 hVN.2.1
  have hcl1 : IsClosed (Set.range (pointsMap B S hS V.1 (𝟙 V : V ⟶ V).hom)) := by
    rw [ObjectProperty.FullSubcategory.id_hom, pointsMap_id, Set.range_id]
    exact isClosed_univ
  let eM : upperTimes m hm ≅ pullQc m :=
    Spaces.Duality.upperTimesIsoPullQc m (openImmersionCounit B S hS)
      (etaleRestrictionSupport B S hS) (supportTriangulated B S hS) (edsOfComplSubset B S hS)
      (tag08GGUnit B S hS) (pullbackDisjoint B S hS) (tag0AFJ B S hS) (tag08FA B S hS)
      (tag08F4 B S hS) (tag0E55 B S hS) hm hmo hmcl
  let eId : upperTimes (𝟙 V) hidq ≅ pullQc (𝟙 V) :=
    Spaces.Duality.upperTimesIsoPullQc (𝟙 V) (openImmersionCounit B S hS)
      (etaleRestrictionSupport B S hS) (supportTriangulated B S hS) (edsOfComplSubset B S hS)
      (tag08GGUnit B S hS) (pullbackDisjoint B S hS) (tag0AFJ B S hS) (tag08FA B S hS)
      (tag08F4 B S hS) (tag0E55 B S hS) hidq (LP26.isOpenImmersion_id V) hcl1
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (upperTimes cB.p hp')
      (quasicoherentDerivedModulePullbackCompIso (selfFibreDiag t) cB.j ≪≫ eM.symm) ≪≫
    (Spaces.Duality.upperTimesCompIso (tag08FA B S hS) (tag0E55 B S hS) m cB.p hm hp'
      hmq).symm ≪≫
    upperTimesCongr hm1 hmq hidq ≪≫ eId

/-- **Stacks 0FWI for algebraic spaces, on `D^+_qc`** (a step of GL26
`lem:upper_shriek_coherent_cohomology`): for `t : V ⟶ Y` étale and quasi-affine between
Noetherian spaces with a compactification `c`, and `E ∈ D^+_qc(Y)`, `t^!E ≅ Lt^*E`. -/
def upperShriekIsoPullQcOfIsEtale (hét : IsEtale B S hS t.hom)
    (hqa : Statements.IsQuasiAffineHom t) (E : (Spaces.Dqc Y).FullSubcategory)
    (hE : DplusQc Y E.obj) :
    (upperShriek c hYN.1 hYN.2.1).obj E ≅ (pullQc t).obj E :=
  have hvf : IsFlat B S hS t.hom := isFlat_of_isEtale B S hS hét
  have h23 := isIso_shriekBaseChange_app_of_isEtale (isPullback_selfFibre t) c hYN hVN hvf hét hqa E
      hE
  ((pullQcIdIso V).app _).symm ≪≫ ((selfFibreFstIso t).app _).symm ≪≫
    (pullQc (selfFibreDiag t)).mapIso
      (@asIso _ _ _ _ ((shriekBaseChange (isPullback_selfFibre t) c hYN hVN hvf).app E) h23) ≪≫
    (selfFibreSndIso hVN c hét).app _ ≪≫ (pullQcIdIso V).app _

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.pullQcIdIso
#print axioms RelativeFM.SpacesVerified.Duality.selfFibreFstIso
#print axioms RelativeFM.SpacesVerified.Duality.selfFibreSndIso
#print axioms RelativeFM.SpacesVerified.Duality.upperShriekIsoPullQcOfIsEtale
