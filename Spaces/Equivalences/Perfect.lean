/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Equivalences.BoundedBelow
import Spaces.Elliptic.Coherence
import Spaces.Properness.Theorem13

/-!
# GL26 Remark 2.6, (3) ⇒ (4): `Perf` is intrinsic in `D^b_coh`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.6** (`rmk:equivalences_induced`), over algebraic spaces: for Noetherian algebraic
spaces `Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)`, if (3) `Φ` restricts to an
equivalence on `D^b_coh`, then (4) `Φ` restricts to an equivalence on `Perf`.

## What is proved

For a Noetherian algebraic space `X`:

* `homologicallyFinite_of_perf`: a perfect `E` is homologically finite relative to `D^b_coh(X)`
  (`Equivalences.homologicallyFinite`): for every `F ∈ D^b_coh(X)`, `Hom(E, F[n]) = 0` for
  `n ≫ 0`;
* `perf_of_homologicallyFinite`: conversely, `E ∈ D^b_coh(X)` homologically finite relative to
  `D^b_coh(X)` is perfect;
* `isEquivalenceOn_perf_of_dbCoh`: (3) ⇒ (4).

## Proof, and the boundedness hypotheses it uses

"⇒".  `E` is compact in `D_qc(X)` (Stacks 09M8), so there is `N` with `Hom(E, L) = 0` for every
`L ∈ D_qc(X) ∩ D^{≤ -N}` (Stacks 09MB (1), `LP26.Tag09MBInput`).  It is applied to `L = F[n]`,
which lies in `D^{≤ b - n}` because `F ∈ D^b_coh(X)` is bounded above by some `b`; GL26 cites
09MB, whose part (2) is this argument.

"⇐".  By GL26 Proposition 3.12, (7) ⇒ (1) (`prop:perfectness4_some_closed`,
`Dbcoh.PerfOfFibreBoundedSomeClosedStatement`), applied to `E ∈ D^b_qc(X)` pseudo-coherent, it is
enough to find, for every closed point `p`, a representative `i : Spec k ⟶ X` with
`Li^*E ∈ D^b_qc(Spec k)`.  Take `i` with `Ri_*𝒪_{Spec k}` pseudo-coherent
(`Properness.ClosedPointResidueStatement`: the residual space at a closed point is a closed
immersion); `Ri_*𝒪_{Spec k}` is bounded (GL26 Lemma 3.1, `lem:23`), so it lies in `D^b_coh(X)`
and `Hom(Li^*E, 𝒪[n]) = Hom(E, Ri_*𝒪[n]) = 0` for `n ≫ 0`.  Now

* `Li^*E` is bounded above because `E` is (`Li^*` is right `t`-exact, AxiomMath's
  `isLE_smallEtaleDerivedModulePullback_obj`);
* `Li^*E` is bounded below because `H^{-n}(Li^*E) = 0` for `n ≫ 0`: over a field,
  `Hom(N, 𝒪[n])` is the dual of `H^{-n}(N)` (`FieldDualStatement`).

So Proposition 3.12 is applied to a bounded pseudo-coherent object whose derived fibres at closed
points have been shown bounded on both sides first.

## The premise `FieldDualStatement`

For `N ∈ D_qc(Spec k)`, `k` a field, and `n ∈ ℤ`: if `Hom(N, 𝒪_{Spec k}[n]) = 0` then
`H^{-n}(N) = 0`.  Under `D_qc(Spec k) ≃ D(k)` (Stacks 06Z0), `Hom(N, k[n])` is the `k`-linear dual
of `H^{-n}(N)`, and a vector space with zero dual is zero.  It is **not proved in `Spaces`**:
AxiomMath's equivalence `D(R) ≃ D_QCoh(𝒪_{Spec R})` for an affine algebraic space
(`AlgebraicGeometry.Space.representedAffineDerivedEquivalence`,
`Spaces/AffineQuasicoherentDerivedEquivalence.lean`) lies outside the import closure of `Spaces`
(its closure contains `MilnorPatching.Relative`).  It is a premise of `perf_of_homologicallyFinite`
and of (3) ⇒ (4), to be discharged in `SpacesVerified`.

## Relation to GL26

GL26 cites Canonaco–Haesemeyer–Neeman–Stellari, Theorem B, for (3) ⇒ (4) (the passage from
`𝒯^b_c` to `𝒯^c`), and gives the direct argument above for Noetherian algebraic spaces, which is
the one formalized.  It uses GL26 Proposition 3.12 and Lemma 3.1, Stacks 09M8 and 09MB, and the
closed-point step of GL26 Theorem 1.3.

`Φ` need not preserve coproducts for this implication.

## Assumptions

Premises: `Dbcoh.PerfOfFibreBoundedSomeClosedStatement` (GL26 Proposition 3.12, proved in
`SpacesVerified`), `Properness.ClosedPointResidueStatement` (proved in `SpacesVerified`) and
`FieldDualStatement` (above).  Tagged AxiomMath inputs: `LP26.Tag09M8Input`, `LP26.Tag09MBInput`,
those of `Perfectness.dbqc_push_representative_unitD` and of `DescentAscent.perf_le_dbCoh`, and
`Tag06UQInput` (for `Dbcoh.dbCoh_shift`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Perfectness RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **Duality over a field** (statement only, module docstring): for a representative
`x : Spec k ⟶ X`, `N ∈ D_qc(Spec k)` and `n ∈ ℤ`, if every morphism `N ⟶ 𝒪_{Spec k}[n]` is zero
then `H^{-n}(N) = 0`.  Under `D_qc(Spec k) ≃ D(k)` (Stacks 06Z0), `Hom(N, k[n])` is the `k`-linear
dual of `H^{-n}(N)`. -/
def FieldDualStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) : Prop :=
  ∀ {X : AlgebraicSpaces B S hS} (x : Representative X) (N : D B S hS x.space),
    Dqc x.space N → ∀ n : ℤ, (∀ g : N ⟶ (unitD x.space)⟦n⟧, g = 0) →
      IsZero ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS x.space.1 x.space.2) (-n)).obj N)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Noetherian

variable (h09M8 : LP26.Tag09M8Input B S hS) (h09MB : LP26.Tag09MBInput B S hS)
  (h312c : PerfOfFibreBoundedSomeClosedStatement B S hS)
  (hR : Properness.ClosedPointResidueStatement B S hS) (hF : FieldDualStatement B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}

variable [(Dqc X).IsTriangulated]

include h09M8 h09MB in
/-- **A perfect object is homologically finite relative to `D^b_coh(X)`**, for `X` quasi-compact
quasi-separated: for `E` perfect and `F ∈ D^b_coh(X)`, `Hom(E[t], F) = 0` for `t ≪ 0`.  Stacks
09MB (1) for the compact object `E`, applied to the shifts of `F`, which is bounded above. -/
theorem homologicallyFinite_of_perf (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (E : (Dqc X).FullSubcategory)
    (hE : Perf X E.obj) :
    homologicallyFinite (fun F : (Dqc X).FullSubcategory => DbCoh X F.obj) E := by
  intro F hF
  obtain ⟨N, hN⟩ := h09MB hZ X hXqc hXqs E ((h09M8 hZ X hXqc hXqs E).2 hE)
  obtain ⟨⟨a, b, -, hb⟩, -⟩ := (Perfectness.dbqc_iff _).1 hF.1
  refine ⟨-N - b, fun t ht =>
    (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc X).ι E F t).2 fun g => ?_⟩
  have h₁ : ∀ g : (E.obj)⟦t⟧ ⟶ F.obj, g = 0 := by
    intro g
    have : DerivedCategory.TStructure.t.IsLE F.obj b := hb
    have : DerivedCategory.TStructure.t.IsLE (F.obj⟦-t⟧) (b + t) :=
      DerivedCategory.TStructure.t.isLE_shift F.obj b (-t) (b + t) (by omega)
    have h2 : (F.obj⟦-t⟧).IsLE (-N) :=
      DerivedCategory.TStructure.t.isLE_of_le _ (b + t) (-N) (by omega)
    let e : (E.obj)⟦t⟧⟦-t⟧ ≅ E.obj := (shiftFunctorCompIsoId _ t (-t) (by omega)).app E.obj
    have hg : e.inv ≫ g⟦-t⟧' = 0 := hN _ ((Dqc X).le_shift (-t) _ F.property) h2 _
    have hg' : g⟦-t⟧' = 0 :=
      calc g⟦-t⟧' = e.hom ≫ e.inv ≫ g⟦-t⟧' := by
            rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
        _ = 0 := by rw [hg, comp_zero]
    exact (shiftFunctor _ (-t)).map_injective (by rw [hg', Functor.map_zero])
  exact h₁ g

include h312c hR hF h08F4 h08FA hLE hGE hO in
/-- **A homologically finite object of `D^b_coh(X)` is perfect**, for `X` Noetherian: if
`E ∈ D^b_coh(X)` and for every `F ∈ D^b_coh(X)`, `Hom(E, F[n]) = 0` for `n ≫ 0`, then `E` is
perfect.  GL26 Proposition 3.12, (7) ⇒ (1), for `E` bounded and pseudo-coherent: at a closed point
with representative `i` such that `Ri_*𝒪 ∈ D^b_coh(X)`, the derived fibre `Li^*E` is bounded above
because `E` is, and bounded below by the vanishing of `Hom(Li^*E, 𝒪[n]) = Hom(E, Ri_*𝒪[n])` for
`n ≫ 0` and duality over the field (`FieldDualStatement`). -/
theorem perf_of_homologicallyFinite (hX : IsNoetherianSpace hZ X) (E : (Dqc X).FullSubcategory)
    (hE : DbCoh X E.obj)
    (h : homologicallyFinite (fun F : (Dqc X).FullSubcategory => DbCoh X F.obj) E) :
    Perf X E.obj := by
  refine h312c hZ hX.1 hX.2.1 hE.1 hE.2 fun p hp => ?_
  obtain ⟨x, hx, hpc⟩ := hR hZ hX p hp
  refine ⟨x, hx, ?_⟩
  -- `Ri_*𝒪 ∈ D^b_coh(X)`, so `Hom(E[t], Ri_*𝒪) = 0` for `t ≤ i`
  have hAb : Dbqc X ((push x.hom).obj (unitD x.space)) :=
    dbqc_push_representative_unitD h08FA hLE hGE hO hZ hX.2.1 x
  let A : (Dqc X).FullSubcategory := ⟨(push x.hom).obj (unitD x.space), hAb.2⟩
  obtain ⟨i, hi⟩ := h A ⟨hAb, hpc⟩
  have hi' : ∀ t : ℤ, t ≤ i → ∀ g : (E.obj)⟦t⟧ ⟶ (push x.hom).obj (unitD x.space), g = 0 :=
    fun t ht => (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc X).ι E A t).1 (hi t ht)
  -- hence `Hom(Li^*E, 𝒪[n]) = 0` for `n ≥ -i`
  have := Perfectness.push_isTriangulated' x.hom
  have hadd : (push x.hom).Additive := Functor.IsTriangulated.instAdditive _
  have hz : ∀ M : D B S hS x.space, (push x.hom).map (0 : M ⟶ unitD x.space) = 0 := fun M => by
    have h := hadd.map_add (f := (0 : M ⟶ unitD x.space)) (g := 0)
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hpull : ∀ n : ℤ, -i ≤ n →
      ∀ g : (pull x.hom).obj E.obj ⟶ (unitD x.space)⟦n⟧, g = 0 := by
    intro n hn g
    have h0 : ∀ g' : ((pull x.hom).obj E.obj)⟦(0 : ℤ) - n⟧ ⟶ unitD x.space, g' = 0 := by
      intro g'
      let _ := LP26.pull_commShift x.hom
      let c := ((pull x.hom).commShiftIso ((0 : ℤ) - n)).app E.obj
      have h1 : c.hom ≫ g' = 0 := by
        apply ((pullPushAdj x.hom).homEquiv _ _).injective
        rw [hi' (0 - n) (by omega) ((pullPushAdj x.hom).homEquiv _ _ (c.hom ≫ g')),
          Adjunction.homEquiv_unit, hz, comp_zero]
      calc g' = c.inv ≫ c.hom ≫ g' := by rw [← Category.assoc, c.inv_hom_id, Category.id_comp]
        _ = 0 := by rw [h1, comp_zero]
    have h2 := eq_zero_of_shift ((pull x.hom).obj E.obj) (unitD x.space) 0 n h0
      ((shiftFunctorZero _ ℤ).hom.app _ ≫ g)
    calc g = (shiftFunctorZero _ ℤ).inv.app _ ≫ (shiftFunctorZero _ ℤ).hom.app _ ≫ g := by
          rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      _ = 0 := by rw [h2, comp_zero]
  -- `Li^*E` is bounded above (as `E` is) and bounded below (duality over the field)
  have hq : Dqc x.space ((pull x.hom).obj E.obj) := h08F4 x.hom E.obj E.property
  obtain ⟨⟨a, b, -, hb⟩, -⟩ := (Perfectness.dbqc_iff _).1 hE.1
  have hle : ((pull x.hom).obj E.obj).IsLE b :=
    isLE_smallEtaleDerivedModulePullback_obj x.hom E.obj b hb
  have hge : ((pull x.hom).obj E.obj).IsGE (i + 1) :=
    (DerivedCategory.isGE_iff _ (i + 1)).2 fun j hj => by
      have := hF x _ hq (-j) (hpull (-j) (by omega))
      rwa [neg_neg] at this
  exact (Perfectness.dbqc_iff _).2 ⟨⟨i + 1, b, hge, hle⟩, hq⟩

end Noetherian

section Equivalence

variable (h09M8 : LP26.Tag09M8Input B S hS) (h09MB : LP26.Tag09MBInput B S hS)
  (h312c : PerfOfFibreBoundedSomeClosedStatement B S hS)
  (hR : Properness.ClosedPointResidueStatement B S hS) (hF : FieldDualStatement B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (h06 : Tag06UQInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h08F5 : Tag08F5Input B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {Y₁ Y₂ : AlgebraicSpaces B S hS}
  [(Dqc Y₁).IsTriangulated] [(Dqc Y₂).IsTriangulated]
  (Φ : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory) [Φ.CommShift ℤ]
  [Φ.PreservesZeroMorphisms]

include h09M8 h09MB h312c hR hF h08F4 h08FA hLE hGE hO h06 hPq h08F5 hGEt hLEt in
/-- **Remark 2.6, (3) ⇒ (4)** (`rmk:equivalences_induced`): for Noetherian algebraic spaces
`Y₁`, `Y₂` and `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` commuting with shifts, if `Φ` restricts to an equivalence
`D^b_coh(Y₁) ⟶ D^b_coh(Y₂)`, then it restricts to an equivalence `Perf(Y₁) ⟶ Perf(Y₂)`.  As in
GL26 (which also cites Canonaco–Haesemeyer–Neeman–Stellari, Theorem B), `Perf` is the class of
homologically finite objects of `D^b_coh` (`homologicallyFinite_of_perf`,
`perf_of_homologicallyFinite`), which an equivalence of `D^b_coh` preserves
(`isEquivalenceOn_homologicallyFinite`). -/
theorem isEquivalenceOn_perf_of_dbCoh (hY₁ : IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂)
    (h : IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory => DbCoh Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory => DbCoh Y₂ A.obj) Φ) :
    IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory => Perf Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory => Perf Y₂ A.obj) Φ := by
  have key := isEquivalenceOn_homologicallyFinite h fun G t hG =>
    have hs := Dbcoh.dbCoh_shift h06 hG t
    have e := (((Dqc Y₁).ι.commShiftIso t).app G).symm
    ⟨dbqc_of_iso e hs.1, Properness.isPseudoCoherent_of_iso e hs.2⟩
  have e : ∀ {X : AlgebraicSpaces B S hS} [(Dqc X).IsTriangulated], IsNoetherianSpace hZ X →
      (fun A : (Dqc X).FullSubcategory => Perf X A.obj) = fun A =>
        DbCoh X A.obj ∧
          homologicallyFinite (fun F : (Dqc X).FullSubcategory => DbCoh X F.obj) A :=
    fun {X} _ hX => funext fun A => propext
      ⟨fun hA => ⟨perf_le_dbCoh hPq h08F5 hGEt hLEt hO hX.1 _ hA,
        homologicallyFinite_of_perf h09M8 h09MB hZ hX.1 hX.2.1 A hA⟩,
      fun hA => perf_of_homologicallyFinite h312c hR hF h08F4 h08FA hLE hGE hO hZ hX A hA.1 hA.2⟩
  rw [e hY₁, e hY₂]
  exact key

end Equivalence

end RelativeFM.Spaces.Equivalences
