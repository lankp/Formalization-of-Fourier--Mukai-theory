/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Equivalences.Intrinsic
import Spaces.DescentAscent.Lemma109
import Spaces.Dbcoh.Converse
import Spaces.LP26.HomVanishing

/-!
# GL26 Remark 2.6, (2) ⇒ (3): `D^b_coh` is intrinsic in `D^-_coh`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.6** (`rmk:equivalences_induced`), over algebraic spaces: for Noetherian algebraic
spaces `Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)`, if (2) `Φ` restricts to an
equivalence on `D^-_coh`, then (3) `Φ` restricts to an equivalence on `D^b_coh`.

## What is proved

For a Noetherian algebraic space `X`:

* `dminusCoh_of_iso`, `dminusCoh_shift`: `D^-_coh(X)` is closed under isomorphisms and shifts;
* `homBoundedBelow_dminusCoh_iff`: `F ∈ D^-_coh(X)` is bounded below iff for every
  `G ∈ D^-_coh(X)`, `Hom(G[t], F) = 0` for `t ≫ 0` (`Equivalences.homBoundedBelow`).  "⇒" is the
  orthogonality of the standard `t`-structure, `G` being bounded above.  "⇐": take for `G` a
  compact generator of `D_qc(X)` (perfect, hence in `D^-_coh`); GL26 Lemma 6.1
  (`lem:boundedness_via_coaisle`, `h61`) gives `F ∈ D^+`;
* `dbCoh_iff_dminusCoh_and_isGE`: `D^b_coh(X)` is the class of bounded below objects of
  `D^-_coh(X)` (Stacks 08IK);
* `isEquivalenceOn_dbCoh_of_dminusCoh`: (2) ⇒ (3).

## Relation to GL26

GL26 cites Canonaco–Haesemeyer–Neeman–Stellari, Theorem B (the passage from `𝒯^-_c` to
`𝒯^b_c`), and gives the direct argument above, which is the one formalized.  It uses only GL26
Lemma 6.1, that is, Neeman's theorem that the standard `t`-structure of `D_qc(X)` is in
the preferred equivalence class (GL26 Lemma A.9, `Supported.tStructureEquivalent_stdT`). -/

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

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D^-_coh(X)` is closed under isomorphisms (`LP26.CoherentOfIsoInput`). -/
theorem dminusCoh_of_iso (hiso : LP26.CoherentOfIsoInput B S hS) {X : AlgebraicSpaces B S hS}
    {E F : D B S hS X} (e : E ≅ F) (hE : DminusCoh X E) : DminusCoh X F := by
  obtain ⟨⟨b, hb⟩, hc⟩ := hE
  have e' := fun i : ℤ =>
    (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).mapIso e
  exact ⟨⟨b, fun i hi => (hb i hi).of_iso (e' i).symm⟩, fun i =>
    ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso (e' i) (hc i).1, hiso X (e' i) (hc i).2⟩⟩

/-- `D^-_coh(X)` is stable under shifts: `H^i(E[n]) ≅ H^{n+i}(E)`, and coherence is invariant
under isomorphism (`LP26.CoherentOfIsoInput`). -/
theorem dminusCoh_shift (hiso : LP26.CoherentOfIsoInput B S hS) {X : AlgebraicSpaces B S hS}
    {E : D B S hS X} (hE : DminusCoh X E) (n : ℤ) : DminusCoh X (E⟦n⟧) := by
  obtain ⟨⟨b, hb⟩, hc⟩ := hE
  have e : ∀ i : ℤ,
      (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj (E⟦n⟧) ≅
        (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) (n + i)).obj E :=
    fun i => ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).shiftIso
      n i (n + i) rfl).app E
  refine ⟨⟨b - n, fun i hi => (hb (n + i) (by omega)).of_iso (e i)⟩, fun i => ?_⟩
  exact ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso (e i).symm (hc (n + i)).1,
    hiso X (e i).symm (hc (n + i)).2⟩

section Noetherian

variable (h61 : ExistsIsGEIffHomShiftEqZeroStatement B S hS)
  (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08F5 : Tag08F5Input B S hS) (hGEt : PerfectTensorGEInput B S hS)
  (hLEt : PerfectTensorLEInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (h08IK : Properness.Tag08IKInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}

include h08IK in
/-- **`D^b_coh(X)` is the class of bounded below objects of `D^-_coh(X)`**, for `X` Noetherian
(Stacks 08IK). -/
theorem dbCoh_iff_dminusCoh_and_isGE (hX : IsNoetherianSpace hZ X) (E : D B S hS X) :
    DbCoh X E ↔ DminusCoh X E ∧ ∃ a : ℤ, E.IsGE a := by
  constructor
  · intro hE
    obtain ⟨⟨a, -, ha, -⟩, -⟩ := (Perfectness.dbqc_iff _).1 hE.1
    exact ⟨Properness.dminusCoh_of_isPseudoCoherent h08IK hZ hX hE.1.2 hE.2, a, ha⟩
  · rintro ⟨hE, a, ha⟩
    obtain ⟨b, hb⟩ := hE.1
    exact ⟨(Perfectness.dbqc_iff _).2
      ⟨⟨a, b, ha, (DerivedCategory.isLE_iff _ b).2 hb⟩, Properness.dqc_of_dminusCoh hE⟩,
      Properness.isPseudoCoherent_of_dminusCoh h08IK hZ hX hE⟩

variable [(Dqc X).IsTriangulated]

include h61 h06 hsuppT h0AEC h0AED h09M8 hPq h08F5 hGEt hLEt hO h08IK in
/-- **Boundedness below is intrinsic in `D^-_coh(X)`**, for `X` Noetherian: `F ∈ D^-_coh(X)` is
bounded below iff for every `G ∈ D^-_coh(X)`, `Hom(G[t], F) = 0` for `t ≫ 0`.  "⇐" is GL26
Lemma 6.1 (`lem:boundedness_via_coaisle`) for a compact generator of `D_qc(X)`. -/
theorem homBoundedBelow_dminusCoh_iff (hX : IsNoetherianSpace hZ X)
    (F : (Dqc X).FullSubcategory) :
    homBoundedBelow (fun G : (Dqc X).FullSubcategory => DminusCoh X G.obj) F ↔
      ∃ a : ℤ, F.obj.IsGE a := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 X hX.1 hZ hX.2.1
    let P' : (Dqc X).FullSubcategory := P
    have hPp : Perf X P'.obj := (h09M8 hZ X hX.1 hX.2.1 P).1 hP.1
    have hPd : DbCoh X P'.obj := perf_le_dbCoh hPq h08F5 hGEt hLEt hO hX.1 _ hPp
    obtain ⟨i, hi⟩ := h P' ((dbCoh_iff_dminusCoh_and_isGE h08IK hZ hX _).1 hPd).1
    refine (h61 hZ X hX.1 hX.2.1 P hP ((Dqc X).ι.obj F) F.property).2
      ⟨max 0 i, le_max_left _ _, fun t ht => ?_⟩
    exact (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc X).ι P' F t).1
      (hi t (le_trans (le_max_right _ _) ht))
  · rintro ⟨a, ha⟩ G hG
    obtain ⟨c, hc⟩ := hG.1
    have hGle : G.obj.IsLE c := (DerivedCategory.isLE_iff _ c).2 hc
    refine ⟨c - a + 1, fun t ht => ?_⟩
    refine (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc X).ι G F t).2 fun g => ?_
    have h₁ : ∀ g : (G.obj)⟦t⟧ ⟶ F.obj, g = 0 := by
      intro g
      have : DerivedCategory.TStructure.t.IsLE (G.obj⟦t⟧) (c - t) :=
        DerivedCategory.TStructure.t.isLE_shift G.obj c t (c - t) (by omega)
      have : DerivedCategory.TStructure.t.IsLE (G.obj⟦t⟧) (a - 1) :=
        DerivedCategory.TStructure.t.isLE_of_le _ (c - t) (a - 1) (by omega)
      have : DerivedCategory.TStructure.t.IsGE F.obj a := ha
      exact DerivedCategory.TStructure.t.zero g (a - 1) a (by omega)
    exact h₁ g

end Noetherian

section Equivalence

variable (h61 : ExistsIsGEIffHomShiftEqZeroStatement B S hS)
  (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08F5 : Tag08F5Input B S hS) (hGEt : PerfectTensorGEInput B S hS)
  (hLEt : PerfectTensorLEInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (h08IK : Properness.Tag08IKInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {Y₁ Y₂ : AlgebraicSpaces B S hS}
  [(Dqc Y₁).IsTriangulated] [(Dqc Y₂).IsTriangulated]
  (Φ : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory) [Φ.CommShift ℤ]
  [Φ.PreservesZeroMorphisms]

include h61 h06 hsuppT h0AEC h0AED h09M8 hPq h08F5 hGEt hLEt hO h08IK hiso in
/-- **Remark 2.6, (2) ⇒ (3)** (`rmk:equivalences_induced`): for Noetherian algebraic spaces
`Y₁`, `Y₂` and `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` commuting with shifts, if `Φ` restricts to an equivalence
`D^-_coh(Y₁) ⟶ D^-_coh(Y₂)`, then it restricts to an equivalence `D^b_coh(Y₁) ⟶ D^b_coh(Y₂)`. -/
theorem isEquivalenceOn_dbCoh_of_dminusCoh (hY₁ : IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂)
    (h : IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory => DminusCoh Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory => DminusCoh Y₂ A.obj) Φ) :
    IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory => DbCoh Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory => DbCoh Y₂ A.obj) Φ := by
  have key := isEquivalenceOn_homBoundedBelow h fun G t hG =>
    dminusCoh_of_iso hiso (((Dqc Y₁).ι.commShiftIso t).app G).symm (dminusCoh_shift hiso hG t)
  have e₁ : (fun A : (Dqc Y₁).FullSubcategory => DbCoh Y₁ A.obj) = fun A =>
      DminusCoh Y₁ A.obj ∧
        homBoundedBelow (fun G : (Dqc Y₁).FullSubcategory => DminusCoh Y₁ G.obj) A :=
    funext fun A => propext ((dbCoh_iff_dminusCoh_and_isGE h08IK hZ hY₁ A.obj).trans
      (and_congr Iff.rfl (homBoundedBelow_dminusCoh_iff h61 h06 hsuppT h0AEC h0AED h09M8 hPq
        h08F5 hGEt hLEt hO h08IK hZ hY₁ A).symm))
  have e₂ : (fun A : (Dqc Y₂).FullSubcategory => DbCoh Y₂ A.obj) = fun A =>
      DminusCoh Y₂ A.obj ∧
        homBoundedBelow (fun G : (Dqc Y₂).FullSubcategory => DminusCoh Y₂ G.obj) A :=
    funext fun A => propext ((dbCoh_iff_dminusCoh_and_isGE h08IK hZ hY₂ A.obj).trans
      (and_congr Iff.rfl (homBoundedBelow_dminusCoh_iff h61 h06 hsuppT h0AEC h0AED h09M8 hPq
        h08F5 hGEt hLEt hO h08IK hZ hY₂ A).symm))
  rw [e₁, e₂]
  exact key

end Equivalence

end RelativeFM.Spaces.Equivalences
