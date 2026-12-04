/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Equivalences.Approximable
import Spaces.Equivalences.BoundedBelow
import Spaces.Supported.Preferred

/-!
# GL26 Remark 2.6, (1) ⇒ (2): `D^-_coh` is intrinsic in `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.6** (`rmk:equivalences_induced`), over algebraic spaces: for Noetherian algebraic
spaces `Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)`, if (1) `Φ` is an equivalence,
then (2) `Φ` restricts to an equivalence `D^-_coh(Y₁) ⟶ D^-_coh(Y₂)`.

## What is proved

For a quasi-compact quasi-separated algebraic space `X` and a compact generator `G` of `D_qc(X)`:

* `approximable_iff_isPseudoCoherent_univ`, `approximable_iff_isPseudoCoherent`: `E ∈ D_qc(X)` is
  pseudo-coherent iff it is approximable by compact objects modulo the aisle of `G`
  (`Equivalences.approximable`): for every `n` there is a distinguished triangle
  `D → E → F → D[1]` in `D_qc(X)` with `D` compact and `F[-n]` left orthogonal to every `Y` with
  `Hom(G[i], Y) = 0` for all `i ≥ 0`;
* `isCompactGeneratorQc_map`: an equivalence `D_qc(Y₁) ⟶ D_qc(Y₂)` commuting with shifts maps a
  compact generator to a compact generator;
* `dminusCoh_iff_isPseudoCoherent`: for `X` Noetherian, `D^-_coh(X)` is the class of
  pseudo-coherent objects of `D_qc(X)` (Stacks 08IK);
* `isEquivalenceOn_dminusCoh_of_isEquivalence`: (1) ⇒ (2).

## Proof, and the boundedness hypotheses it uses

The first statement is LP26 Lemma 5.9 (`lem:characterize_T-_c`,
`LP26.standardMinusC_iff_isPseudoCoherent`: the pseudo-coherent objects of `D_qc(X)` are Neeman's
`𝒯^-_c` for the standard `t`-structure) with "`F ∈ D^{≤ -n}`" replaced by a condition on `Hom`
groups (`approximable_iff_minusC`).  The replacement uses two bounds for the standard `t`-structure:

* `G ∈ D^{≤ b}` for some `b`: `G` is perfect (Stacks 0AED) and a perfect object of `D(𝒪_X)`, `X`
  quasi-compact, is bounded above (`Supported.PerfectBoundedAboveInput`);
* there is `A` such that every `Y ∈ D_qc(X)` with `Hom(G[i], Y) = 0` for all `i ≥ 0` lies in
  `D^{≥ A}`: GL26 Lemma A.9 (`lem:preferred_eq_class`), in the uniform form
  `Supported.detectsBelowUniformly_stdT_univ`.

In `LP26.standardMinusC_iff_isPseudoCoherent`, Stacks 08HP (approximation by perfect complexes) is
applied to `E` pseudo-coherent, as its statement requires; no object is assumed bounded below.  The
statement is then transported along `D_{qc,|X|}(X) ≃ D_qc(X)` and along `Φ`
(`approximable_map_iff`).

## Relation to GL26

GL26 cites Canonaco–Haesemeyer–Neeman–Stellari, *The passage among the subcategories of weakly
approximable triangulated categories*, Theorem B, for (1) ⇒ (2), and gives the direct argument for
Noetherian algebraic spaces, which is the one formalized here.  It uses LP26 Lemma 5.9 (itself
Lipman–Neeman's approximation by perfect complexes, Stacks 08HP), GL26 Lemma A.9 (Neeman: the
standard `t`-structure of `D_qc(X)` is in the preferred equivalence class) and Stacks 08IK.  The
independence of `𝒯^-_c` from the `t`-structure in the preferred class (Neeman; CHNS Remark 4.1.5)
is the content of `approximable_iff_minusC`.

`Φ` need not preserve coproducts for this implication.

## Assumptions

The tagged AxiomMath inputs of `LP26.standardMinusC_iff_isPseudoCoherent`, of
`Supported.detectsBelowUniformly_stdT_univ` and of `BoxGeneration.exists_isCompactGeneratorQc`,
together with `Supported.PerfectBoundedAboveInput`, `Properness.Tag08IKInput` (08IK) and
`LP26.CoherentOfIsoInput`; nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported RelativeWeakApprox

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section PseudoCoherent

variable (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
  (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS) (h0GFI : Tag0GFIInput B S hS)
  (hbdd : PerfectBoundedAboveInput B S hS)
  (hpqc : LP26.PerfectQcohInput B S hS) (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hsuppT : SupportTriangulatedInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)

include h08F3 hsum h0AED h0GFD h0GFI hbdd hpqc h08HP h073B hqcs in
/-- **Pseudo-coherence is approximability by compact objects**, in `D_{qc,|X|}(X)`: for `X`
quasi-compact quasi-separated, `G` a compact generator and `E` an object of `D_{qc,|X|}(X)`, `E`
is pseudo-coherent iff for every `n` there is a distinguished triangle `D → E → F → D[1]` with `D`
compact and `F[-n]` left orthogonal to `{Y | Hom(G[i], Y) = 0, i ≥ 0}`.  LP26 Lemma 5.9
(`lem:characterize_T-_c`) and GL26 Lemma A.9 (`lem:preferred_eq_class`); the bounds used are
`G ∈ D^{≤ b}` (`G` is perfect) and the uniform lower bound of Lemma A.9. -/
theorem approximable_iff_isPseudoCoherent_univ [(qcohDerived X).IsTriangulated]
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 Set.univ)]
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : DqcZ X Set.univ) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G)
    (E : DqcZ X Set.univ) :
    approximable G (fun D : DqcZ X Set.univ => IsCompactObject.{u} D) E ↔
      (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E.obj.obj := by
  have hT : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]
    exact isCompact_empty
  have hGp := (isCompactObject_iff_isPerfect h0AED X hXqc hZ hXqs Set.univ isClosed_univ hT G).1
    hGc
  obtain ⟨b, hb⟩ := hbdd hXqc _ hGp
  have : (LP26.standardTStructure X Set.univ).IsLE G b :=
    (LP26.standardTStructure_isLE_iff X Set.univ G b).2 hb
  obtain ⟨A, hA⟩ := detectsBelowUniformly_stdT_univ h08F3 hsum h0AED h0GFD h0GFI X hXqc hZ
    hXqs G hGc hGg
  have hU : ∀ Y : DqcZ X Set.univ, genCoaisle G Y →
      (LP26.standardTStructure X Set.univ).IsGE Y A := fun Y hY =>
    (LP26.standardTStructure_isGE_iff X Set.univ Y A).2
      ((stdT_isGE_iff X Set.univ Y A).1 (hA Y hY))
  exact (approximable_iff_minusC (LP26.standardTStructure X Set.univ) (b := b) hU _ E).trans
    (LP26.standardMinusC_iff_isPseudoCoherent X h0AED hpqc h08HP h073B hqcs hZ hXqc hXqs Set.univ
      isClosed_univ hT E)

include h08F3 hsum h0AED h0GFD h0GFI hbdd hpqc h08HP h073B hqcs hsuppT in
/-- **Pseudo-coherence is intrinsic in `D_qc(X)`**: for `X` quasi-compact quasi-separated, `G` a
compact generator of `D_qc(X)` and `E ∈ D_qc(X)`, `E` is pseudo-coherent iff it is approximable by
compact objects modulo the aisle of `G` (`Equivalences.approximable`).  This is
`approximable_iff_isPseudoCoherent_univ` read through `D_{qc,|X|}(X) ≃ D_qc(X)`. -/
theorem approximable_iff_isPseudoCoherent [(Dqc X).IsTriangulated]
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : (Dqc X).FullSubcategory) (hG : IsCompactGeneratorQc G) (E : (Dqc X).FullSubcategory) :
    approximable G (fun D : (Dqc X).FullSubcategory => IsCompactObject.{u} D) E ↔
      IsPseudoCoherent X E.obj := by
  have : (qcohDerived X).IsTriangulated := ‹(Dqc X).IsTriangulated›
  have := isTriangulated_support hsuppT X Set.univ
  let G' : DqcZ X Set.univ := ⟨G, fun _ => Set.subset_univ _⟩
  let E' : DqcZ X Set.univ := ⟨E, fun _ => Set.subset_univ _⟩
  have hGc : IsCompactObject.{u} G' :=
    (isCompactObject_iff_isCompactObject_obj (qcSupportedOn X Set.univ).ι G').2 hG.1
  have hGg : IsPaperGenerator G' := by
    intro F hF
    have h0 : IsZero ((ιZ X Set.univ).obj F) :=
      hG.2 _ F.obj.property fun n g =>
        (Dbcoh.forall_shift_hom_eq_zero_iff X Set.univ G' F n).1 (hF n) g
    exact IsZero.of_full_of_faithful_of_isZero (ιZ X Set.univ) F h0
  have key := approximable_map_iff (qcSupportedOn X Set.univ).ι
    (P := fun D : DqcZ X Set.univ => IsCompactObject.{u} D)
    (Q := fun D : (Dqc X).FullSubcategory => IsCompactObject.{u} D)
    (fun e h => isCompactObject_of_iso e.symm h)
    (fun D => isCompactObject_iff_isCompactObject_obj (qcSupportedOn X Set.univ).ι D) G' E'
  exact key.trans (approximable_iff_isPseudoCoherent_univ h08F3 hsum h0AED h0GFD h0GFI hbdd
    hpqc h08HP h073B hqcs hZ X hXqc hXqs G' hGc hGg E')

end PseudoCoherent

section Generator

variable {Y₁ Y₂ : AlgebraicSpaces B S hS} [(Dqc Y₁).IsTriangulated] [(Dqc Y₂).IsTriangulated]
  (Φ : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory) [Φ.IsEquivalence]

omit [(Dqc Y₂).IsTriangulated] in
/-- An equivalence `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` preserves and reflects compact objects. -/
theorem isCompactObject_map_iff (P : (Dqc Y₁).FullSubcategory) :
    IsCompactObject.{u} P ↔ IsCompactObject.{u} (Φ.obj P) := by
  have hadd : Φ.asEquivalence.functor.Additive :=
    RelativeFM.Adjunction.left_adjoint_additive_of_pretriangulated Φ.asEquivalence.toAdjunction
  exact (Stacks.isCompactObject_iff_sumUniverse_isCompactAb P).trans
    ((SumUniverse.isCompactAb_functor_obj_iff Φ.asEquivalence P).symm.trans
      (Stacks.isCompactObject_iff_sumUniverse_isCompactAb (Φ.obj P)).symm)

variable [Φ.CommShift ℤ] [Φ.PreservesZeroMorphisms]

/-- An equivalence `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` commuting with shifts maps a compact generator of
`D_qc(Y₁)` to a compact generator of `D_qc(Y₂)`. -/
theorem isCompactGeneratorQc_map {G : (Dqc Y₁).FullSubcategory} (hG : IsCompactGeneratorQc G) :
    IsCompactGeneratorQc (Φ.obj G) := by
  refine ⟨(isCompactObject_map_iff Φ G).1 hG.1, fun E hE h => ?_⟩
  let E₂ : (Dqc Y₂).FullSubcategory := ⟨E, hE⟩
  let e : Φ.obj (Φ.objPreimage E₂) ≅ E₂ := Φ.objObjPreimageIso E₂
  have h₀ : ∀ (n : ℤ) (g : (Φ.obj G)⟦n⟧ ⟶ E₂), g = 0 := fun n =>
    (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc Y₂).ι (Φ.obj G) E₂ n).2 (h n)
  have h₂ : ∀ (n : ℤ) (g : (Φ.obj G)⟦n⟧ ⟶ Φ.obj (Φ.objPreimage E₂)), g = 0 := fun n g =>
    calc g = (g ≫ e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      _ = 0 := by rw [h₀ n (g ≫ e.hom), zero_comp]
  have h₁ : IsZero (Φ.objPreimage E₂).obj := hG.2 _ (Φ.objPreimage E₂).property fun n =>
    (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc Y₁).ι G (Φ.objPreimage E₂) n).1
      ((forall_shift_hom_eq_zero_iff_of_fullyFaithful Φ G (Φ.objPreimage E₂) n).2 (h₂ n))
  have h₁' : IsZero (Φ.objPreimage E₂) :=
    IsZero.of_full_of_faithful_of_isZero (Dqc Y₁).ι _ h₁
  exact (Dqc Y₂).ι.map_isZero ((Φ.map_isZero h₁').of_iso e.symm)

end Generator

section Equivalence

variable (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
  (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS) (h0GFI : Tag0GFIInput B S hS)
  (hbdd : PerfectBoundedAboveInput B S hS)
  (hpqc : LP26.PerfectQcohInput B S hS) (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hsuppT : SupportTriangulatedInput B S hS)
  (h06 : Tag06UQInput B S hS) (h0AEC : Tag0AECInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (h08IK : Properness.Tag08IKInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {Y₁ Y₂ : AlgebraicSpaces B S hS}

include h08IK in
/-- **Stacks 08IK**: for `X` Noetherian, an object of `D_qc(X)` lies in `D^-_coh(X)` iff it is
pseudo-coherent. -/
theorem dminusCoh_iff_isPseudoCoherent {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X)
    (E : (Dqc X).FullSubcategory) : DminusCoh X E.obj ↔ IsPseudoCoherent X E.obj :=
  ⟨Properness.isPseudoCoherent_of_dminusCoh h08IK hZ hX,
    Properness.dminusCoh_of_isPseudoCoherent h08IK hZ hX E.property⟩

variable [(Dqc Y₁).IsTriangulated] [(Dqc Y₂).IsTriangulated]
  (Φ : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory) [Φ.CommShift ℤ] [Φ.IsTriangulated]

include h08F3 hsum h0AED h0GFD h0GFI hbdd hpqc h08HP h073B hqcs hsuppT h06
  h0AEC h09M8 h08IK hiso in
/-- **Remark 2.6, (1) ⇒ (2)** (`rmk:equivalences_induced`): for Noetherian algebraic spaces
`Y₁`, `Y₂`, an exact equivalence `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` restricts to an equivalence
`D^-_coh(Y₁) ⟶ D^-_coh(Y₂)`.  As in GL26 (which also cites Canonaco–Haesemeyer–Neeman–Stellari,
Theorem B), `D^-_coh` is the class of pseudo-coherent objects (Stacks 08IK), which is cut out of
`D_qc` by approximability by compact objects (`approximable_iff_isPseudoCoherent`), and the latter
is invariant under equivalences (`approximable_map_iff`). -/
theorem isEquivalenceOn_dminusCoh_of_isEquivalence (hY₁ : IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂) [Φ.IsEquivalence] :
    IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory => DminusCoh Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory => DminusCoh Y₂ A.obj) Φ := by
  obtain ⟨G, hG⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y₁ hY₁.1 hZ hY₁.2.1
  let G₁ : (Dqc Y₁).FullSubcategory := G
  have hG₂ : IsCompactGeneratorQc (Φ.obj G₁) := isCompactGeneratorQc_map Φ hG
  have hiff : ∀ A : (Dqc Y₁).FullSubcategory,
      DminusCoh Y₂ (Φ.obj A).obj ↔ DminusCoh Y₁ A.obj := fun A =>
    (dminusCoh_iff_isPseudoCoherent h08IK hZ hY₂ (Φ.obj A)).trans <|
      (approximable_iff_isPseudoCoherent h08F3 hsum h0AED h0GFD h0GFI hbdd
        hpqc h08HP h073B hqcs hsuppT hZ Y₂ hY₂.1 hY₂.2.1 (Φ.obj G₁) hG₂ (Φ.obj A)).symm.trans <|
      (approximable_map_iff Φ (fun e h => isCompactObject_of_iso e.symm h)
        (isCompactObject_map_iff Φ) G₁ A).trans <|
      (approximable_iff_isPseudoCoherent h08F3 hsum h0AED h0GFD h0GFI hbdd
        hpqc h08HP h073B hqcs hsuppT hZ Y₁ hY₁.1 hY₁.2.1 G₁ hG A).trans
        (dminusCoh_iff_isPseudoCoherent h08IK hZ hY₁ A).symm
  refine isEquivalenceOn_of_fullyFaithfulOn
    (fullyFaithfulOn_of_full_faithful fun A hA => (hiff A).2 hA) fun Bq hB => ?_
  let e : Φ.obj (Φ.objPreimage Bq) ≅ Bq := Φ.objObjPreimageIso Bq
  exact ⟨_, (hiff _).1 (dminusCoh_of_iso hiso ((Dqc Y₂).ι.mapIso e.symm) hB), ⟨e.symm⟩⟩

end Equivalence

end RelativeFM.Spaces.Equivalences
