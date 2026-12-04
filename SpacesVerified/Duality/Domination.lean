/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Independence
import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionDenseOpenInSchemeTheoreticImage
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionPoints
import StacksFrontier.AlgebraicGeometry.Spaces.OpenImmersionSurjectiveOnPointsIso
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedCriteria
import StacksFrontier.AlgebraicGeometry.Spaces.FibreDegreeStratification
import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants
import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceGeneralizations
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSplitQuasiFinitePart
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ProperCriteria
import StacksFrontier.AlgebraicGeometry.Spaces.ProperClosedImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.ProperPermanence
import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceCorrespondence
import StacksFrontier.AlgebraicGeometry.Spaces.PointsMono

/-!
# Two compactifications are dominated by a third

Neeman 2023, Construction 9.4, for algebraic spaces: any two Nagata compactifications
`f = p₁ ∘ j₁ = p₂ ∘ j₂` of `f : Y ⟶ X` are dominated by a third, through morphisms of
compactifications (`CompactificationHom`).  The third is the scheme-theoretic closure `Z̄` of
`Y` in `X̄₁ ×_X X̄₂` (Stacks 082X): `Y ⟶ X̄₁ ×_X X̄₂` is a quasi-compact immersion (the graph
`Y ⟶ Y ×_X X̄₂` of `j₂` is a closed immersion, Stacks 03KP, followed by a base change of `j₁`), so
`Y ⟶ Z̄` is an open immersion with dense image (Stacks 088G); the projections `qᵢ : Z̄ ⟶ X̄ᵢ` are
proper, and `qᵢ⁻¹(jᵢ(Y)) = Y`: the canonical map `Y ⟶ Z̄ ×_{X̄ᵢ} Y` is an open immersion with
dense image and a section of the separated projection `Z̄ ×_{X̄ᵢ} Y ⟶ Y`, hence a surjective open
immersion, hence an isomorphism.

Consequently `f^!` does not depend on the compactification (`nonempty_upperShriek_iso`,
GL26 `sec:duality_functors`).

Nothing is assumed: every input is an AxiomMath theorem.

## Main results

* `isPullback_of_isOpenImmersion_of_denseRange`: `q⁻¹(j(T)) = k(T)`.
* `exists_closure_fibreProduct`: The closure of `Y` in `X̄₁ ×_X X̄₂` (Neeman 2023, Construction 9.4;
  the space `X₁₂` of the proof of Stacks …
* `exists_dominating_compactification`: Two compactifications are dominated by a third (Neeman 2023,
  Construction 9.4).
* `nonempty_upperShriek_iso`: `f^!` does not depend on the compactification (GL26
  `sec:duality_functors`; Neeman 2023, Construction 9.4).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Presheaf

variable {T Z W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **`q⁻¹(j(T)) = k(T)`**: let `k : T ⟶ Z` be an open immersion with dense image, `q : Z ⟶ W`
separated and `j = k ≫ q` an open immersion.  Then the square `(k, 𝟙_T, q, j)` is cartesian: the
canonical map `T ⟶ T ×_W Z` is an open immersion with dense image (it is followed by the mono
open immersion `T ×_W Z ⟶ Z`) and a section of the separated projection `T ×_W Z ⟶ T`, so its
image is closed (Stacks 03KP), it is surjective and it is an isomorphism. -/
theorem isPullback_of_isOpenImmersion_of_denseRange (hT : IsAlgebraicSpace B S hS T)
    (hZ : IsAlgebraicSpace B S hS Z) (hW : IsAlgebraicSpace B S hS W) (k : T ⟶ Z) (q : Z ⟶ W)
    (j : T ⟶ W) (hkq : k ≫ q = j) (hk : IsOpenImmersion B S hS k)
    (hdense : DenseRange (pointsMap B S hS T k)) (hq : IsSeparated B S hS q)
    (hj : IsOpenImmersion B S hS j) : IsPullback k (𝟙 T) q j := by
  have hP : IsAlgebraicSpace B S hS (pullback j q) :=
    AlgebraicGeometry.isAlgebraicSpace_pullback B S hS j q hT hZ hW
  let φ : T ⟶ pullback j q := pullback.lift (𝟙 T) k (by rw [Category.id_comp, hkq])
  have hφ₁ : φ ≫ pullback.fst j q = 𝟙 T := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd j q = k := pullback.lift_snd _ _ _
  have hsnd : IsOpenImmersion B S hS (pullback.snd j q) :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).of_isPullback (IsPullback.of_hasPullback j q) hj
  have : Mono (pullback.snd j q) := mono_of_isOpenImmersion B S hS _ hsnd
  have hφo : IsOpenImmersion B S hS φ := isOpenImmersion_of_comp_mono B S hS φ (pullback.snd j q)
    (by rw [hφ₂]; exact hk)
  -- `φ` has dense image
  have hφd : Dense (Set.range (pointsMap B S hS T φ)) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hx⟩ := hne
    have hU' : IsOpen ((pointsMap B S hS _ (pullback.snd j q)) '' U) :=
      isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hsnd U hU
    obtain ⟨_, ⟨u, hu, rfl⟩, ⟨t, ht⟩⟩ :=
      (dense_iff_inter_open.1 hdense) _ hU' ⟨_, ⟨x, hx, rfl⟩⟩
    refine ⟨u, hu, t, ?_⟩
    apply pointsMap_injective_of_mono B S hS (pullback.snd j q)
    rw [← pointsMap_comp_apply, hφ₂, ht]
  -- `φ` is a section of the separated `T ×_W Z ⟶ T`, so its image is closed
  have hfst : IsSeparated B S hS (pullback.fst j q) := isSeparated_pullbackFst B S hS j hq
  have hφc : IsClosedImmersion B S hS φ :=
    isClosedImmersion_of_isSeparated_of_section B S hS (pullback.fst j q) hfst φ hφ₁
  have hcl : IsClosed (Set.range (pointsMap B S hS T φ)) :=
    (isClosedImmersion_iff_isClosed_range_pointsMap B S hS hP φ
      (isImmersion_of_isClosedImmersion B S hS hφc)).1 hφc
  have hsurj : Function.Surjective (pointsMap B S hS T φ) := by
    rw [← Set.range_eq_univ, ← hcl.closure_eq]
    exact hφd.closure_eq
  have : IsIso φ := isIso_of_isOpenImmersion_of_surjective_pointsMap B S hS φ hφo hsurj
  refine IsPullback.of_iso (IsPullback.of_hasPullback j q).flip (asIso φ).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [← hφ₂]
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv]
    exact (IsIso.inv_eq_of_hom_inv_id hφ₁).symm

variable {X X₁ X₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **The closure of `Y` in `X̄₁ ×_X X̄₂`** (Neeman 2023, Construction 9.4; the space `X₁₂` of the
proof of Stacks 0F4B): for two compactifications `f = p₁ ∘ j₁ = p₂ ∘ j₂` of a quasi-compact
`f : T ⟶ X`, there are an algebraic space `Z̄`, an open immersion `k : T ⟶ Z̄` and proper
`qᵢ : Z̄ ⟶ X̄ᵢ` with `p₁ ∘ q₁ = p₂ ∘ q₂` and both squares `(k, 𝟙_T, qᵢ, jᵢ)` cartesian. -/
theorem exists_closure_fibreProduct (hT : IsAlgebraicSpace B S hS T)
    (hX : IsAlgebraicSpace B S hS X)
    (hX₁ : IsAlgebraicSpace B S hS X₁) (hX₂ : IsAlgebraicSpace B S hS X₂) {f : T ⟶ X}
    {j₁ : T ⟶ X₁} {j₂ : T ⟶ X₂} {p₁ : X₁ ⟶ X} {p₂ : X₂ ⟶ X} (hj₁ : IsOpenImmersion B S hS j₁)
    (hj₂ : IsOpenImmersion B S hS j₂) (hp₁ : IsProper B S hS p₁) (hp₂ : IsProper B S hS p₂)
    (h₁ : j₁ ≫ p₁ = f) (h₂ : j₂ ≫ p₂ = f) (hfqc : IsQuasiCompact B S hS f) :
    ∃ (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B S hS Z) (k : T ⟶ Z)
      (q₁ : Z ⟶ X₁) (q₂ : Z ⟶ X₂), IsOpenImmersion B S hS k ∧ IsProper B S hS q₁ ∧
        IsProper B S hS q₂ ∧ q₁ ≫ p₁ = q₂ ≫ p₂ ∧ IsPullback k (𝟙 T) q₁ j₁ ∧
          IsPullback k (𝟙 T) q₂ j₂ := by
  have hP : IsAlgebraicSpace B S hS (pullback p₁ p₂) :=
    AlgebraicGeometry.isAlgebraicSpace_pullback B S hS p₁ p₂ hX₁ hX₂ hX
  have w : j₁ ≫ p₁ = j₂ ≫ p₂ := h₁.trans h₂.symm
  let k₀ : T ⟶ pullback p₁ p₂ := pullback.lift j₁ j₂ w
  -- `k₀` is an immersion: the graph of `j₂` followed by a base change of `j₁`
  have hΓw : 𝟙 T ≫ j₁ ≫ p₁ = j₂ ≫ p₂ := by rw [Category.id_comp, w]
  have hΓ : IsClosedImmersion B S hS (pullback.lift (𝟙 T) j₂ hΓw) :=
    isClosedImmersion_of_isSeparated_of_section B S hS (pullback.fst (j₁ ≫ p₁) p₂)
      (isSeparated_pullbackFst B S hS (j₁ ≫ p₁) hp₂.1) _ (pullback.lift_fst _ _ _)
  let m : pullback (j₁ ≫ p₁) p₂ ⟶ pullback p₁ p₂ :=
    pullback.lift (pullback.fst (j₁ ≫ p₁) p₂ ≫ j₁) (pullback.snd (j₁ ≫ p₁) p₂)
      (by rw [Category.assoc, pullback.condition])
  have hm₁ : m ≫ pullback.fst p₁ p₂ = pullback.fst (j₁ ≫ p₁) p₂ ≫ j₁ := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd p₁ p₂ = pullback.snd (j₁ ≫ p₁) p₂ := pullback.lift_snd _ _ _
  have hmpb : IsPullback m (pullback.fst (j₁ ≫ p₁) p₂) (pullback.fst p₁ p₂) j₁ := by
    refine IsPullback.of_right (h₁₂ := pullback.snd p₁ p₂) (h₂₂ := p₁) (v₁₃ := p₂) ?_ hm₁
      (IsPullback.of_hasPullback p₁ p₂).flip
    rw [hm₂]
    exact (IsPullback.of_hasPullback (j₁ ≫ p₁) p₂).flip
  have hmo : IsOpenImmersion B S hS m :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).of_isPullback hmpb.flip hj₁
  have heq : k₀ = pullback.lift (𝟙 T) j₂ hΓw ≫ m := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, hm₁, pullback.lift_fst_assoc, Category.id_comp]
    · rw [pullback.lift_snd, Category.assoc, hm₂, pullback.lift_snd]
  have himm : IsImmersion B S hS k₀ := by
    rw [heq]
    exact isImmersion_comp B S hS _ _ (isImmersion_of_isClosedImmersion B S hS hΓ)
      (isImmersion_of_isOpenImmersion B S hS hmo)
  -- `k₀` is quasi-compact
  have hqc₀ : IsQuasiCompact B S hS k₀ := by
    refine isQuasiCompact_of_comp_of_isQuasiSeparated B S hS k₀ (pullback.fst p₁ p₂ ≫ p₁) hT hX
      ?_ (isQuasiSeparated_of_isSeparated B S hS
        (isSeparated_comp B S hS _ _ (isSeparated_pullbackFst B S hS p₁ hp₂.1) hp₁.1))
    rw [pullback.lift_fst_assoc, h₁]
    exact hfqc
  -- the scheme-theoretic closure (Stacks 088G)
  obtain ⟨hopen, -, -, -, hdense⟩ :=
    isOpenImmersion_and_dense_toSchemeTheoreticImage_of_qc_or_reduced B S hS hT hP k₀ himm
      (Or.inl hqc₀)
  have hG := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS k₀ hP
  have hk := toSchemeTheoreticImage_ι B S hS k₀
  have hιp : IsProper B S hS (schemeTheoreticImageSubfunctor B S hS k₀).ι :=
    isProper_of_isClosedImmersion B S hS hG.1 hP _ hG.2
  have hfst : IsProper B S hS (pullback.fst p₁ p₂) :=
    isProper_pullback_fst B S hS hX₂ hX hX₁ p₂ p₁ hp₂
  have hsnd : IsProper B S hS (pullback.snd p₁ p₂) := by
    rw [← pullbackSymmetry_hom_comp_fst]
    exact (isProper_isIso_comp_iff B S hS _ _).2 (isProper_pullback_fst B S hS hX₁ hX hX₂ p₁ p₂ hp₁)
  have hq₁ := isProper_comp' B S hS _ _ hP hX₁ hιp hfst
  have hq₂ := isProper_comp' B S hS _ _ hP hX₂ hιp hsnd
  refine ⟨_, hG.1, toSchemeTheoreticImage B S hS k₀,
    (schemeTheoreticImageSubfunctor B S hS k₀).ι ≫ pullback.fst p₁ p₂,
    (schemeTheoreticImageSubfunctor B S hS k₀).ι ≫ pullback.snd p₁ p₂, hopen, hq₁, hq₂,
    by simp only [Category.assoc, pullback.condition], ?_, ?_⟩
  · exact isPullback_of_isOpenImmersion_of_denseRange hT hG.1 hX₁ _ _ j₁
      (by rw [← Category.assoc, hk, pullback.lift_fst]) hopen hdense hq₁.1 hj₁
  · exact isPullback_of_isOpenImmersion_of_denseRange hT hG.1 hX₂ _ _ j₂
      (by rw [← Category.assoc, hk, pullback.lift_snd]) hopen hdense hq₂.1 hj₂

end Presheaf

section Compactifications

variable {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **Two compactifications are dominated by a third** (Neeman 2023, Construction 9.4): for
compactifications `c₁`, `c₂` of a quasi-compact `f : Y ⟶ X` of algebraic spaces there is a
compactification `c₃` with morphisms of compactifications `c₃ ⟶ c₁` and `c₃ ⟶ c₂`. -/
theorem exists_dominating_compactification {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c₁ c₂ : Compactification f) (hfqc : IsQuasiCompact B S hS f.hom) :
    ∃ c₃ : Compactification f,
      Nonempty (CompactificationHom c₃ c₁) ∧ Nonempty (CompactificationHom c₃ c₂) := by
  obtain ⟨Z, hZa, k, q₁, q₂, hk, hq₁, hq₂, hcomm, hpb₁, hpb₂⟩ :=
    exists_closure_fibreProduct Y.2 X.2 c₁.space.2 c₂.space.2 c₁.isOpenImmersion_j
      c₂.isOpenImmersion_j c₁.isProper_p c₂.isProper_p (congrArg (fun g => g.hom) c₁.fac)
      (congrArg (fun g => g.hom) c₂.fac) hfqc
  let Zs : AlgebraicSpaces B S hS := ⟨Z, hZa⟩
  have hkq : k ≫ q₁ = c₁.j.hom := by simpa using hpb₁.w
  let c₃ : Compactification f :=
    { space := Zs
      j := ObjectProperty.homMk k
      p := ObjectProperty.homMk (q₁ ≫ c₁.p.hom)
      isOpenImmersion_j := hk
      isProper_p := isProper_comp' B S hS _ _ c₁.space.2 X.2 hq₁ c₁.isProper_p
      fac := by
        refine ObjectProperty.hom_ext _ ?_
        change k ≫ q₁ ≫ c₁.p.hom = f.hom
        rw [← Category.assoc, hkq]
        exact congrArg (fun g => g.hom) c₁.fac }
  have hφ₁ : IsPullback c₃.j (𝟙 Y) (ObjectProperty.homMk q₁ : Zs ⟶ c₁.space) c₁.j :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) hpb₁
  have hφ₂ : IsPullback c₃.j (𝟙 Y) (ObjectProperty.homMk q₂ : Zs ⟶ c₂.space) c₂.j :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) hpb₂
  exact ⟨c₃, ⟨⟨ObjectProperty.homMk q₁, hq₁, rfl, hφ₁⟩⟩,
    ⟨⟨ObjectProperty.homMk q₂, hq₂, ObjectProperty.hom_ext _ hcomm.symm, hφ₂⟩⟩⟩

/-- **`f^!` does not depend on the compactification** (GL26 `sec:duality_functors`; Neeman 2023,
Construction 9.4): for two Nagata compactifications `c₁`, `c₂` of `f : Y ⟶ X`, `X` Noetherian and
`Y` quasi-compact and quasi-separated, `Lj₁^* ∘ p₁^× ≅ Lj₂^* ∘ p₂^×` on all of `D_qc(X)`, through
a compactification dominating both (`exists_dominating_compactification`,
`upperShriekIsoOfHom`). -/
theorem nonempty_upperShriek_iso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c₁ c₂ : Compactification f) (hXN : IsNoetherian B S hS hZ X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) :
    Nonempty (upperShriek c₁ hXN.1 hXN.2.1 ≅ upperShriek c₂ hXN.1 hXN.2.1) := by
  obtain ⟨c₃, ⟨φ₁⟩, ⟨φ₂⟩⟩ := exists_dominating_compactification c₁ c₂
    (isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXN.2.1 hYqc f.hom)
  exact ⟨(upperShriekIsoOfHom φ₁ hXN hYqc hYqs).symm ≪≫ upperShriekIsoOfHom φ₂ hXN hYqc hYqs⟩

end Compactifications

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isPullback_of_isOpenImmersion_of_denseRange
#print axioms RelativeFM.SpacesVerified.Duality.exists_closure_fibreProduct
#print axioms RelativeFM.SpacesVerified.Duality.exists_dominating_compactification
#print axioms RelativeFM.SpacesVerified.Duality.nonempty_upperShriek_iso
