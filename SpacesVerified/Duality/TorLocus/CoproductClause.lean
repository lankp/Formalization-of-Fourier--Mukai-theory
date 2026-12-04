/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.TorLocus.AffineEmbedding
import SpacesVerified.Conservative
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.PerfectComposition

/-!
# The coproduct clause of Neeman's Theorem 6.10 for the trivial square

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), **Theorem 6.10**, coproduct clause, for the trivial square (`v = id`) and Noetherian
algebraic spaces: for `g : X ⟶ Z` proper and `a : V ⟶ X` étale with `g ∘ a` perfect, the
functor `La^*g^× : D_qc(Z) ⥤ D_qc(V)` respects coproducts.

* `preservesCoproducts_of_comp_pullQc`: respecting coproducts can be tested after `Lt^*` for a
  flat surjective `t` (GL26 Lemma 2.14: `Lt^*` reflects isomorphisms on `D_qc`).
* `preservesCoproducts_upperTimes_comp_pullQc_of_isAffine_base`: the case of an affine `Z`, from
  the case of an affine `V` (`preservesCoproducts_upperTimes_comp_pullQc_of_isAffine`) through an
  affine étale surjective chart of `V`.

## Main results

* `reflectsIsomorphisms_pullQc`: `Lt^* : D_qc(V) ⥤ D_qc(V')` reflects isomorphisms for `t` flat and
  surjective (GL26 Lemma 2.14 …
* `preservesCoproducts_of_comp_pullQc`: Respecting coproducts can be tested after a flat surjective
  pullback.
* `preservesCoproducts_upperTimes_comp_pullQc_of_isAffine_base`: [Nee23, Theorem 6.10], coproduct
  clause, for the trivial square over an affine base.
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

/-- `Lt^* : D_qc(V) ⥤ D_qc(V')` reflects isomorphisms for `t` flat and surjective (GL26
Lemma 2.14, `isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional`). -/
theorem reflectsIsomorphisms_pullQc {V V' : AlgebraicSpaces B S hS} (t : V' ⟶ V)
    (htf : IsFlat B S hS t.hom) (hts : IsSurjective B S hS t.hom) :
    (pullQc t).ReflectsIsomorphisms := by
  refine ⟨fun {E F} φ hφ => ?_⟩
  have h : IsIso ((pull t).map φ.hom) :=
    (inferInstance : IsIso ((ObjectProperty.ι _).map ((pullQc t).map φ)))
  have := isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional t htf hts φ.hom E.property
      F.property h
  exact (isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)).1 this

/-- **Respecting coproducts can be tested after a flat surjective pullback**: if
`F ⋙ Lt^*` respects coproducts for `t : V' ⟶ V` flat, surjective and quasi-compact and
quasi-separated, then so does `F : 𝒯 ⥤ D_qc(V)`. -/
theorem preservesCoproducts_of_comp_pullQc {𝒯 : Type*} [Category 𝒯]
    {V V' : AlgebraicSpaces B S hS} (t : V' ⟶ V) (htf : IsFlat B S hS t.hom)
    (hts : IsSurjective B S hS t.hom) (htqc : IsQuasiCompact B S hS t.hom)
    (htqs : IsQuasiSeparated B S hS t.hom) {F : 𝒯 ⥤ (Spaces.Dqc V).FullSubcategory}
    (J : Type u) (h : PreservesColimitsOfShape (Discrete J) (F ⋙ pullQc t)) :
    PreservesColimitsOfShape (Discrete J) F := by
  have := reflectsIsomorphisms_pullQc t htf hts
  have : HasColimitsOfShape (Discrete J) (Spaces.Dqc V).FullSubcategory :=
    (tag08F3 B S hS V.1 V.2 : HasCoproducts.{u} _) J
  have := preservesCoproducts_pullQc t htqc htqs J
  have : ReflectsColimitsOfShape (Discrete J) (pullQc t) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves F (pullQc t)

/-- **[Nee23, Theorem 6.10], coproduct clause, for the trivial square over an affine base**: for
`g : X ⟶ Z` proper with `Z` affine Noetherian and `a : V ⟶ X` étale with `V` Noetherian and
`g ∘ a` perfect, `La^*g^×` respects coproducts. -/
theorem preservesCoproducts_upperTimes_comp_pullQc_of_isAffine_base {TZ : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TZ)]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj TZ)] {X V : AlgebraicSpaces B S hS}
    (g : X ⟶ representedSpace TZ) (a : V ⟶ X) (hg : IsQcqsHom hZ g)
    (hgp : Space.IsProper B S hS g.hom) (hXN : Space.IsNoetherian B S hS hZ X.1)
    (hVN : Space.IsNoetherian B S hS hZ V.1) (hét : IsEtale B S hS a.hom)
    (hperf : Space.IsPerfect B S hS (a ≫ g).hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc a) := by
  obtain ⟨U, htsurj, htaff, -, hUN, -⟩ := exists_noetherian_chart hZ V hVN
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) := htaff
  let t := chartToSpace B S hS V U
  have htét : IsEtale B S hS t.hom := isEtale_chartToSpace B S hS V U
  have hU := isQcqsHom_of_qcqs hZ t hUN.1 hUN.2.1 hVN.2.1
  refine preservesCoproducts_of_comp_pullQc t (isFlat_of_isEtale B S hS htét) htsurj hU.qc hU.qs J
    ?_
  have hta : IsEtale B S hS (t ≫ a).hom := isEtale_comp B S hS htét hét
  have htperf : Space.IsPerfect B S hS ((t ≫ a) ≫ g).hom := by
    rw [Category.assoc]
    exact isPerfect_comp B S hS (perfect_isEtaleLocalOnSourceAndTarget inferInstance)
      (chartSpace B S hS V U).2 V.2 (representedSpace TZ).2 _ _
      (isPerfect_of_isFlat_of_isLocallyOfFinitePresentation t (isFlat_of_isEtale B S hS htét)
        (isLocallyOfFinitePresentation_of_isEtale B S hS htét)) hperf
  have h := preservesCoproducts_upperTimes_comp_pullQc_of_isAffine (TV := U.1.left) g (t ≫ a) hg
    hgp hXN hta htperf J
  have e : upperTimes g hg ⋙ pullQc (t ≫ a) ≅ (upperTimes g hg ⋙ pullQc a) ⋙ pullQc t :=
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (quasicoherentDerivedModulePullbackCompIso t a)).symm
  have : PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc (t ≫ a)) := h
  exact preservesColimitsOfShape_of_natIso e

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.reflectsIsomorphisms_pullQc
#print axioms RelativeFM.SpacesVerified.Duality.preservesCoproducts_of_comp_pullQc
#print axioms
  RelativeFM.SpacesVerified.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isAffine_base
