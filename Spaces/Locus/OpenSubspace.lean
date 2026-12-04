/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Statements.Notions
import Spaces.LP26.OpenPushforward
import StacksFrontier.AlgebraicGeometry.Spaces.NoetherianPoints
import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceCorrespondence
import StacksFrontier.AlgebraicGeometry.Spaces.PointsMono
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleMorphisms
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.EtaleLocalProperty
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.Noetherian

/-!
# The open subspace of an algebraic space with a given open set of points

Used in the proof of GL26 Proposition 12.8 (`prop:relatively_perfect_locus`,
`Spaces/Locus/Proposition128.lean`), over algebraic spaces.

For an algebraic space `X` and an open subset `W ⊆ |X|` (Stacks 03BZ):

* `openSubspace W hW`, `openSubspaceι W hW : openSubspace W hW ⟶ X`: the open subspace with
  `|openSubspace W hW| = W` (`range_ptsMap_openSubspaceι`), an open immersion, hence flat;
* `openSubspaceLift`: a morphism `t : Z ⟶ X` with `|t|(|Z|) ⊆ W` factors through it;
* `isQuasiCompactSpace_openSubspace`: for `X` Noetherian it is quasi-compact (Stacks 04ZF: `|X|`
  is a Noetherian topological space, so `W` is compact; `LP26.OpenSubspaceQuasiCompactInput`);
* `isAbsolutelyQuasiSeparated_openSubspace`: for `X` quasi-separated it is quasi-separated;
* `isNoetherianSpace_openSubspace`: for `X` Noetherian it is Noetherian (Stacks 03E8, 0465);
* `isOpenEmbedding_ptsMap_openSubspaceι`: `|openSubspace W hW| ⟶ |X|` is an open embedding
  (Stacks 06RV).

AxiomMath: `openSubspaceOfPoints`, `isOpenSubspace_openSubspaceOfPoints`,
`range_pointsMap_ι_openSubspaceOfPoints`,
`noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian`, `exists_atlas_iff_forall_etale`,
`isLocallyNoetherian_isLocal_etale`, `isEtale_comp`, `pointsMap_injective_of_mono`,
`isOpenMap_pointsMap_of_isOpenImmersion` (in the import closure).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Locus

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (W : Set (Pts X)) (hW : IsOpen W)

/-- The open subspace of `X` whose points are the open subset `W ⊆ |X|` (Stacks 03BZ). -/
def openSubspace : AlgebraicSpaces B S hS :=
  ⟨(openSubspaceOfPoints B S hS X.1 W).toFunctor,
    (isOpenSubspace_openSubspaceOfPoints B S hS X.2 W hW).1⟩

/-- The inclusion of the open subspace with point set `W`. -/
def openSubspaceι : openSubspace W hW ⟶ X :=
  ObjectProperty.homMk (openSubspaceOfPoints B S hS X.1 W).ι

/-- The inclusion of `openSubspace W hW` is an open immersion. -/
theorem isOpenImmersion_openSubspaceι :
    IsOpenImmersion B S hS (openSubspaceι W hW).hom :=
  (isOpenSubspace_openSubspaceOfPoints B S hS X.2 W hW).2

/-- The inclusion of `openSubspace W hW` is flat (an open immersion is étale). -/
theorem isFlatHom_openSubspaceι : IsFlatHom (openSubspaceι W hW) :=
  isFlat_of_isEtale B S hS
    (isEtale_of_isOpenImmersion B S hS (isOpenImmersion_openSubspaceι W hW))

/-- `|openSubspace W hW| = W`. -/
theorem range_ptsMap_openSubspaceι : Set.range (ptsMap (openSubspaceι W hW)) = W :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS W

/-- A morphism `t : Z ⟶ X` with `|t|(|Z|) ⊆ W` has its image in the subfunctor cut out by
`W`. -/
theorem range_le_openSubspaceOfPoints {Z : AlgebraicSpaces B S hS} (t : Z ⟶ X)
    (h : Set.range (ptsMap t) ⊆ W) :
    Subfunctor.range t.hom ≤ openSubspaceOfPoints B S hS X.1 W := by
  rintro V _ ⟨a, rfl⟩
  change Set.range (pointsMap B S hS (yoneda.obj V.unop)
    (yonedaEquiv.symm (t.hom.app V a))) ⊆ W
  rw [← yonedaEquiv_symm_naturality_right, pointsMap_comp, Set.range_comp]
  exact (Set.image_subset_range _ _).trans h

/-- A morphism `t : Z ⟶ X` with `|t|(|Z|) ⊆ W` factors through the open subspace with point set
`W` (Stacks 03BZ). -/
def openSubspaceLift {Z : AlgebraicSpaces B S hS} (t : Z ⟶ X)
    (h : Set.range (ptsMap t) ⊆ W) : Z ⟶ openSubspace W hW :=
  ObjectProperty.homMk (Subfunctor.lift t.hom (range_le_openSubspaceOfPoints W t h))

theorem openSubspaceLift_ι {Z : AlgebraicSpaces B S hS} (t : Z ⟶ X)
    (h : Set.range (ptsMap t) ⊆ W) : openSubspaceLift W hW t h ≫ openSubspaceι W hW = t :=
  ObjectProperty.hom_ext _
    (Subfunctor.lift_ι t.hom (range_le_openSubspaceOfPoints W t h))

/-- An open subspace of a Noetherian algebraic space is quasi-compact (Stacks 04ZF: `|X|` is a
Noetherian topological space; Stacks 06RV, `LP26.OpenSubspaceQuasiCompactInput`). -/
theorem isQuasiCompactSpace_openSubspace (hqcO : LP26.OpenSubspaceQuasiCompactInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (hX : IsNoetherianSpace hZ X) :
    IsQuasiCompactSpace B S hS (openSubspace W hW).1 := by
  have : TopologicalSpace.NoetherianSpace (points B S hS X.1) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  refine hqcO X.2 (isOpenSubspace_openSubspaceOfPoints B S hS X.2 W hW) ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

/-- An open subspace of a quasi-separated algebraic space is quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_openSubspace (hZ : B.Contains (⊤_ Scheme.{u}))
    (hX : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    IsAbsolutelyQuasiSeparated B S hS hZ (openSubspace W hW).1 :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ (openSubspace W hW).2 hX
    (LP26.isQuasiSeparated_of_mono' (openSubspaceOfPoints B S hS X.1 W).ι)

/-- **An open subspace of a Noetherian algebraic space is Noetherian**: it is quasi-compact
(`isQuasiCompactSpace_openSubspace`), quasi-separated, and locally Noetherian because every
scheme étale over it is étale over `X` (Stacks 03E8, 0465; an open immersion is étale). -/
theorem isNoetherianSpace_openSubspace (hqcO : LP26.OpenSubspaceQuasiCompactInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (hX : IsNoetherianSpace hZ X) :
    IsNoetherianSpace hZ (openSubspace W hW) :=
  ⟨isQuasiCompactSpace_openSubspace W hW hqcO hZ hX,
    isAbsolutelyQuasiSeparated_openSubspace W hW hZ hX.2.1,
    (exists_atlas_iff_forall_etale B S hS _ (fun V : Scheme.{u} => IsLocallyNoetherian V)
      (openSubspace W hW).2).2 fun V g hg =>
      (exists_atlas_iff_forall_etale B S hS X.1 (fun V : Scheme.{u} => IsLocallyNoetherian V)
        X.2).1 hX.2.2 V (g ≫ (openSubspaceι W hW).hom)
        ((isEtale_iff_presheaf_of_yoneda B S hS _).1
          (isEtale_comp B S hS ((isEtale_iff_presheaf_of_yoneda B S hS g).2 hg)
            (isEtale_of_isOpenImmersion B S hS (isOpenImmersion_openSubspaceι W hW))))⟩

/-- `|openSubspace W hW| ⟶ |X|` is an open embedding (Stacks 06RV: the inclusion is a
monomorphism, so injective on points; an open immersion is open on points). -/
theorem isOpenEmbedding_ptsMap_openSubspaceι :
    Topology.IsOpenEmbedding (ptsMap (openSubspaceι W hW)) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_pointsMap B S hS _)
    (pointsMap_injective_of_mono B S hS (openSubspaceOfPoints B S hS X.1 W).ι)
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ (isOpenImmersion_openSubspaceι W hW))

end RelativeFM.Spaces.Locus
