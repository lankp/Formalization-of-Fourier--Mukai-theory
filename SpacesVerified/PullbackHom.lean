/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.Discharge
import SpacesVerified.InternalHom
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartDiagramCover
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBaseChangeAffine
import StacksFrontier.AlgebraicGeometry.Spaces.FlatAffineCohomologyBaseChangeMap
import StacksFrontier.AlgebraicGeometry.Spaces.HasFiniteTorDimension
import
    StacksFrontier.AlgebraicGeometry.Spaces.Perfect.AffineChartwiseBaseChangeSheafHomPseudoCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedPullbackChartConservative
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedPullbackSheafHomMapComp
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedPullbackSheafHomMapPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAffineDerivedPullbackBoundedBelow
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleChartEquivalenceClosure
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtalePushforwardStructureFiniteTorDimension
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.EtaleTopos

/-!
# GL26 Lemma 2.16 (2): `Lf^*` and `R𝓗om` out of a pseudo-coherent object

Guisado Villalgordo–Lank (GL26), **Lemma 2.16 (2)** (`lem:gortz_wedhorn_internal_hom2`): for
`f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces of finite Tor dimension,
`E` pseudo-coherent on `X` and `G ∈ D^+_qc(X)`, the canonical morphism
`Lf^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E, Lf^*G)` is an isomorphism.

## Main results

* `isIso_sheafHomPullbackMap_of_hasFiniteTorDimension`: the map `ρ_f` of Stacks 08JF,
  `Lf^*R𝓗om(E, G) ⟶ R𝓗om(Lf^*E, Lf^*G)` on `D(𝒪_Y)`, is an isomorphism (for every `f` of
  finite Tor dimension, no quasi-compactness needed).
* `isIso_qcHomPullbackMap_of_isPseudoCoherent_unconditional` (any coherators) and
  `isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent_unconditional` (GL26's setting, the
  coherators of Stacks 0CR4): the lemma, from
  `Spaces.isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso` with Stacks 08F4, 0A8A, 0CR4
  proved.
* Non-vacuity: `isIso_qcHomPullbackMap_of_isPseudoCoherent_unconditional_nonVacuity` (the
  identity, zero objects).

## Implementation notes

### Proof of `isIso_sheafHomPullbackMap_of_hasFiniteTorDimension`

GL26 reduces to schemes (Görtz–Wedhorn, Prop. 22.70).  Here the argument is étale local, as in
AxiomMath's proof of the perfect case (`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect`):

1. Isomorphisms of `D(𝒪_Y)` are étale local on `Y`
   (`isIso_of_forall_covering_isIso_smallEtaleDerivedModulePullback_chartToSpace`).  Every chart
   of `Y` is covered by charts `v : V ⟶ Y` carrying an affine chart diagram over `f`: `V` affine
   and `v ≫ f = g ≫ w` for an affine étale chart `w : W ⟶ X` and `g : V ⟶ W`
   (`exists_hasAffineChartDiagram`).
2. On such a chart, the composition law (`isIso_smallEtaleDerivedPullbackSheafHomMap_comp_iff`)
   writes `ρ_{v ≫ f}` through `Lv^*ρ_f` and `ρ_v`, and `ρ_{g ≫ w}` through `Lg^*ρ_w` and `ρ_g`.
   `ρ_v`, `ρ_w` are isomorphisms since `v`, `w` are étale
   (`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`).
3. `ρ_g` at `(Lw^*E, Lw^*G)` is an isomorphism: `g` is a morphism of affines whose ring map has
   finite Tor dimension (the definition of `HasFiniteTorDimension f`), `Lw^*E` is pseudo-coherent
   (`isPseudoCoherent_smallEtaleDerivedModulePullback`), `Lw^*G ∈ D^+_qc(W)` (Stacks 08F4 and
   étale exactness), and `Lg^*Lw^*G` is bounded below
   (`isBoundedBelow_smallEtaleDerivedModulePullback_representedSpaceMap`); this is AxiomMath's
   affine case, `isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom_of_isPseudoCoherent`
   (Stacks 0E4Q (3), 0E4R), with the Tor-dimension hypothesis transported to the model as in
   AxiomMath's
   `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_hasFiniteTorDimensionRingHom`.
4. Since `v ≫ f = g ≫ w`, `ρ_{v ≫ f}` is an isomorphism, hence `Lv^*ρ_f` is.

### Rendering

"`f` of finite Tor dimension" is AxiomMath's `AlgebraicGeometry.Space.HasFiniteTorDimension f`:
for every square of affine étale charts over `f`, the ring map has finite Tor dimension (the
étale-local form of Stacks 08CG / 06B2).  "`E` pseudo-coherent" is `Spaces.IsPseudoCoherent` and
`D^+_qc` is `Spaces.DplusQc`, as in `Spaces/InternalHom/`.  The quasi-compactness and
quasi-separatedness of `X`, `Y` are used only for the existence of the coherators
(`isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent_unconditional`).

## References

* GL26 Lemma 2.16; Görtz–Wedhorn, Prop. 22.70; Stacks Project, Tags 06B2, 08CG, 08F4, 08JF,
  0A8A, 0CR4, 0E4Q, 0E4R.

## Tags

derived pullback, internal hom, pseudo-coherent, finite Tor dimension, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified

universe u

section Rho

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local instance 3000] Abelian.toPreadditive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The map `ρ_f` of Stacks 08JF is invertible out of a pseudo-coherent object, for `f` of
finite Tor dimension** (the core of GL26 Lemma 2.16 (2), `lem:gortz_wedhorn_internal_hom2`): for
`f : Y ⟶ X` of finite Tor dimension, `E ∈ D(𝒪_X)` pseudo-coherent and `G ∈ D^+_qc(X)`,
`Lf^*R𝓗om(E, G) ⟶ R𝓗om(Lf^*E, Lf^*G)` is an isomorphism.  Proof: module docstring. -/
theorem isIso_sheafHomPullbackMap_of_hasFiniteTorDimension {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : HasFiniteTorDimension f)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hG : DerivedCategoryB.derivedCategoryBPlus
          (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
          (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
            ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) G) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap f E G) := by
  refine isIso_of_forall_covering_isIso_smallEtaleDerivedModulePullback_chartToSpace _
    fun U => ?_
  refine ⟨fun V _ => HasAffineChartDiagram B S hS f V, ?_, fun V a hVW => ?_⟩
  · -- step 1: the charts with an affine chart diagram over `f` cover
    rw [SmallEtale.mem_topology_iff_exists_mem_range]
    intro z
    obtain ⟨W, a, hW, z', hz'⟩ := exists_hasAffineChartDiagram B S hS f U z
    exact ⟨W, a, Sieve.le_generate _ _ a hW, z', hz'⟩
  · obtain ⟨hVaff, W, q, hq, hWaff⟩ := hVW
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left) := hVaff
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left) := hWaff
    have hv := isEtale_chartToSpace B S hS Y V
    have hw := isEtale_chartToSpace B S hS X W
    have hcomm := chartSpaceHom_comp_chartToSpace f q hq
    -- the ring map of `g = chartSpaceHom q` has finite Tor dimension
    have hR : HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS q).hom :=
      hf.hasFiniteTorDimensionRingHom W.1.left V.1.left (chartToSpace B S hS X W)
        (chartToSpace B S hS Y V) q hw hv hcomm
    have hg : IsAffineHom B S hS (chartSpaceHom (X := Y) (Y := X) (V := V) (W := W) q).hom :=
      isAffineHom_of_isAffineSpace B S hS _ (isAffineSpace_yoneda B S hS _ hVaff)
        (isAffineSpace_yoneda B S hS _ hWaff)
    -- step 3: the hypotheses of the affine case at `(Lw^*E, Lw^*G)`
    have hwE := isPseudoCoherent_smallEtaleDerivedModulePullback (chartToSpace B S hS X W) E hE
    have hwGqc := tag08F4 B S hS (chartToSpace B S hS X W) G hG.2
    have hwGb := isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale
      (chartToSpace B S hS X W) hw G hG.1
    have hgK := isBoundedBelow_smallEtaleDerivedModulePullback_representedSpaceMap B S hS q hR
      _ hwGqc hwGb
    have hfin := hasFiniteTorDimension_smallEtaleModelDerivedEquivalence_functor_obj B S hS
      ⟨yoneda.obj W.1.left, isAlgebraicSpace_yoneda B S hS W.1.left⟩ _
      (Stacks.SheafOfModules.canonicalDerivedTensorProduct
        (smallEtaleModelRingedSite B S hS (yoneda.obj W.1.left)
          (isAlgebraicSpace_yoneda B S hS W.1.left))) _
      (hasFiniteTorDimension_derivedPushforward_structureDerived_representedSpaceMap B S hS q hR)
    -- `ρ_{v ≫ f} = ρ_{g ≫ w}` is invertible
    have hvf : IsIso (smallEtaleDerivedPullbackSheafHomMap (chartToSpace B S hS Y V ≫ f) E G) := by
      rw [← isIso_smallEtaleDerivedPullbackSheafHomMap_congr hcomm,
        isIso_smallEtaleDerivedPullbackSheafHomMap_comp_iff]
      have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale _ hw E G
      have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom_of_isPseudoCoherent
        (chartSpaceHom q) hg _ _ hwE ⟨hwGb, hwGqc⟩ hgK hfin
      infer_instance
    -- step 4: so is `Lv^*ρ_f`, `ρ_v` being invertible
    rw [isIso_smallEtaleDerivedPullbackSheafHomMap_comp_iff] at hvf
    have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale _ hv
      ((smallEtaleDerivedModulePullback B S hS f).obj E)
      ((smallEtaleDerivedModulePullback B S hS f).obj G)
    exact IsIso.of_isIso_comp_right _
      (smallEtaleDerivedPullbackSheafHomMap (chartToSpace B S hS Y V)
        ((smallEtaleDerivedModulePullback B S hS f).obj E)
        ((smallEtaleDerivedModulePullback B S hS f).obj G))

end Rho

section Lemma216

open RelativeFM.Spaces

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 2.16 (2)** (`lem:gortz_wedhorn_internal_hom2`), for any coherators: for `f : Y ⟶ X`
of finite Tor dimension, coherators `adjX`, `adjY`, `E` pseudo-coherent and `G ∈ D^+_qc(X)`, the
canonical morphism `Lf^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E, Lf^*G)` is an isomorphism
(`Spaces.isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso` with `ρ_f` invertible,
`isIso_sheafHomPullbackMap_of_hasFiniteTorDimension`, and 08F4, 0A8A proved). -/
@[paper GL26 "lem:gortz_wedhorn_internal_hom" "(2), for any coherators"]
theorem isIso_qcHomPullbackMap_of_isPseudoCoherent_unconditional {X Y : AlgebraicSpaces B S hS} (f :
    Y ⟶ X)
    (hf : HasFiniteTorDimension f)
    {QX : D B S hS X ⥤ (Spaces.Dqc X).FullSubcategory} (adjX : (Spaces.Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ QY)
    (E G : (Spaces.Dqc X).FullSubcategory) (hE : IsPseudoCoherent X E.obj)
    (hG : DplusQc X G.obj) :
    IsIso (qcHomPullbackMap (tag08F4 B S hS) f adjX adjY E G) :=
  isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso (tag08F4 B S hS) (tag0A8A B S hS) f adjX adjY
      E G hE hG
    (isIso_sheafHomPullbackMap_of_hasFiniteTorDimension f hf E.obj hE G.obj hG)

/-- **Lemma 2.16 (2)** (`lem:gortz_wedhorn_internal_hom2`) in GL26's setting: for `f : Y ⟶ X` a
morphism of quasi-compact quasi-separated algebraic spaces of finite Tor dimension, with the
coherators of Stacks 0CR4, `E` pseudo-coherent on `X` and `G ∈ D^+_qc(X)`, the canonical morphism
`Lf^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E, Lf^*G)` is an isomorphism. -/
@[paper GL26 "lem:gortz_wedhorn_internal_hom" "(2)"]
theorem isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent_unconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : HasFiniteTorDimension f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (E G : (Spaces.Dqc X).FullSubcategory) (hE : IsPseudoCoherent X E.obj)
    (hG : DplusQc X G.obj) :
    IsIso (qcHomPullbackMap (tag08F4 B S hS) f (coheratorAdj (tag0CR4 B S hS) hZ X hXqc hXqs)
      (coheratorAdj (tag0CR4 B S hS) hZ Y hYqc hYqs) E G) :=
  isIso_qcHomPullbackMap_of_isPseudoCoherent_unconditional f hf _ _ E G hE hG

/-- **Non-vacuity of Lemma 2.16 (2)**, unconditional: on every algebraic space `X`, the identity
is of finite Tor dimension (it is flat, AxiomMath's `HasFiniteTorDimension.of_isFlat`) and the zero
object is pseudo-coherent and lies in `D^+_qc(X)`; coherators exist on affine spaces
(`exists_coherator_affine_unconditional`). -/
theorem isIso_qcHomPullbackMap_of_isPseudoCoherent_unconditional_nonVacuity (X : AlgebraicSpaces B S
    hS) :
    HasFiniteTorDimension (𝟙 X) ∧ IsPseudoCoherent X (zeroQc X).obj ∧ DplusQc X (zeroQc X).obj :=
  ⟨HasFiniteTorDimension.of_isFlat (isFlatId B S hS X.2),
    IsPseudoCoherent_of_isZero (isZero_zero _), DplusQc_of_isZero (isZero_zero _)⟩

end Lemma216

end RelativeFM.SpacesVerified
