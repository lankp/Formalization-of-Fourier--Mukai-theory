/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.ConeKernel
import Spaces.Elliptic.Coherence
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionStructureSharpInverseImage
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionModulePushforwardRightExact
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardHigherDirectImages
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackUnitValue
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedOfExactFunctor

/-!
# `C_g[-1]` is the ideal sheaf of a closed immersion

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11:
"Since `f` is proper, the diagonal `Δ_f` is a closed immersion.  Hence, `𝓘_{Δ_f}` is the negative
shift of the cone of the unit `𝒪_{Y ×_X Y} → R(Δ_f)_*𝒪_Y`" (proof of Theorem 1.7,
`thm:elliptic_fibration_autoequivalence`; also Lemma 11.1, `lem:ideal_sheaf_relatively_perfect`,
and Proposition 11.4, `prop:derived_pullback_ideal_sheaf`).

For a closed immersion `g : X ⟶ Y` of algebraic spaces, let `𝓘 = ker(g^♯ : 𝒪_Y ⟶ g_*𝒪_X)` be its
ideal sheaf (`structureMap g`, AxiomMath's `RingedToposHom.unitStructureMap` of the morphism of
small étale ringed topoi, read in the model `modulePushforward` of `g_*`).  This file proves
`C_g[-1] ≅ 𝓘[0]`, for `C_g` the cone of the unit `𝒪_Y ⟶ Rg_*𝒪_X` (`structureCone g`):
`nonempty_shift_structureCone_iso`.  For the diagonal of a proper `f : Y ⟶ X`, this identifies
`diagIdeal f = C_f[-1]` with the ideal sheaf of `Δ_f`, placed in degree zero
(`nonempty_diagIdeal_iso`).

## Proof

* `g_*` is exact (Stacks 08KS for spaces, AxiomMath's
  `preservesFiniteColimits_modulePushforward_of_isClosedImmersion`), so `Rg_*` is computed
  degreewise (AxiomMath's `smallEtaleDerivedModulePushforwardIso` and
  `Stacks.Homology.rightDerivedIsoMapDerivedCategory`): `Rg_*(M[0]) ≅ (g_*M)[0]`, naturally in `M`
  (`singlePushIso`).
* `g^♯` is an epimorphism (Stacks 03MB: `epi_structureSharpSet`; on underlying sheaves of sets the
  structure map of modules is `g^♯`, `RingedToposHom.moduleSheafFunctor_map_unitStructureMap`).
* Through `𝒪_Y[0] ≅ 𝒪_Y[0]` and `Rg_*𝒪_X[0] ≅ (g_*𝒪_X)[0]`, the unit `𝒪_Y ⟶ Rg_*𝒪_X` is `w[0]` for a
  map `w : 𝒪_Y ⟶ g_*𝒪_X` of modules.  It is not shown that `w = g^♯`, only that `w = g^♯ ≫ g_*(s)`
  for an automorphism `s` of `𝒪_X` (`exists_iso_map_comp_eq`): both `w` and `g^♯` generate
  `Hom(𝒪_Y, g_*𝒪_X)` freely over `End(𝒪_X)` acting through `g_*`, `w` by the derived adjunction
  `Lg^* ⊣ Rg_*` and `Lg^*𝒪_Y ≅ 𝒪_X`, `g^♯` by the adjunction `g^* ⊣ g_*` and `g^*𝒪_Y ≅ 𝒪_X`
  (AxiomMath's `isIso_pullbackUnitStructureMap`).  So `w` is an epimorphism with kernel `𝓘`.
* A distinguished triangle whose first morphism is `w[0]` for an epimorphism `w` has third object
  `(ker w)[1]` (`nonempty_shift_obj₃_iso_single_kernel`).

The comparison of the derived unit with the underived one, which the plan expected to need, is
avoided by the generation argument.  All AxiomMath results used are in the `Spaces` import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements

/-! ### Two generators of a Hom set over an endomorphism ring -/

section Abstract

variable {AY AX DY DX : Type*} [Category AY] [Category AX] [Category DY] [Category DX]

/-- **The transpose of an isomorphism generates.**  For an adjunction `L ⊣ R`, an isomorphism
`ι : R ≅ F`, and an isomorphism `P : L uY ⟶ uX`, every `h : uY ⟶ F uX` is `v ≫ F(s)` for an
endomorphism `s` of `uX`, where `v` is the transpose of `P` followed by `ι`. -/
theorem exists_eq_transpose_comp {L : AY ⥤ AX} {R F : AX ⥤ AY} (adj : L ⊣ R) (ι : R ≅ F)
    {uY : AY} {uX : AX} (P : L.obj uY ⟶ uX) [IsIso P] (h : uY ⟶ F.obj uX) :
    ∃ s : uX ⟶ uX, h = (adj.homEquiv _ _ P ≫ ι.hom.app uX) ≫ F.map s := by
  refine ⟨inv P ≫ (adj.homEquiv _ _).symm (h ≫ ι.inv.app uX), ?_⟩
  rw [Category.assoc, ← ι.hom.naturality, ← Category.assoc,
    ← Adjunction.homEquiv_naturality_right, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- **The transpose of an isomorphism generates freely**: with the notation of
`exists_eq_transpose_comp`, `v ≫ F(s) = v` only for `s = 𝟙`. -/
theorem eq_id_of_transpose_comp {L : AY ⥤ AX} {R F : AX ⥤ AY} (adj : L ⊣ R) (ι : R ≅ F)
    {uY : AY} {uX : AX} (P : L.obj uY ⟶ uX) [IsIso P] (s : uX ⟶ uX)
    (hs : (adj.homEquiv _ _ P ≫ ι.hom.app uX) ≫ F.map s = adj.homEquiv _ _ P ≫ ι.hom.app uX) :
    s = 𝟙 uX := by
  rw [Category.assoc, ← ι.hom.naturality, ← Category.assoc, cancel_mono,
    ← Adjunction.homEquiv_naturality_right] at hs
  rw [← cancel_epi P, (adj.homEquiv _ _).injective hs, Category.comp_id]

/-- **The derived unit at `uY[0]` is `v[0]` up to an automorphism of `uX`.**  Let `LD ⊣ RD` be
an adjunction, `sY`, `sX` fully faithful functors ("placing in degree zero"), `F` a functor with
`e : sX ⋙ RD ≅ F ⋙ sY`, and `ε : LD(sY uY) ≅ sX uX`.  If every `h : uY ⟶ F uX` is `v ≫ F(s)` for
a unique endomorphism `s`, then `sY.map (v ≫ F(s))` is the derived unit
`sY uY ⟶ RD LD (sY uY) ⟶ RD (sX uX) ≅ sY (F uX)` for an automorphism `s` of `uX`. -/
theorem exists_iso_map_comp_eq {LD : DY ⥤ DX} {RD : DX ⥤ DY} (adjD : LD ⊣ RD) (sY : AY ⥤ DY)
    (sX : AX ⥤ DX) [sY.Full] [sY.Faithful] [sX.Full] [sX.Faithful] (F : AX ⥤ AY)
    (e : sX ⋙ RD ≅ F ⋙ sY) {uY : AY} {uX : AX} (ε : LD.obj (sY.obj uY) ≅ sX.obj uX)
    (v : uY ⟶ F.obj uX) (hv : ∀ h : uY ⟶ F.obj uX, ∃ s : uX ⟶ uX, h = v ≫ F.map s)
    (hv' : ∀ s : uX ⟶ uX, v ≫ F.map s = v → s = 𝟙 uX) :
    ∃ s : uX ≅ uX, sY.map (v ≫ F.map s.hom) =
      (adjD.unit.app (sY.obj uY) ≫ RD.map ε.hom) ≫ e.hom.app uX := by
  obtain ⟨w, hw⟩ := sY.map_surjective ((adjD.unit.app (sY.obj uY) ≫ RD.map ε.hom) ≫ e.hom.app uX)
  -- the unit followed by `RD (sX t)` is the transpose of `ε ≫ sX t`
  have hU : ∀ t : uX ⟶ uX, (adjD.unit.app (sY.obj uY) ≫ RD.map ε.hom) ≫ RD.map (sX.map t) =
      adjD.homEquiv _ _ (ε.hom ≫ sX.map t) := fun t => by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  have hwt : ∀ t : uX ⟶ uX, sY.map (w ≫ F.map t) =
      adjD.homEquiv _ _ (ε.hom ≫ sX.map t) ≫ e.hom.app uX := fun t => by
    rw [Functor.map_comp, hw, Category.assoc, ← Functor.comp_map F sY, ← e.hom.naturality,
      Functor.comp_map, ← Category.assoc, hU]
  -- `w` generates freely as well
  have hw₁ : ∀ h : uY ⟶ F.obj uX, ∃ t : uX ⟶ uX, h = w ≫ F.map t := fun h => by
    obtain ⟨t, ht⟩ := sX.map_surjective (ε.inv ≫ (adjD.homEquiv _ _).symm (sY.map h ≫ e.inv.app uX))
    refine ⟨t, sY.map_injective ?_⟩
    rw [hwt, ht, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply, Category.assoc,
      Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  have hw₂ : ∀ t : uX ⟶ uX, w ≫ F.map t = w → t = 𝟙 uX := fun t h => by
    have h' : adjD.homEquiv _ _ (ε.hom ≫ sX.map t) ≫ e.hom.app uX =
        adjD.homEquiv _ _ (ε.hom ≫ sX.map (𝟙 uX)) ≫ e.hom.app uX := by
      rw [← hwt, ← hwt, h, CategoryTheory.Functor.map_id, Category.comp_id]
    rw [cancel_mono] at h'
    have h'' := (adjD.homEquiv _ _).injective h'
    rw [cancel_epi] at h''
    exact sX.map_injective h''
  obtain ⟨t, ht⟩ := hw₁ v
  obtain ⟨s, hs⟩ := hv w
  have hst : s ≫ t = 𝟙 uX := hv' _ (by rw [Functor.map_comp, ← Category.assoc, ← hs, ← ht])
  have hts : t ≫ s = 𝟙 uX := hw₂ _ (by rw [Functor.map_comp, ← Category.assoc, ← ht, ← hs])
  exact ⟨⟨s, t, hst, hts⟩, by rw [← hs, hw]⟩

end Abstract

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Instances on the small étale ringed topos -/

section Instances

/-! The instances on the small étale ringed topos asked by AxiomMath's statements on morphisms of
ringed topoi, recorded as AxiomMath records them
(`Quot/Helpers/SmallEtaleObstructionDescentNaturality`, outside the `Spaces` closure): unrecorded,
their search through `smallEtaleRingedTopos` exceeds the heartbeat budget. -/

variable (W : AlgebraicSpaces B S hS)

theorem smallEtale_hasSheafCompose_forget_ringCat :
    (smallEtaleRingedTopos B S hS W).J.HasSheafCompose (forget RingCat.{u}) :=
  inferInstanceAs ((SmallEtale.topology B S hS W.1).HasSheafCompose (forget RingCat.{u}))

theorem smallEtale_hasSheafCompose_forget₂_commRingCat :
    (smallEtaleRingedTopos B S hS W).J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u}) :=
  inferInstanceAs
    ((SmallEtale.topology B S hS W.1).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u}))

theorem smallEtale_hasSheafCompose_forget_addCommGrpCat :
    (smallEtaleRingedTopos B S hS W).J.HasSheafCompose (forget AddCommGrpCat.{u}) :=
  inferInstanceAs ((SmallEtale.topology B S hS W.1).HasSheafCompose (forget AddCommGrpCat.{u}))

theorem smallEtale_hasWeakSheafify_addCommGrpCat :
    HasWeakSheafify (smallEtaleRingedTopos B S hS W).J AddCommGrpCat.{u} :=
  inferInstanceAs (HasWeakSheafify (SmallEtale.topology B S hS W.1) AddCommGrpCat.{u})

theorem smallEtale_hasSheafify_addCommGrpCat :
    HasSheafify (smallEtaleRingedTopos B S hS W).J AddCommGrpCat.{u} :=
  inferInstanceAs (HasSheafify (SmallEtale.topology B S hS W.1) AddCommGrpCat.{u})

theorem smallEtale_wEqualsLocallyBijective_addCommGrpCat :
    (smallEtaleRingedTopos B S hS W).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstanceAs ((SmallEtale.topology B S hS W.1).WEqualsLocallyBijective AddCommGrpCat.{u})

end Instances

attribute [local instance 10000] smallEtale_hasSheafCompose_forget_ringCat
  smallEtale_hasSheafCompose_forget₂_commRingCat smallEtale_hasSheafCompose_forget_addCommGrpCat
  smallEtale_hasWeakSheafify_addCommGrpCat smallEtale_wEqualsLocallyBijective_addCommGrpCat

/-! ### The closed immersion -/

section ClosedImmersion

variable {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)

/-- **The structure map `g^♯ : 𝒪_Y ⟶ g_*𝒪_X`** of modules: AxiomMath's
`RingedToposHom.unitStructureMap` of the morphism of small étale ringed topoi of `g` (on sections,
`g^♯`), read in the model `modulePushforward` of `g_*` (Stacks 03LU). -/
def structureMap : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y) ⟶
    (modulePushforward B S hS g).obj
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X)) :=
  RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g) ≫
    (pushforwardModulesIsoModulePushforward B S hS g).hom.app _

/-- **`g^♯ : 𝒪_Y ⟶ g_*𝒪_X` is surjective for a closed immersion** (Stacks 03MB for spaces,
AxiomMath's `epi_structureSharpSet`). -/
theorem epi_structureMap (hg : IsClosedImmersion B S hS g.hom) : Epi (structureMap g) := by
  have h := RingedToposHom.moduleSheafFunctor_map_unitStructureMap
    (smallEtaleRingedToposHom B S hS g)
  have h2 := epi_structureSharpSet B S hS g hg
  unfold structureSharpSet at h2
  rw [← map_structureSharpCommRing] at h2
  have h3 : Epi ((Stacks.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedTopos B S hS Y).O).moduleSheafFunctor.map
        (smallEtaleRingedToposHom B S hS g).unitStructureMap) := by
    rw [h]
    exact h2
  have : Epi (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g)) := by
    constructor
    intro Z a b hab
    apply (Stacks.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedTopos B S hS Y).O).moduleSheafFunctor.map_injective
    rw [← cancel_epi ((Stacks.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedTopos B S hS Y).O).moduleSheafFunctor.map
          (smallEtaleRingedToposHom B S hS g).unitStructureMap), ← Functor.map_comp,
      ← Functor.map_comp, hab]
  exact epi_comp' this (@IsIso.epi_of_iso _ _ _ _ _
    (Iso.isIso_hom ((pushforwardModulesIsoModulePushforward B S hS g).app _)))

/-- **`Rg_*(M[0]) ≅ (g_*M)[0]` for a closed immersion**, naturally in the module `M`: `g_*` is
exact (Stacks 08KS for spaces), so its total right derived functor `Rg_*` is the functor it
induces on derived categories. -/
def singlePushIso (hg : IsClosedImmersion B S hS g.hom) :
    DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0 ⋙ push g ≅
      modulePushforward B S hS g ⋙ DerivedCategory.singleFunctor _ 0 := by
  have := preservesFiniteColimits_modulePushforward_of_isClosedImmersion B S hS g hg
  have := modulePushforward_additive B S hS g
  have := isRightAdjoint_modulePushforward B S hS g
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  exact Functor.isoWhiskerLeft _ (smallEtaleDerivedModulePushforwardIso B S hS g ≪≫
    Stacks.Homology.rightDerivedIsoMapDerivedCategory (modulePushforward B S hS g) _
      (Functor.totalRightDerivedUnit _ _ _)) ≪≫
    (modulePushforward B S hS g).mapDerivedCategorySingleFunctor 0

/-- **The unit `𝒪_Y ⟶ Rg_*𝒪_X` is `g^♯[0]` up to an automorphism of `𝒪_X`**: through
`singlePushIso`, it is `(g^♯ ≫ g_*(s))[0]` for an automorphism `s` of `𝒪_X`. -/
theorem exists_structureUnit_eq (hg : IsClosedImmersion B S hS g.hom) :
    ∃ s : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X) ≅ SheafOfModules.unit _,
      (DerivedCategory.singleFunctor _ 0).map
          (structureMap g ≫ (modulePushforward B S hS g).map s.hom) =
        structureUnit g ≫ (singlePushIso g hg).hom.app _ := by
  let φ := smallEtaleRingedToposHom B S hS g
  let adj := RingedToposHom.pullbackAdjPushforwardModules φ
  let ι := pushforwardModulesIsoModulePushforward B S hS g
  have := RingedToposHom.isIso_pullbackUnitStructureMap φ
  -- `g^♯` is the transpose of the isomorphism `g^*𝒪_Y ≅ 𝒪_X`
  have key : structureMap g =
      adj.homEquiv _ _ (RingedToposHom.pullbackUnitStructureMap φ) ≫ ι.hom.app _ :=
    congrArg (· ≫ ι.hom.app _) (RingedToposHom.homEquiv_pullbackUnitStructureMap φ).symm
  exact exists_iso_map_comp_eq (pullPushAdj g) (DerivedCategory.singleFunctor _ 0)
    (DerivedCategory.singleFunctor _ 0) (modulePushforward B S hS g) (singlePushIso g hg)
    (pullStructureIso g) (structureMap g)
    (fun h => by
      obtain ⟨s, hs⟩ := exists_eq_transpose_comp adj ι (RingedToposHom.pullbackUnitStructureMap φ) h
      exact ⟨s, hs.trans (congrArg (· ≫ (modulePushforward B S hS g).map s) key.symm)⟩)
    (fun s hs => eq_id_of_transpose_comp adj ι (RingedToposHom.pullbackUnitStructureMap φ) s
      ((congrArg (· ≫ (modulePushforward B S hS g).map s) key).symm.trans (hs.trans key)))

/-- **`C_g[-1]` is the ideal sheaf of a closed immersion `g : X ⟶ Y`**, placed in degree zero:
`C_g[-1] ≅ (ker(g^♯ : 𝒪_Y ⟶ g_*𝒪_X))[0]`, for `C_g` the cone of the unit `𝒪_Y ⟶ Rg_*𝒪_X`. -/
theorem nonempty_shift_structureCone_iso (hg : IsClosedImmersion B S hS g.hom) :
    Nonempty ((structureCone g)⟦(-1 : ℤ)⟧ ≅
      (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj
        (kernel (structureMap g))) := by
  obtain ⟨s, hs⟩ := exists_structureUnit_eq g hg
  have : Epi (structureMap g ≫ (modulePushforward B S hS g).map s.hom) :=
    epi_comp' (epi_structureMap g hg)
      (@IsIso.epi_of_iso _ _ _ _ _ (Functor.map_isIso _ s.hom))
  have : Mono ((modulePushforward B S hS g).map s.hom) :=
    @IsIso.mono_of_iso _ _ _ _ _ (Functor.map_isIso _ s.hom)
  obtain ⟨e⟩ := nonempty_shift_obj₃_iso_single_kernel
    (structureMap g ≫ (modulePushforward B S hS g).map s.hom) (structureConeTriangle g)
    (structureConeTriangle_distinguished g) (Iso.refl _) ((singlePushIso g hg).app _)
    (hs.symm.trans (Category.id_comp _).symm)
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
    (@kernelCompMono _ _ _ _ _ _ _ _ _ this)⟩

end ClosedImmersion

/-- **`𝓘_{Δ_f} = C_f[-1]` is the ideal sheaf of the diagonal** (GL26, proof of Theorem 1.7,
`thm:elliptic_fibration_autoequivalence`): for `f : Y ⟶ X` proper, `Δ_f` is a closed immersion
and `diagIdeal f ≅ (ker(Δ_f^♯ : 𝒪_{Y ×_X Y} ⟶ (Δ_f)_*𝒪_Y))[0]`. -/
theorem nonempty_diagIdeal_iso {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsProperHom f) :
    Nonempty (diagIdeal f ≅ (DerivedCategory.singleFunctor _ 0).obj
      (kernel (structureMap (pullback.diagonal f)))) :=
  nonempty_shift_structureCone_iso _ (isClosedImmersion_diagonal f hf)

end RelativeFM.Spaces.Elliptic
