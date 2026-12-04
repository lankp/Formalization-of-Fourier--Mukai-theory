/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Proposition1012
import Spaces.BaseChangeAdjoints.Corollary94
import Spaces.BaseChangeAdjoints.RelativeDual

/-!
# GL26 Proposition 10.11 (1): descent along a quasi-affine faithfully flat `t`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.

## What is proved

* `phiQcIso`, `phiTQcIso`, `swapPhiQcIso`, `swapPhiTQcIso`: the transforms `Φ_K`, `Φ_{L(t')^*K}`
  of a cube (`PhiQc`, `PhiTQc`) are the transforms `BaseChangeAdjoints.transform` of Proposition
  9.3, and the right adjoint of Proposition 9.3 is `Φ_{K'}` of the exchanged cube.
* `isIso_map_unit_iff_of_mates`, `isIso_map_counit_iff_of_mates` (categorical): through a mate
  pair of isomorphisms, the image of a unit (counit) component is invertible iff the unit (counit)
  of the other adjunction is; `isIso_map_unit_ofNatIso_iff` and its variants: transport along
  isomorphisms of the adjoint functors.
* `descentKernel`, `descentAdj`, `descentAdj'`, `fibreTransformDqcIso`: the adjunctions
  `Φ_K ⊣ Φ_{K'}` over `S'` (independent of `t`) and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` at a
  quasi-affine `t` (Proposition 9.3; the second from Lemma 9.2, `h92`), and the identification of
  the latter's left adjoint with `fibreTransform f₁ f₂ t K` on `D_qc`.
* **`eq_ff_descent`** (`eq:ff_descent1`, `eq:ff_descent2`): for `t` quasi-affine (not necessarily
  flat), `Lt₁^*(η_E)` is invertible iff `η'_{Lt₁^*E}` is, and `Lt₂^*(ε_A)` iff `ε'_{Lt₂^*A}`,
  through `α^{K'}` (Lemma 6.11) and `λ^K` (Proposition 10.5).
* `descent_dqc`: if `Φ_{L(t')^*K}` is fully faithful (an equivalence) on `D_qc`, so is `Φ_K`,
  for `t` quasi-affine, flat and surjective: `eq_ff_descent` and Lemma 2.14
  (`lem:faithfully_flat_is_conservative`).
* **`DescentDbCohQuasiAffineFaithfullyFlatStatement`,
  `descent_dbCoh_quasiAffine_faithfullyFlat_fullyFaithful`,
  `descent_dbCoh_quasiAffine_faithfullyFlat_of_rightAdjoint_dbCoh`: Proposition 10.11 (1)**
  (`prop:descent`, case
  `prop:descent1`): the fully faithful case, and the equivalence case conditional on
  `RightAdjointPreservesDbCohStatement` (which
  `BaseChangeAdjoints.rightAdjointPreservesDbCoh_of_boundedPseudoCoherentKernel` derives from
  `RightAdjointKernelBoundedPseudoCoherentStatement`).  Proof: Lemma 10.9 over `T` (`D^b_coh` ⇒
  `D_qc`),
  `descent_dqc`, Lemma 10.9 over `S'` (`D_qc` ⇒ `D^b_coh`).

## What is used

Tagged AxiomMath inputs, and the premises `h312` (Proposition 3.12 (3) ⇒ (1)), `h44`
(Lemma 4.4), `h62` (Proposition 6.2), all proved in `SpacesVerified`, and `h92`
(`BaseChangeAdjoints.RelativeDualBaseChangeStatement`, Lemma 9.2), which gives the adjunction
`Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` through Proposition 9.3
(`BaseChangeAdjoints.baseChangeTransformAdjOfIsIso`).

## Rendering

"Faithfully flat" is rendered as flat and surjective.  Part (2) (`prop:descent2_closed`, closed
points) is in `Proposition1011Two.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeFM.FMCube

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Mates RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The transforms of a cube as `BaseChangeAdjoints.transform` -/

section Transforms

variable (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS) (hFA : Tag08FAInput B S hS)
  {C : FMCube (AlgebraicSpaces B S hS)} (hC : PushQcqs C) {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K)

/-- `Φ_K` of a cube (`PhiQc`) is the transform `BaseChangeAdjoints.transform` along `f'₂`, `f'₁`
(componentwise the identity). -/
def phiQcIso : PhiQc h4 h5 hFA hC hK ≅
    BaseChangeAdjoints.transform h4 h5 hFA C.f'₂ C.f'₁ hC.qc_f'₁ hC.qs_f'₁ ⟨K, hK⟩ :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `Φ_{L(t')^*K}` of a cube (`PhiTQc`) is the transform along `g'₂`, `g'₁` of `L(t')^*K`. -/
def phiTQcIso : PhiTQc h4 h5 hFA hC hK ≅
    BaseChangeAdjoints.transform h4 h5 hFA C.g'₂ C.g'₁ hC.qc_g'₁ hC.qs_g'₁
      ((pullQc h4 C.t').obj ⟨K, hK⟩) :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The right adjoint of Proposition 9.3 in the order of its proof, `A ↦ R(p)_*(K' ⊗^L L(q)^*A)`,
is `Φ_{K'}` of the exchanged cube (`L(q)^*A ⊗^L K'`), through the symmetry of `⊗^L`. -/
def swapPhiQcIso (hC' : PushQcqs (swapCube C)) (K' : (Dqc C.Y₁₂).FullSubcategory) :
    pullQc h4 C.f'₁ ⋙ tensorQc h5 K' ⋙ pushQc hFA C.f'₂ hC'.qc_f'₁ hC'.qs_f'₁ ≅
      PhiQc h4 h5 hFA hC' K'.property :=
  Functor.isoWhiskerLeft (pullQc h4 C.f'₁) (Functor.isoWhiskerRight (braidQc h5 K') _) ≪≫
    (phiQcIso h4 h5 hFA hC' K'.property).symm

/-- The same for the base-changed kernels: `A ↦ R(g'₂)_*(L(t')^*K' ⊗^L L(g'₁)^*A)` is
`Φ_{L(t')^*K'}` of the exchanged cube. -/
def swapPhiTQcIso (hC' : PushQcqs (swapCube C)) (K' : (Dqc C.Y₁₂).FullSubcategory) :
    pullQc h4 C.g'₁ ⋙ tensorQc h5 ((pullQc h4 C.t').obj K') ⋙
        pushQc hFA C.g'₂ hC'.qc_g'₁ hC'.qs_g'₁ ≅
      PhiTQc h4 h5 hFA hC' K'.property :=
  Functor.isoWhiskerLeft (pullQc h4 C.g'₁) (Functor.isoWhiskerRight (braidQc h5 _) _) ≪≫
    (phiTQcIso h4 h5 hFA hC' K'.property).symm

end Transforms

/-! ### Units and counits through a mate -/

section Mates

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
  {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
  {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂}

/-- If `α : R₁ ⋙ G ⟶ H ⋙ R₂` and its left mate `G ⋙ L₂ ⟶ L₁ ⋙ H` are isomorphisms, then `G`
carries the unit of `L₁ ⊣ R₁` at `c` to an isomorphism iff the unit of `L₂ ⊣ R₂` at `G c` is one
(`unit_mateEquiv_symm`). -/
theorem isIso_map_unit_iff_of_mates (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂)
    (hα : IsIso α) (hlam : IsIso ((mateEquiv adj₁ adj₂).symm α)) (c : C₁) :
    IsIso (G.map (adj₁.unit.app c)) ↔ IsIso (adj₂.unit.app (G.obj c)) := by
  have h := unit_mateEquiv_symm adj₁ adj₂ α c
  constructor
  · intro hu
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance
      ((congrArg IsIso h).mp (@IsIso.comp_isIso _ _ _ _ _ _ _ hu inferInstance))
  · intro hu
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance
      ((congrArg IsIso h).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ hu inferInstance))

/-- The same for the counits: `H` carries the counit of `L₁ ⊣ R₁` at `d` to an isomorphism iff
the counit of `L₂ ⊣ R₂` at `H d` is one (`mateEquiv_counit_symm`). -/
theorem isIso_map_counit_iff_of_mates (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂)
    (hα : IsIso α) (hlam : IsIso ((mateEquiv adj₁ adj₂).symm α)) (d : D₁) :
    IsIso (H.map (adj₁.counit.app d)) ↔ IsIso (adj₂.counit.app (H.obj d)) := by
  have h := mateEquiv_counit_symm adj₁ adj₂ α d
  constructor
  · intro hu
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance
      ((congrArg IsIso h).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hu))
  · intro hu
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance
      ((congrArg IsIso h).mp (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hu))

end Mates

section Transport

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {F F' : C ⥤ D} {R R' : D ⥤ C}

/-- Transporting an adjunction along isomorphisms of its functors does not change whether (the image
under `G` of) a component of its unit is invertible. -/
theorem isIso_map_unit_ofNatIso_iff (adj : F ⊣ R) (e₁ : F ≅ F') (e₂ : R ≅ R') (G : C ⥤ E)
    (c : C) :
    IsIso (G.map (((adj.ofNatIsoLeft e₁).ofNatIsoRight e₂).unit.app c)) ↔
      IsIso (G.map (adj.unit.app c)) := by
  simp only [Adjunction.ofNatIsoRight, Adjunction.ofNatIsoLeft, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, G.map_comp]
  constructor
  · intro h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance
      (@IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h)
  · intro _; infer_instance

/-- `isIso_map_unit_ofNatIso_iff` for `G = 𝟭`. -/
theorem isIso_unit_ofNatIso_iff (adj : F ⊣ R) (e₁ : F ≅ F') (e₂ : R ≅ R') (c : C) :
    IsIso (((adj.ofNatIsoLeft e₁).ofNatIsoRight e₂).unit.app c) ↔ IsIso (adj.unit.app c) := by
  exact isIso_map_unit_ofNatIso_iff adj e₁ e₂ (𝟭 C) c

/-- `isIso_map_unit_ofNatIso_iff` for the counit. -/
theorem isIso_map_counit_ofNatIso_iff (adj : F ⊣ R) (e₁ : F ≅ F') (e₂ : R ≅ R') (G : D ⥤ E)
    (d : D) :
    IsIso (G.map (((adj.ofNatIsoLeft e₁).ofNatIsoRight e₂).counit.app d)) ↔
      IsIso (G.map (adj.counit.app d)) := by
  simp only [Adjunction.ofNatIsoRight, Adjunction.ofNatIsoLeft, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, G.map_comp]
  constructor
  · intro h
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance
      (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h)
  · intro _; infer_instance

/-- `isIso_map_counit_ofNatIso_iff` for `G = 𝟭`. -/
theorem isIso_counit_ofNatIso_iff (adj : F ⊣ R) (e₁ : F ≅ F') (e₂ : R ≅ R') (d : D) :
    IsIso (((adj.ofNatIsoLeft e₁).ofNatIsoRight e₂).counit.app d) ↔ IsIso (adj.counit.app d) := by
  exact isIso_map_counit_ofNatIso_iff adj e₁ e₂ (𝟭 D) d

end Transport

/-! ### The statement of Proposition 10.11 (1) -/

/-- **Proposition 10.11 (1)** (`prop:descent`, case `prop:descent1`).  In Setup 2.20 (`S'`, `T`
Noetherian, `f_i` proper flat) with `t` quasi-affine and faithfully flat, let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`.  If
`Φ_{L(t')^*K}` is fully faithful (`equiv = false`), resp. an equivalence (`equiv = true`), on
`D^b_coh`, then so is `Φ_K`.  "Faithfully flat" is rendered as flat and surjective. -/
def DescentDbCohQuasiAffineFaithfullyFlatStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS :
    B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S'),
    IsNoetherianSpace hZ S' → IsNoetherianSpace hZ T →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    IsQuasiAffineHom t → IsFlatHom t → IsSurjective B S hS t.hom →
    ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsPseudoCoherent _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
      ∀ equiv : Bool, FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) →
        FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)

/-! ### Descent on `D_qc`, and Proposition 10.11 (1) -/

section Descent

variable (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h0E55 : Duality.Tag0E55Input B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (hassoc : PullTensorAssocInput B S hS)
  (hbraid : PullTensorBraidingInput B S hS) (hT : TensorHomDiagonalPerfectInput B S hS)
  (h0A8A : Tag0A8AInput B S hS)
  (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS) (hFA : Tag08FAInput B S hS)
  (hIN : Tag08INInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (h08IKp : Properness.Tag08IKInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h44 : ∀ hZ, RelPerfect.QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (h92 : BaseChangeAdjoints.RelativeDualBaseChangeStatement h4 hFA h0E55)
  (h312 : Properness.PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h08IK : LP26.Tag08IKInput B S hS) (h08HP : LP26.Tag08HPInput B S hS)
  (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : Perfectness.AffinePushforwardLEInput B S hS) (hGE : Perfectness.PushforwardGEInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS) (hLEt : Perfectness.PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- The kernel `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` of the right adjoint of `Φ_K` in Proposition 9.3
(`prop:right_adjoint_pullback`), `f'₁ = pullback.snd f₁ f₂`; `𝐑𝓗om` is `qcHom` for the coherator
of Lemma 2.11 on `Y₁ ×_{S'} Y₂`. -/
def descentKernel (hY₂ : IsNoetherianSpace hZ Y₂) (hW : IsNoetherianSpace hZ (pullback f₁ f₂))
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) : (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom (coheratorAdj h0CR4 hZ _ hW.1 hW.2.1) K).obj
    ((upperTimes hFA h0E55 (ObjectProperty.homMk (pullback.snd f₁ f₂) :
        (⟨pullback f₁ f₂, hW.1, hW.2.1⟩ : Sp B S hS hZ) ⟶ ⟨Y₂, hY₂.1, hY₂.2.1⟩)).obj
      (QuasiPerfectRest.structureQcObj Y₂))

set_option maxHeartbeats 800000 in
-- Proposition 5.12 and the adjunction of Proposition 9.3 are large terms
/-- **The adjunction `Φ_K ⊣ Φ_{K'}` of Proposition 9.3 over `S'`** (`prop:right_adjoint_pullback`
at `t = 1`): for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` quasi-perfect over `Y₂` (from Proposition 6.2 when `K`
is pseudo-coherent and relatively perfect over `Y₂`), `Φ_K` on `D_qc`
(`BaseChangeAdjoints.transform`, which is `transformOver f₁ f₂ K` restricted to `D_qc`:
`transformDqcIso`) is left adjoint to
`A ↦ R(f'₂)_*(K' ⊗^L L(f'₁)^*A)`, `K' = descentKernel`.  From Proposition 5.12 at `G = 𝒪`
(`BaseChangeAdjoints.transformAdjOfIso`).  It does not depend on a base change `t`. -/
def descentAdj (hY₂ : IsNoetherianSpace hZ Y₂) (hW : IsNoetherianSpace hZ (pullback f₁ f₂))
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K.obj) :
    BaseChangeAdjoints.transform h4 h5 hFA (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        (Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
        (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) K ⊣
      pullQc h4 (pullback.snd f₁ f₂) ⋙
        tensorQc h5 (descentKernel h0E55 h0CR4 hFA hZ f₁ f₂ hY₂ hW K) ⋙
          pushQc hFA (pullback.fst f₁ f₂)
            (Kernels.isQuasiCompact_of_isProper (isProperHom_fst hf₂))
            (Kernels.isQuasiSeparated_of_isProper (isProperHom_fst hf₂)) :=
  let fsp : (⟨pullback f₁ f₂, hW.1, hW.2.1⟩ : Sp B S hS hZ) ⟶ ⟨Y₂, hY₂.1, hY₂.2.1⟩ :=
    ObjectProperty.homMk (pullback.snd f₁ f₂)
  haveI := isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect (hassoc := hassoc) (hbraid := hbraid)
      (h08F4 := h4)
    (h08F5 := h5) (h08FA := hFA) (h0E55 := h0E55) (h08IN := hIN) (hT := hT) (h0A8A := h0A8A)
    (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8) (hsuppT := hsuppT) (h0AEC := h0AEC)
    (h0AED := h0AED) (hPq := hPq) fsp.hom (isQcqsHom fsp) hY₂.1
    (coheratorAdj h0CR4 hZ _ hW.1 hW.2.1) (coheratorAdj h0CR4 hZ Y₂ hY₂.1 hY₂.2.1) K hqp
    (QuasiPerfectRest.structureQcObj Y₂)
  BaseChangeAdjoints.transformAdjOfIso hassoc hbraid h4 h5 hFA hIN h0E55 (pullback.fst f₁ f₂)
    fsp.hom (hp₂ := isQcqsHom fsp) (coheratorAdj h0CR4 hZ _ hW.1 hW.2.1) K
    (Kernels.isQuasiCompact_of_isProper (isProperHom_fst hf₂))
    (Kernels.isQuasiSeparated_of_isProper (isProperHom_fst hf₂))
    (fun A => NatIso.isIso_app_of_isIso (tensorComparisonQcNatTrans hassoc hbraid h4 h5 hFA hIN
      fsp.hom h0E55 (isQcqsHom fsp) (coheratorAdj h0CR4 hZ _ hW.1 hW.2.1) K
      (QuasiPerfectRest.structureQcObj Y₂)) A)
    (descentKernel h0E55 h0CR4 hFA hZ f₁ f₂ hY₂ hW K)
    (Iso.refl _)

set_option maxHeartbeats 800000 in
-- Lemma 9.2, Proposition 5.12 and the adjunction of Proposition 9.3 are large terms
/-- **The adjunction `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` of Proposition 9.3 at `t`**
(`prop:right_adjoint_pullback`), for `t` quasi-affine: Lemma 9.2 (`h92`, for the square
`t' : Y₁ ×_{S'} Y₂ ×_{S'} T ⟶ Y₁ ×_{S'} Y₂` over `t₂ : Y₂ ×_{S'} T ⟶ Y₂`, whose `θ_□` is invertible
because `f₁` is flat, Lemma 7.20) and Proposition 5.12 for `L(t')^*K` (quasi-perfect over
`Y₂ ×_{S'} T`), through `BaseChangeAdjoints.baseChangeTransformAdjOfIsIso`.  Its left adjoint is
`fibreTransform f₁ f₂ t K` restricted to `D_qc` (`fibreTransformDqcIso`). -/
def descentAdj' (hY₂ : IsNoetherianSpace hZ Y₂) (hW : IsNoetherianSpace hZ (pullback f₁ f₂))
    (hY₁T : IsNoetherianSpace hZ (pullback f₁ t)) (hY₂T : IsNoetherianSpace hZ (pullback f₂ t))
    (hWT : IsNoetherianSpace hZ (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)))
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hfl₁ : IsFlatHom f₁) (ht : IsQuasiAffineHom t)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKdb : DbCoh _ K.obj)
    (h2 : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (baseChangeKernel f₁ f₂ t K.obj)) :
    BaseChangeAdjoints.transform h4 h5 hFA (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
        (Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
        (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
        ((pullQc h4 (cubeMap f₁ f₂ t)).obj K) ⊣
      pullQc h4 (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) ⋙
        tensorQc h5 ((pullQc h4 (cubeMap f₁ f₂ t)).obj
          (descentKernel h0E55 h0CR4 hFA hZ f₁ f₂ hY₂ hW K)) ⋙
        pushQc hFA (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (Kernels.isQuasiCompact_of_isProper (isProperHom_fst (isProperHom_snd hf₂)))
          (Kernels.isQuasiSeparated_of_isProper (isProperHom_fst (isProperHom_snd hf₂))) :=
  let Ysp : Sp B S hS hZ := ⟨pullback f₁ f₂, hW.1, hW.2.1⟩
  let Xsp : Sp B S hS hZ := ⟨Y₂, hY₂.1, hY₂.2.1⟩
  let X'sp : Sp B S hS hZ := ⟨pullback f₂ t, hY₂T.1, hY₂T.2.1⟩
  let Y'sp : Sp B S hS hZ := ⟨pullback (pullback.snd f₁ t) (pullback.snd f₂ t), hWT.1, hWT.2.1⟩
  let Wsp : Sp B S hS hZ := ⟨pullback f₁ t, hY₁T.1, hY₁T.2.1⟩
  let fsp : Ysp ⟶ Xsp := ObjectProperty.homMk (pullback.snd f₁ f₂)
  let gsp : X'sp ⟶ Xsp := ObjectProperty.homMk (pullback.fst f₂ t)
  let f'sp : Y'sp ⟶ X'sp := ObjectProperty.homMk (pullback.snd _ _)
  let g'sp : Y'sp ⟶ Ysp := ObjectProperty.homMk (cubeMap f₁ f₂ t)
  let qsp : Y'sp ⟶ Wsp := ObjectProperty.homMk (pullback.fst _ _)
  have sq : IsPullback g'sp.hom f'sp.hom fsp.hom gsp.hom := isPullback_cubeMap_snd f₁ f₂ t
  have hfl' : IsFlatHom (pullback.snd f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁
  have hθ := isIso_theta_of_torIndep h4 hFA h08IR hA sq (hTF fsp.hom gsp.hom hfl')
  have h92' := h92 hZ sq hY₂ hW hY₂T hWT (isProperHom_snd hf₁) hfl'
    (IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht)
    hθ (coheratorAdj h0CR4 hZ _ hW.1 hW.2.1) (coheratorAdj h0CR4 hZ _ hWT.1 hWT.2.1) K hKdb h2
  haveI := isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect (hassoc := hassoc) (hbraid := hbraid)
      (h08F4 := h4)
    (h08F5 := h5) (h08FA := hFA) (h0E55 := h0E55) (h08IN := hIN) (hT := hT) (h0A8A := h0A8A)
    (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8) (hsuppT := hsuppT) (h0AEC := h0AEC)
    (h0AED := h0AED) (hPq := hPq) f'sp.hom (isQcqsHom f'sp) hY₂T.1
    (coheratorAdj h0CR4 hZ _ hWT.1 hWT.2.1) (coheratorAdj h0CR4 hZ _ hY₂T.1 hY₂T.2.1)
    ((pullQc h4 g'sp.hom).obj K) hqpT (QuasiPerfectRest.structureQcObj X'sp.obj)
  BaseChangeAdjoints.baseChangeTransformAdjOfIsIso hassoc hbraid h4 h5 hFA hIN h0E55 sq hθ
    (coheratorAdj h0CR4 hZ _ hW.1 hW.2.1) (coheratorAdj h0CR4 hZ _ hWT.1 hWT.2.1) qsp K h92'
    (fun A => NatIso.isIso_app_of_isIso (tensorComparisonQcNatTrans hassoc hbraid h4 h5 hFA hIN
      f'sp.hom h0E55 (isQcqsHom f'sp) (coheratorAdj h0CR4 hZ _ hWT.1 hWT.2.1)
      ((pullQc h4 g'sp.hom).obj K) (QuasiPerfectRest.structureQcObj X'sp.obj)) A)

/-- The left adjoint of `descentAdj'` is `fibreTransform f₁ f₂ t K` restricted to `D_qc`
(definitionally). -/
def fibreTransformDqcIso (hqc : IsQuasiCompact B S hS
      (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hqs : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    BaseChangeAdjoints.transform h4 h5 hFA (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hqc hqs
        ((pullQc h4 (cubeMap f₁ f₂ t)).obj K) ⋙ (Dqc (pullback f₂ t)).ι ≅
      (Dqc (pullback f₁ t)).ι ⋙ fibreTransform f₁ f₂ t K.obj :=
  Iso.refl _

set_option maxHeartbeats 1600000 in
-- the two adjunctions of Proposition 9.3 on the cube of Setup 2.20 are large terms
set_option maxRecDepth 8000 in
set_option synthInstance.maxHeartbeats 400000 in
include hF hA h08IR hTF hTS h073B h073B2 h92 in
/-- **`eq:ff_descent1`, `eq:ff_descent2`** (GL26, proof of Proposition 10.11 (`prop:descent`)):
in Setup 2.20 with `t` quasi-affine (not necessarily flat), for the adjunctions
`Φ_K ⊣ Φ_{K'}` (`descentAdj`) and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` (`descentAdj'`) on `D_qc`:
`Lt₁^*(η_E)` is invertible iff the unit `η'_{Lt₁^*E}` is, and `Lt₂^*(ε_A)` is invertible iff the
counit `ε'_{Lt₂^*A}` is.  GL26 identifies the cones; here the arrows are identified up to the
isomorphisms `α^{K'}` (Lemmas 6.11, 10.2) and `λ^K` (Proposition 10.5)
(`isIso_map_unit_iff_of_mates`, `isIso_map_counit_iff_of_mates`). -/
theorem eq_ff_descent (hY₁ : IsNoetherianSpace hZ Y₁) (hY₂ : IsNoetherianSpace hZ Y₂)
    (hW : IsNoetherianSpace hZ (pullback f₁ f₂)) (hY₁T : IsNoetherianSpace hZ (pullback f₁ t))
    (hY₂T : IsNoetherianSpace hZ (pullback f₂ t))
    (hWT : IsNoetherianSpace hZ (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)))
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K.obj) (hKdb : DbCoh _ K.obj)
    (h2 : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (baseChangeKernel f₁ f₂ t K.obj)) :
    let adj := descentAdj h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
      h0A8A h4 h5 hFA hIN hZ f₁ f₂ hY₂ hW hf₁ hf₂ K hqp
    let adj' := descentAdj' h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
      h0A8A h4 h5 hFA hIN hA h08IR hTF h92 hZ f₁ f₂ t hY₂ hW hY₁T hY₂T hWT hf₁ hf₂ hfl₁ ht K hKdb h2
      hqpT
    (∀ E : (Dqc Y₁).FullSubcategory,
      IsIso ((pullQcP h4 (pullback.fst f₁ t)).map (adj.unit.app E)) ↔
        IsIso (adj'.unit.app ((pullQcP h4 (pullback.fst f₁ t)).obj E))) ∧
    (∀ A : (Dqc Y₂).FullSubcategory,
      IsIso ((pullQcP h4 (pullback.fst f₂ t)).map (adj.counit.app A)) ↔
        IsIso (adj'.counit.app ((pullQcP h4 (pullback.fst f₂ t)).obj A))) := by
  have hC : PushQcqs (setupCube f₁ f₂ t) :=
    ⟨Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁),
      Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
      h073B hZ Y₁.2 hY₁.2.1 hY₁T.1 _, h073B2 hZ (pullback f₁ t).2 hY₁T.2.1 _,
      h073B hZ Y₂.2 hY₂.2.1 hY₂T.1 _, h073B2 hZ (pullback f₂ t).2 hY₂T.2.1 _⟩
  have hC' : PushQcqs (swapCube (setupCube f₁ f₂ t)) :=
    ⟨Kernels.isQuasiCompact_of_isProper (isProperHom_fst hf₂),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_fst hf₂),
      Kernels.isQuasiCompact_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
      h073B hZ Y₂.2 hY₂.2.1 hY₂T.1 _, h073B2 hZ (pullback f₂ t).2 hY₂T.2.1 _,
      h073B hZ Y₁.2 hY₁.2.1 hY₁T.1 _, h073B2 hZ (pullback f₁ t).2 hY₁T.2.1 _⟩
  have hfl'₁ : IsFlatHom (pullback.snd f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁
  have hfl'₂ : IsFlatHom (pullback.fst f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂
  have ht'qc := h073B hZ (pullback f₁ f₂).2 hW.2.1 hWT.1 (cubeMap f₁ f₂ t).hom
  have ht'qs := h073B2 hZ (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)).2 hWT.2.1
    (cubeMap f₁ f₂ t).hom
  let K' := descentKernel h0E55 h0CR4 hFA hZ f₁ f₂ hY₂ hW K
  intro adj₀ adj'₀
  let adj : PhiQc h4 h5 hFA hC K.property ⊣ PhiQc h4 h5 hFA hC' K'.property :=
    (adj₀.ofNatIsoLeft (phiQcIso h4 h5 hFA hC K.property).symm).ofNatIsoRight
      (swapPhiQcIso h4 h5 hFA hC' K')
  let adj' : PhiTQc h4 h5 hFA hC K.property ⊣ PhiTQc h4 h5 hFA hC' K'.property :=
    (adj'₀.ofNatIsoLeft (phiTQcIso h4 h5 hFA hC K.property).symm).ofNatIsoRight
      (swapPhiTQcIso h4 h5 hFA hC' K')
  obtain ⟨hα, -, -⟩ := isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat h4 h5 hFA hC' K'.property hF
      hA h08IR hTF hTS hIN
    hfl'₂ hfl'₁ ht'qc ht'qs
  have hlam := isIso_mateEquiv_symm_alphaQc h4 h5 hFA hF hA h08IR hTF hTS hIN (setupCube f₁ f₂ t) hC
      hC'
    K.property K'.property hfl'₁ hfl'₂ ht'qc ht'qs adj adj'
  refine ⟨fun E => ?_, fun A => ?_⟩
  · have h₁ := isIso_map_unit_ofNatIso_iff adj₀ (phiQcIso h4 h5 hFA hC K.property).symm
      (swapPhiQcIso h4 h5 hFA hC' K') (pullQcP h4 (pullback.fst f₁ t)) E
    have h₂ := isIso_map_unit_iff_of_mates adj adj' (alphaQc h4 h5 hFA hC' K'.property) hα hlam E
    have h₃ := isIso_unit_ofNatIso_iff adj'₀ (phiTQcIso h4 h5 hFA hC K.property).symm
      (swapPhiTQcIso h4 h5 hFA hC' K') ((pullQcP h4 (pullback.fst f₁ t)).obj E)
    exact h₁.symm.trans (h₂.trans h₃)
  · have h₁ := isIso_map_counit_ofNatIso_iff adj₀ (phiQcIso h4 h5 hFA hC K.property).symm
      (swapPhiQcIso h4 h5 hFA hC' K') (pullQcP h4 (pullback.fst f₂ t)) A
    have h₂ := isIso_map_counit_iff_of_mates adj adj' (alphaQc h4 h5 hFA hC' K'.property) hα hlam
      A
    have h₃ := isIso_counit_ofNatIso_iff adj'₀ (phiTQcIso h4 h5 hFA hC K.property).symm
      (swapPhiTQcIso h4 h5 hFA hC' K') ((pullQcP h4 (pullback.fst f₂ t)).obj A)
    exact h₁.symm.trans (h₂.trans h₃)


set_option maxHeartbeats 1600000 in
-- the adjunctions of Proposition 9.3 and their (co)units are large terms
set_option maxRecDepth 8000 in
set_option synthInstance.maxHeartbeats 400000 in
include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 in
/-- **Descent of full faithfulness on `D_qc`** (GL26, proof of Proposition 10.11 (1)): in Setup 2.20
with `t` quasi-affine and faithfully flat, for `K ∈ D_qc` pseudo-coherent and relatively perfect
over `Y₂`, if `Φ_{L(t')^*K}` is fully faithful (resp. an equivalence) on `D_qc` so is `Φ_K`.
GL26's argument: the unit `η'` (resp. counit `ε'`) of `descentAdj'` is invertible, hence so is
`Lt₁^*(η_E)` (resp. `Lt₂^*(ε_A)`) by `eq_ff_descent`, hence `η_E` (resp. `ε_A`) since `Lt_i^*`
reflects isomorphisms (Lemma 2.14, `lem:faithfully_flat_is_conservative`, `t_i` faithfully flat).
`K` and `L(t')^*K` are quasi-perfect over `Y₂`, `Y₂ ×_{S'} T` by Proposition 6.2 (`h62`), and
`L(t')^*K` is relatively perfect over `Y₂ ×_{S'} T` (`isRelPerfOverSnd_baseChangeKernel`). -/
theorem descent_dqc (hS' : IsNoetherianSpace hZ S') (hT' : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) (htfl : IsFlatHom t) (hts : IsSurjective B S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ t K) →
      FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) ∧
    (IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ t K) →
      IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT'
    (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT'
    (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom hN hZ
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  have := Dqc_isTriangulated h06 Y₁
  have := Dqc_isTriangulated h06 Y₂
  have := Dqc_isTriangulated h06 (pullback f₁ t)
  have := Dqc_isTriangulated h06 (pullback f₂ t)
  have : (Dqc (pullback f₂ t)).IsClosedUnderIsomorphisms :=
    Supported.isClosedUnderIsomorphisms_qcohDerived _
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y₂
  -- `K`, `L(t')^*K` are quasi-perfect over `Y₂`, `Y₂ ×_{S'} T` (Proposition 6.2)
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  have hKm : DminusCoh _ K := Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hW hKq hKpc
  have hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K :=
    (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) K hKm).1.1 h2
  have hKdb : DbCoh _ K := (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) K hKm).2 h2
  have h2T := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht h2
  have hKTm : DminusCoh _ (baseChangeKernel f₁ f₂ t K) :=
    Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hWT (h4 _ K hKq) (h08H4 _ K hKpc)
  have hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (baseChangeKernel f₁ f₂ t K) :=
    (h62 hZ _ hY₂T hWT (isProperHom_snd (isProperHom_snd hf₁)) _ hKTm).1.1 h2T
  have hdesc := eq_ff_descent h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
    h0A8A h4 h5 hFA hIN h073B h073B2 hF hA h08IR hTF hTS h92 hZ f₁ f₂ t hY₁ hY₂ hW hY₁T hY₂T hWT hf₁
    hfl₁ hf₂ hfl₂ ht Kq hqp hKdb h2 hqpT
  let adj := descentAdj h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A
    h4 h5 hFA hIN hZ f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp
  let adj' := descentAdj' h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
    h0A8A h4 h5 hFA hIN hA h08IR hTF h92 hZ f₁ f₂ t hY₂ hW hY₁T hY₂T hWT hf₁ hf₂ hfl₁ ht Kq hKdb h2
    hqpT
  let e := transformDqcIso h4 h5 hFA f₁ f₂
    (Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
    (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) Kq
  let e' := fibreTransformDqcIso h4 h5 hFA f₁ f₂ t
    (Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
    (Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁))) Kq
  have hflt₁ : IsFlatHom (pullback.fst f₁ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t).flip htfl
  have hflt₂ : IsFlatHom (pullback.fst f₂ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t).flip htfl
  have hst₁ : IsSurjective B S hS (pullback.fst f₁ t).hom :=
    isSurjective_of_isPullback B S hS (IsPullback.of_hasPullback f₁ t).flip hts
  have hst₂ : IsSurjective B S hS (pullback.fst f₂ t).hom :=
    isSurjective_of_isPullback B S hS (IsPullback.of_hasPullback f₂ t).flip hts
  -- Lemma 2.14: `Lt_i^*` reflects isomorphisms of `D_qc(Y_i)`
  have hcons₁ : ∀ {E F : (Dqc Y₁).FullSubcategory} (φ : E ⟶ F),
      IsIso ((pullQcP h4 (pullback.fst f₁ t)).map φ) → IsIso φ := fun {E F} φ h => by
    have h₃ : IsIso ((pull (pullback.fst f₁ t)).map φ.hom) :=
      @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₁ t)).ι _ h
    have : IsIso ((Dqc Y₁).ι.map φ) :=
        Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective hex hsupp hempty h06
      (pullback.fst f₁ t) hflt₁ hst₁ φ.hom E.property F.property h₃
    exact isIso_of_reflects_iso _ (Dqc Y₁).ι
  have hcons₂ : ∀ {E F : (Dqc Y₂).FullSubcategory} (φ : E ⟶ F),
      IsIso ((pullQcP h4 (pullback.fst f₂ t)).map φ) → IsIso φ := fun {E F} φ h => by
    have h₃ : IsIso ((pull (pullback.fst f₂ t)).map φ.hom) :=
      @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₂ t)).ι _ h
    have : IsIso ((Dqc Y₂).ι.map φ) :=
        Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective hex hsupp hempty h06
      (pullback.fst f₂ t) hflt₂ hst₂ φ.hom E.property F.property h₃
    exact isIso_of_reflects_iso _ (Dqc Y₂).ι
  -- `eq:ff_descent1`: `η'` invertible ⇒ `η` invertible
  have hunit : IsIso adj'.unit → IsIso adj.unit := fun _ =>
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun E =>
      hcons₁ _ ((hdesc.1 E).2 (NatIso.isIso_app_of_isIso adj'.unit _))
  refine ⟨fun hff => ?_, fun heq => ?_⟩
  · obtain ⟨_, _⟩ := (fullyFaithfulOn_iff_of_forall (fun X => X.property)
      (fun Y => Y.property)).1 ((fullyFaithfulOn_iff_of_iso e' le_rfl).1 hff)
    have := hunit adj'.unit_isIso_of_L_fully_faithful
    exact (fullyFaithfulOn_iff_of_iso e le_rfl).2
      ((fullyFaithfulOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).2
        ⟨adj.fullyFaithfulLOfIsIsoUnit.full, adj.fullyFaithfulLOfIsIsoUnit.faithful⟩)
  · have := (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).1
      ((isEquivalenceOn_iff_of_iso e' le_rfl le_rfl).1 heq)
    have := hunit adj'.unit_isIso_of_L_fully_faithful
    -- `eq:ff_descent2`: `ε'` invertible ⇒ `ε` invertible
    have : IsIso adj.counit := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun A =>
      hcons₂ _ ((hdesc.2 A).2 (adj'.isIso_counit_app_of_iso (Functor.objObjPreimageIso _ _).symm))
    exact (isEquivalenceOn_iff_of_iso e le_rfl le_rfl).2
      ((isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).2
        adj.toEquivalence.isEquivalence_functor)


set_option synthInstance.maxHeartbeats 400000 in
-- instances on the triangulated subcategories `D_qc` of the fibre products
include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp in
/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`), both cases: the fully faithful
case, and the equivalence case from Corollary 9.4.  Proof: Lemma 10.9 over `T` for `L(t')^*K`
(`D^b_coh` ⇒ `D_qc`, which needs no Corollary 9.4), the descent on `D_qc` (`descent_dqc`), and
Lemma 10.9 over `S'` (`D_qc` ⇒ `D^b_coh`; for equivalences this is where Corollary 9.4 enters).
`L(t')^*K` is pseudo-coherent (Stacks 08H4) and relatively perfect over each `Y_i ×_{S'} T`
(`isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`). -/
theorem descent_dbCoh_quasiAffine_faithfullyFlat_core (hS' : IsNoetherianSpace hZ S') (hT' :
    IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) (htfl : IsFlatHom t) (hts : IsSurjective B S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) →
      FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) ∧
    (BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS →
      IsEquivalenceOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) →
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT' (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT' (isProperHom_snd hf₂)
  have hbase := tfae_fFOrEquivOn_dqc_dbCoh_perf_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4
      h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ f₁ f₂ hS' hY₁ hY₂ hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
  have hfl₁T : IsFlatHom (pullback.snd f₁ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t) hfl₁
  have hfl₂T : IsFlatHom (pullback.snd f₂ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t) hfl₂
  have h1T := isRelPerfOverFst_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ t hS' hT' hf₁ hf₂ hfl₂ ht h1
  have h2T := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht h2
  have hTl := tfae_fFOrEquivOn_dqc_dbCoh_perf_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4
      h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ (pullback.snd f₁ t) (pullback.snd f₂ t) hT' hY₁T hY₂T
    (isProperHom_snd hf₁) hfl₁T (isProperHom_snd hf₂) hfl₂T (h4 _ K hKq) (h08H4 _ K hKpc) h1T h2T
  have hdesc := descent_dqc h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
    h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp
    h08H4 h62 h44 h92 hZ f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts hKq hKpc h2
  exact ⟨fun h => (hbase.1.out 1 2).1 (hdesc.1 ((hTl.1.out 1 2).2 h)),
    fun h94 h => ((hbase.2.2 h94).out 1 2).1 (hdesc.2 (hTl.2.1 h))⟩

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp in
/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`), **fully faithful case**: in
Setup 2.20 with `t` quasi-affine and faithfully flat, for `K ∈ D_qc` pseudo-coherent and
relatively perfect over each `Y_i`, if `Φ_{L(t')^*K}` is fully faithful on `D^b_coh` then so is
`Φ_K`.  From tagged AxiomMath inputs and the premises `h312` (Proposition 3.12 (3) ⇒ (1)), `h44`
(Lemma 4.4), `h62` (Proposition 6.2) and `h92` (Lemma 9.2). -/
theorem descent_dbCoh_quasiAffine_faithfullyFlat_fullyFaithful (hS' : IsNoetherianSpace hZ S')
    (hT' : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (ht : IsQuasiAffineHom t) (htfl : IsFlatHom t)
    (hts : IsSurjective B S hS t.hom) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K)
    (hKpc : IsPseudoCoherent _ K) (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (h : FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K)) :
    FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) :=
  (descent_dbCoh_quasiAffine_faithfullyFlat_core h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4
      hassoc hbraid hT
      h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp
      h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt
      hLEt hpp hZ f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts hKq hKpc h1 h2).1 h

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h312
  h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp in
/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`), as stated, **conditional on
Corollary 9.4** (used only for "an equivalence"); the fully faithful case is
`descent_dbCoh_quasiAffine_faithfullyFlat_fullyFaithful`. -/
theorem descent_dbCoh_quasiAffine_faithfullyFlat_of_rightAdjoint_dbCoh
    (h94 : BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS) :
        DescentDbCohQuasiAffineFaithfullyFlatStatement B S hS :=
  fun hZ _ _ _ _ f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts _ hKq hKpc h1 h2 equiv h => by
    have hc := descent_dbCoh_quasiAffine_faithfullyFlat_core h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq
        h0E55 h0CR4 hassoc
      hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty
      h08IKp h08H4 h62 h44 h92 h312 h08IK h08HP hqcs hiso hle hpt h08GK hps hft hO hLE
      hGE hGEt hLEt hpp hZ f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts hKq hKpc h1 h2
    cases equiv
    · exact hc.1 h
    · exact hc.2 h94 h

end Descent

end RelativeFM.Spaces.DescentAscent
