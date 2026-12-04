/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BaseChangeAdjoints.Proposition93
import Spaces.Dbcoh.Lemma614
import Spaces.InternalHom.TensorHom

/-!
# GL26 Propositions 9.3, 9.6 and Lemma 9.5: adjoint kernels and their base change

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9:
**Proposition 9.3** (`prop:right_adjoint_pullback`), **Lemma 9.5** (`lem:left_adjoint`) and
**Proposition 9.6** (`prop:left_adjoint_pullback`), with GL26's hypotheses.  Let `f_i : Y_i ⟶ S'`
be proper flat morphisms of Noetherian algebraic spaces, `p_i : Y₁ ×_{S'} Y₂ ⟶ Y_i` the
projections, and, in Setup 2.20 (`setup:fm_cube_pullback`), `t : T ⟶ S'` a morphism of Noetherian
algebraic spaces, `t' = cubeMap f₁ f₂ t` and `K_T = L(t')^*K`.

## What is proved

* `rightAdjointKernel`: `K^r := 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` (`eq:right_adj_kernel`);
  `leftAdjointKernel`: `K^ℓ := 𝐑𝓗om(K, p₁^!𝒪_{Y₁})` (`eq:left_adj_kernel`).
* `exists_adjunction_rightAdjointKernel` (`RightAdjointStatement`), **Proposition 9.3 (1)**: for
  `K` pseudo-coherent and relatively perfect over `Y₂`, `Φ_K ⊣ Φ_{K^r}` on `D_qc` and `K^r` is
  bounded pseudo-coherent (`D^b_coh`).
* `rightAdjointKernel_baseChange` (`RightAdjointKernelBaseChangeStatement`), **Proposition 9.3
  (2)**: for `t` quasi-affine, `(K^r)_T ≅ (K_T)^r`, this complex is in `D^b_coh`, and
  `Φ_{K_T} ⊣ Φ_{K_T^r}` on `D_qc`.
* `exists_adjunction_leftAdjointKernel` (`LeftAdjointStatement`), **Lemma 9.5**: for `K`
  pseudo-coherent and relatively perfect over `Y₁`, `Φ_{K^ℓ} ⊣ Φ_K` on `D_qc` and `K^ℓ` is in
  `D^b_coh`.
* `leftAdjointKernel_baseChange` (`LeftAdjointKernelBaseChangeStatement`), **Proposition 9.6**:
  for `t` quasi-affine, `(K^ℓ)_T ≅ (K_T)^ℓ`, this complex is in `D^b_coh`, and
  `Φ_{K_T^ℓ} ⊣ Φ_{K_T}` on `D_qc`.
* `nonempty_adjunction_of_isos`: an adjunction transfers to functors isomorphic to its functors
  after the inclusions.

## Proof (GL26's)

* 9.3 (1): `K` is `p₂`-quasi-perfect (Proposition 6.2), so Proposition 5.12 at `G = 𝒪` gives
  `𝐑𝓗om(K, p₂^×A) ≅ K^r ⊗^L L(p₂)^*A`, and `Φ_K ⊣ R(p₁)_*𝐑𝓗om(K, p₂^×(-))`
  (`transformAdjOfIso`); `K^r ∈ D^b_coh` by Lemmas 5.15 and 5.3
  (`dbCoh_qcHom_upperTimes_structure`).
* 9.5: `K` is `p₁`-quasi-perfect (Proposition 6.2) and Theorem 5.18 gives the adjunction
  (`transformLeftAdj`); `K^ℓ ∈ D^b_coh` as above.
* 9.3 (2), 9.6: the isomorphism of kernels is Lemma 9.2 on the face `(t', q₂, p₂, t₂)` (resp.
  `(t', q₁, p₁, t₁)`) of the cube, `θ_□` being invertible by flat base change (Stacks 08IR); `K_T`
  is pseudo-coherent (Stacks 08H4) and relatively perfect over `Y₂ ×_{S'} T` (resp.
  `Y₁ ×_{S'} T`) by Theorem 6.16, so 9.3 (1) (resp. 9.5) applies to `K_T` over `T`.

## Rendering

`p^×` (the right adjoint of `R p_*`, Stacks 0E55) stands for GL26's `p^!`: they are isomorphic for
the proper `p` (Lemma 2.22).  `𝐑𝓗om` is `qcHom adjZ` for any coherator `adjZ` (Lemma 2.11); the
statements quantify over the coherators.  "`Φ_K ⊣ Φ_{K^r}` on `D_qc`" is: for every pair of
functors on `D_qc` lifting the two integral transforms, there is an adjunction between them.
`Φ_{K^r}` is the integral transform `A ↦ R(p₁)_*(L(p₂)^*A ⊗^L K^r)` (`spanTransform p₂ p₁`).
"Bounded pseudo-coherent" is `D^b_coh` (on a Noetherian space).  `Y₁`, `Y₂`, `T` Noetherian
follow from `S'`, `T` Noetherian and `f_i` proper.

## Inputs

Tagged AxiomMath inputs, and the premises `RelativeDualBaseChangeStatement` (Lemma 9.2, proved in
`SpacesVerified` as `isIso_relativeDualBaseChange_unconditional`),
`Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement` (Proposition 6.2),
`RelPerfect.QuasiAffinePushReflectsBoundedStatement` (Lemma 4.4),
`Reflexive.UpperShriekPreservesDplusCohStatement` (Lemma 5.15) and
`Reflexive.IsPseudoCoherentSheafHomObjUpperTimesStatement` (Lemma 5.3 (3)), all proved in
`SpacesVerified`.

## Non-vacuity

The hypotheses hold over an affine, locally Noetherian base with `S' = T = Y₁ = Y₂` the base space,
`t = f₁ = f₂ = 𝟙` and `K = 0` (`Statements.setup_hypotheses_satisfiable`); the functors `F`, `G`
exist (`transform`, and its analogue for the reverse span, lift the integral transforms to `D_qc`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The object of `Sp` (quasi-compact quasi-separated algebraic spaces) underlying a Noetherian
algebraic space. -/
abbrev spOfNoetherian {hZ : B.Contains (⊤_ Scheme.{u})} {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace hZ X) : Mates.Sp B S hS hZ :=
  ⟨X, hX.1, hX.2.1⟩

/-! ### The adjoint kernels and the statements -/

/-- **The right-adjoint kernel** `K^r := 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` of GL26 Proposition 9.3 (1)
(`eq:right_adj_kernel`), for `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, `p₂ = pullback.snd f₁ f₂`, `p₂^× ≅ p₂^!`
(Lemma 2.22) and `𝐑𝓗om` computed with the coherator `adjZ` (Lemma 2.11). -/
abbrev rightAdjointKernel (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS)
    {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom adjZ K).obj ((upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp).obj
    (QuasiPerfectRest.structureQcObj Y₂))

/-- **The left-adjoint kernel** `K^ℓ := 𝐑𝓗om(K, p₁^!𝒪_{Y₁})` of GL26 Lemma 9.5
(`eq:left_adj_kernel`), for `p₁ = pullback.fst f₁ f₂` (as for `rightAdjointKernel`). -/
abbrev leftAdjointKernel (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS)
    {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hp : IsQcqsHom hZ (pullback.fst f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom adjZ K).obj ((upperTimes h08FA h0E55 (pullback.fst f₁ f₂) hp).obj
    (QuasiPerfectRest.structureQcObj Y₁))

/-- An adjunction `F₀ ⊣ G₀` between full subcategories transfers to any `F`, `G` that agree with
`F₀`, `G₀` after the (fully faithful) inclusions. -/
theorem nonempty_adjunction_of_isos {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] {ι₁ : C₁ ⥤ D₁} {ι₂ : C₂ ⥤ D₂} (h₁ : ι₁.FullyFaithful)
    (h₂ : ι₂.FullyFaithful) {F F₀ : C₁ ⥤ C₂} {G G₀ : C₂ ⥤ C₁} (adj₀ : F₀ ⊣ G₀)
    (eF : F ⋙ ι₂ ≅ F₀ ⋙ ι₂) (eG : G ⋙ ι₁ ≅ G₀ ⋙ ι₁) : Nonempty (F ⊣ G) :=
  ⟨(adj₀.ofNatIsoLeft ((h₂.whiskeringRight _).preimageIso eF).symm).ofNatIsoRight
    ((h₁.whiskeringRight _).preimageIso eG).symm⟩

/-- **Proposition 9.3 (1)** (`prop:right_adjoint_pullback1`).  Let `f_i : Y_i ⟶ S'` be proper flat
morphisms with `S'` Noetherian, and `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively
perfect over `Y₂`.  Then `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)` has the right adjoint
`Φ_{K^r} : D_qc(Y₂) ⥤ D_qc(Y₁)` (for all functors `F`, `G` on `D_qc` lifting `Φ_K` and `Φ_{K^r}`,
`F ⊣ G`), and `K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` is bounded pseudo-coherent. -/
def RightAdjointStatement (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' → IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : (Dqc (pullback f₁ f₂)).FullSubcategory, IsPseudoCoherent _ K.obj →
      IsRelPerfOverSnd f₁ f₂ K.obj →
      ∀ (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
        {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
        (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q),
        (∀ (F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)
          (G : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory),
          (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ transformOver f₁ f₂ K.obj) →
          (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
            (rightAdjointKernel h08FA h0E55 f₁ f₂ hp adjZ K).obj) →
          Nonempty (F ⊣ G)) ∧
        DbCoh _ (rightAdjointKernel h08FA h0E55 f₁ f₂ hp adjZ K).obj

/-- **Proposition 9.3 (2)** (`prop:right_adjoint_pullback2`).  In Setup 2.20 with `S'`, `T`
Noetherian, `t : T ⟶ S'` quasi-affine and `f_i` proper and flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be
pseudo-coherent and relatively perfect over `Y₂`, and `K_T = L(t')^*K`.  Then
`(K^r)_T ≅ (K_T)^r`, this complex is bounded pseudo-coherent, and `Φ_{K_T} ⊣ Φ_{K_T^r}` on
`D_qc` (`Φ_{K_T}` is `fibreTransform f₁ f₂ t K`). -/
def RightAdjointKernelBaseChangeStatement (h08F4 : Tag08F4Input B S hS)
    (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (t : T ⟶ S'),
    IsNoetherianSpace hZ S' → IsNoetherianSpace hZ T → IsQuasiAffineHom t →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : (Dqc (pullback f₁ f₂)).FullSubcategory, IsPseudoCoherent _ K.obj →
      IsRelPerfOverSnd f₁ f₂ K.obj →
      ∀ (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
        {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
        (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
        (hpT : IsQcqsHom hZ (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)))
        {QT : D B S hS (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
          (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
        (adjZT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT),
        Nonempty ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj
            (rightAdjointKernel h08FA h0E55 f₁ f₂ hp adjZ K) ≅
          rightAdjointKernel h08FA h0E55 (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
            ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj K)) ∧
        DbCoh _ (rightAdjointKernel h08FA h0E55 (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
          ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj K)).obj ∧
        ∀ (F : (Dqc (pullback f₁ t)).FullSubcategory ⥤ (Dqc (pullback f₂ t)).FullSubcategory)
          (G : (Dqc (pullback f₂ t)).FullSubcategory ⥤ (Dqc (pullback f₁ t)).FullSubcategory),
          (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ fibreTransform f₁ f₂ t K.obj) →
          (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙
            spanTransform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
              (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
              (rightAdjointKernel h08FA h0E55 (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
                ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj K)).obj) →
          Nonempty (F ⊣ G)

/-- **Lemma 9.5** (`lem:left_adjoint`).  Let `f_i : Y_i ⟶ S'` be proper flat morphisms with `S'`
Noetherian, and `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over `Y₁`.  Then
`Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)` has the left adjoint `Φ_{K^ℓ} : D_qc(Y₂) ⥤ D_qc(Y₁)` (for all
functors `F`, `G` on `D_qc` lifting `Φ_{K^ℓ}` and `Φ_K`, `F ⊣ G`), and
`K^ℓ = 𝐑𝓗om(K, p₁^!𝒪_{Y₁})` is bounded pseudo-coherent. -/
def LeftAdjointStatement (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' → IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : (Dqc (pullback f₁ f₂)).FullSubcategory, IsPseudoCoherent _ K.obj →
      IsRelPerfOverFst f₁ f₂ K.obj →
      ∀ (hp : IsQcqsHom hZ (pullback.fst f₁ f₂))
        {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
        (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q),
        (∀ (F : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory)
          (G : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory),
          (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
            (leftAdjointKernel h08FA h0E55 f₁ f₂ hp adjZ K).obj) →
          (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ transformOver f₁ f₂ K.obj) →
          Nonempty (F ⊣ G)) ∧
        DbCoh _ (leftAdjointKernel h08FA h0E55 f₁ f₂ hp adjZ K).obj

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`).  In Setup 2.20 with `S'`, `T`
Noetherian, `t : T ⟶ S'` quasi-affine and `f_i` proper and flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be
pseudo-coherent and relatively perfect over `Y₁`, and `K_T = L(t')^*K`.  Then
`(K^ℓ)_T ≅ (K_T)^ℓ`, this complex is bounded pseudo-coherent, and `Φ_{K_T^ℓ} ⊣ Φ_{K_T}` on
`D_qc`. -/
def LeftAdjointKernelBaseChangeStatement (h08F4 : Tag08F4Input B S hS)
    (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (t : T ⟶ S'),
    IsNoetherianSpace hZ S' → IsNoetherianSpace hZ T → IsQuasiAffineHom t →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : (Dqc (pullback f₁ f₂)).FullSubcategory, IsPseudoCoherent _ K.obj →
      IsRelPerfOverFst f₁ f₂ K.obj →
      ∀ (hp : IsQcqsHom hZ (pullback.fst f₁ f₂))
        {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
        (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
        (hpT : IsQcqsHom hZ (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)))
        {QT : D B S hS (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
          (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
        (adjZT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT),
        Nonempty ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj
            (leftAdjointKernel h08FA h0E55 f₁ f₂ hp adjZ K) ≅
          leftAdjointKernel h08FA h0E55 (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
            ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj K)) ∧
        DbCoh _ (leftAdjointKernel h08FA h0E55 (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
          ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj K)).obj ∧
        ∀ (F : (Dqc (pullback f₂ t)).FullSubcategory ⥤ (Dqc (pullback f₁ t)).FullSubcategory)
          (G : (Dqc (pullback f₁ t)).FullSubcategory ⥤ (Dqc (pullback f₂ t)).FullSubcategory),
          (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙
            spanTransform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
              (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
              (leftAdjointKernel h08FA h0E55 (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
                ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj K)).obj) →
          (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ fibreTransform f₁ f₂ t K.obj) →
          Nonempty (F ⊣ G)

variable (hassoc : Mates.PullTensorAssocInput B S hS)
  (hbraid : Mates.PullTensorBraidingInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hT : Mates.TensorHomDiagonalPerfectInput B S hS)
  (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (h08FA : Tag08FAInput B S hS) (h08F4 : Tag08F4Input B S hS)
  (h0E55 : Tag0E55Input B S hS) (h08F5 : Tag08F5Input B S hS) (h0A8A : Tag0A8AInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (h08IR : Mates.Tag08IRInput B S hS)
  (hA : BaseChange.CompIsoAgreeInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (htor : Mates.TorIndependentOfFlatInput B S hS) (hsymm : Mates.TorIndependentSymmInput B S hS)
  (hN : ProperNoetherianInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hcoi : LP26.CoherentOfIsoInput B S hS) (hcoz : LP26.CoherentOfIsZeroInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (htr : QuasiPerfect.QcohTruncLEInput B S hS)
  (h09MB : LP26.Tag09MBInput B S hS) (hbd : LP26.PerfectBoundedAboveInput B S hS)
  (h0GFH : QuasiPerfect.Tag0GFHInput B S hS) (h0GFI : QuasiPerfect.Tag0GFIInput B S hS)
  (h04NX : Duality.Tag04NXInput B S hS) (hcounit : LP26.OpenImmersionCounitInput B S hS)
  (hres : LP26.EtaleRestrictionSupportInput B S hS) (hEDS : LP26.EDSOfComplSubsetInput B S hS)
  (h08GGu : LP26.Tag08GGUnitInput B S hS) (hdisj : LP26.PullbackDisjointInput B S hS)
  (h0AFJ : LP26.Tag0AFJInput B S hS) (h09JB : QuasiPerfect.Tag09JBInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h0GFD : Supported.Tag0GFDInput B S hS)
  (h92 : RelativeDualBaseChangeStatement h08F4 h08FA h0E55)
  (h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h44 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
    RelPerfect.QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (h515 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
    Reflexive.UpperShriekPreservesDplusCohStatement hZ h08FA h08F4 h0E55 hsrc)
  (h53 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
    Reflexive.IsPseudoCoherentSheafHomObjUpperTimesStatement hZ h08FA h0E55 hO)

set_option maxHeartbeats 1000000 in
-- the statements unfold to large terms; their elaboration needs more heartbeats
include hassoc hbraid h08IN hT h06 h08F3 h0AEC h0AED h0CR4 h0A8A hPq h09M8 hsuppT h08FAb
  h08F4 h08F5 hsrc hN h08IKp hcoi hcoz hO htr h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hEDS
  h08GGu hdisj h0AFJ h62 h515 h53 in
/-- **Proposition 9.3 (1)** (`prop:right_adjoint_pullback1`), `RightAdjointStatement`: GL26's
proof (module docstring). -/
theorem exists_adjunction_rightAdjointKernel : RightAdjointStatement h08FA h0E55 := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hf₁ _ hf₂ _ K hKpc hKrp hp Q adjZ
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hp₁ := isQcqsHom_fst hZ f₁ f₂ hY₁ hW hf₂
  -- `K` is `p₂`-quasi-perfect (Proposition 6.2)
  have hKq : IsQuasiPerfect (pullback.snd f₁ f₂) K.obj :=
    (h62 hZ (pullback.snd f₁ f₂) hY₂ hW (isProperHom_snd hf₁) K.obj
      (dminusCoh_of_isPseudoCoherent h08IKp hZ hW K.property hKpc)).1.1 hKrp
  let adjY₂ := coheratorAdj h0CR4 hZ Y₂ hY₂.1 hY₂.2.1
  refine ⟨fun F G eF eG => ?_, dbCoh_qcHom_upperTimes_structure h08FA h08F4 h0E55 hsrc
      h08IKp h62 hcoi hcoz hO h08F5 h0A8A h08FAb htr hPq h09M8 h09MB hbd h0GFH h0GFI h04NX h073B
      hcounit hres hsuppT hEDS h08GGu hdisj h0AFJ h515 h53 (pullback.snd f₁ f₂) hY₂ hW
      (isProperHom_snd hf₁) hp adjZ K hKpc hKrp⟩
  -- Proposition 5.12 at `G = 𝒪`
  have h512 : ∀ A : (Dqc Y₂).FullSubcategory, IsIso (QuasiPerfectRest.tensorComparisonQc hassoc
      hbraid h08F4 h08F5 h08FA h08IN (pullback.snd f₁ f₂) h0E55 hp adjZ K
      (QuasiPerfectRest.structureQcObj Y₂) A) := fun A => by
    have := QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect (hassoc := hassoc)
        (hbraid := hbraid)
      (h08F4 := h08F4) (h08F5 := h08F5) (h08FA := h08FA) (h0E55 := h0E55) (h08IN := h08IN)
      (hT := hT) (h0A8A := h0A8A) (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8)
      (hsuppT := hsuppT) (h0AEC := h0AEC) (h0AED := h0AED) (hPq := hPq) (pullback.snd f₁ f₂) hp
      hY₂.1 adjZ adjY₂ K hKq (QuasiPerfectRest.structureQcObj Y₂)
    exact NatIso.isIso_app_of_isIso (QuasiPerfectRest.tensorComparisonQcNatTrans hassoc hbraid
      h08F4 h08F5 h08FA h08IN (pullback.snd f₁ f₂) h0E55 hp adjZ K
      (QuasiPerfectRest.structureQcObj Y₂)) A
  let adj₀ := transformAdjOfIso hassoc hbraid h08F4 h08F5 h08FA h08IN h0E55 (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) (hp₂ := hp) adjZ K hp₁.qc hp₁.qs h512 _ (Iso.refl _)
  -- identify `F`, `G` with the functors of `adj₀`; `Φ_{K^r}` up to the symmetry of `⊗^L`
  exact nonempty_adjunction_of_isos (Dqc _).fullyFaithfulι (Dqc _).fullyFaithfulι adj₀ eF
    (eG ≪≫ Functor.isoWhiskerLeft ((Dqc _).ι ⋙ pull (pullback.snd f₁ f₂))
      (Functor.isoWhiskerRight ((tensorBraiding _).app _).symm (push (pullback.fst f₁ f₂))))

set_option maxHeartbeats 1000000 in
-- the statements unfold to large terms; their elaboration needs more heartbeats
include hassoc hbraid h08IN hT h06 h08F3 h0AEC h0AED h0CR4 h0A8A hPq h09M8 hsuppT h08FAb
  h08F4 h08F5 hsrc hN h08IKp hcoi hcoz hO htr h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hEDS
  h08GGu hdisj h0AFJ h09JB hGEt hpt h0GFD h62 h515 h53 in
/-- **Lemma 9.5** (`lem:left_adjoint`), `LeftAdjointStatement`: GL26's proof (module
docstring). -/
theorem exists_adjunction_leftAdjointKernel : LeftAdjointStatement h08FA h0E55 := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hf₁ _ hf₂ _ K hKpc hKrp hp Q adjZ
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  have hp₂ := isQcqsHom_snd hZ f₁ f₂ hY₂ hW hf₁
  -- `K` is `p₁`-quasi-perfect (Proposition 6.2)
  have hKq : IsQuasiPerfect (pullback.fst f₁ f₂) K.obj :=
    (h62 hZ (pullback.fst f₁ f₂) hY₁ hW (isProperHom_fst hf₂) K.obj
      (dminusCoh_of_isPseudoCoherent h08IKp hZ hW K.property hKpc)).1.1 hKrp
  refine ⟨fun F G eF eG => ?_, dbCoh_qcHom_upperTimes_structure h08FA h08F4 h0E55 hsrc
      h08IKp h62 hcoi hcoz hO h08F5 h0A8A h08FAb htr hPq h09M8 h09MB hbd h0GFH h0GFI h04NX h073B
      hcounit hres hsuppT hEDS h08GGu hdisj h0AFJ h515 h53 (pullback.fst f₁ f₂) hY₁ hW
      (isProperHom_fst hf₂) hp adjZ K hKpc hKrp⟩
  let adj₀ := transformLeftAdj (hassoc := hassoc) (hbraid := hbraid) (h08F4 := h08F4) (h08F5 :=
      h08F5)
    (h08FA := h08FA) (h08IN := h08IN) (h0E55 := h0E55) (h0CR4 := h0CR4) (h0A8A := h0A8A)
    (h08FAb := h08FAb) (htr := htr) (hPq := hPq) (h09JB := h09JB) (hGEt := hGEt) (hpt := hpt)
    (hT := hT) (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8) (hsuppT := hsuppT) (h0AEC := h0AEC)
    (h0AED := h0AED) (h0GFD := h0GFD) (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) adjZ K hp hY₁.1
    hp₂.qc hp₂.qs hKq hKpc
  -- identify `F`, `G` with the functors of `adj₀`; `Φ_K` up to the symmetry of `⊗^L`
  exact nonempty_adjunction_of_isos (Dqc _).fullyFaithfulι (Dqc _).fullyFaithfulι adj₀ eF
    (eG ≪≫ Functor.isoWhiskerLeft ((Dqc _).ι ⋙ pull (pullback.fst f₁ f₂))
      (Functor.isoWhiskerRight ((tensorBraiding _).app _).symm (push (pullback.snd f₁ f₂))))

set_option maxHeartbeats 1000000 in
-- the statements unfold to large terms; their elaboration needs more heartbeats
include hassoc hbraid h08IN hT h06 h08F3 h0AEC h0AED h0CR4 h0A8A hPq h09M8 hsuppT h08FAb
  h08F4 h08F5 hsrc hN h08IKp hcoi hcoz hO htr h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hEDS
  h08GGu hdisj h0AFJ h62 h515 h53
  h08IR hA h073B2 htor hsymm h08H4 h44 h92 in
/-- **Proposition 9.3 (2)** (`prop:right_adjoint_pullback2`),
`RightAdjointKernelBaseChangeStatement`: Lemma 9.2 on the face `(t', q₂, p₂, t₂)` of the cube
for the isomorphism, and Proposition 9.3 (1) for `K_T` over `T` (module docstring). -/
theorem rightAdjointKernel_baseChange :
    RightAdjointKernelBaseChangeStatement h08F4 h08FA h0E55 := by
  intro hZ S' T Y₁ Y₂ f₁ f₂ t hS' hTN ht hf₁ hfl₁ hf₂ hfl₂ K hKpc hKrp hp Q adjZ hpT QT adjZT
  -- the spaces of the cube are Noetherian
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hU₂ := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hTN (isProperHom_snd hf₂)
  have hq₂ : IsProperHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
    isProperHom_snd (isProperHom_snd hf₁)
  have hY' := isNoetherianSpace_of_isProperHom hN hZ _ hU₂ hq₂
  -- the face `(t', q₂, p₂, t₂)` in `Sp`
  let f : spOfNoetherian hW ⟶ spOfNoetherian hY₂ := ObjectProperty.homMk (pullback.snd f₁ f₂)
  let g : spOfNoetherian hU₂ ⟶ spOfNoetherian hY₂ := ObjectProperty.homMk (pullback.fst f₂ t)
  let f' : spOfNoetherian hY' ⟶ spOfNoetherian hU₂ :=
    ObjectProperty.homMk (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
  let g' : spOfNoetherian hY' ⟶ spOfNoetherian hW := ObjectProperty.homMk (cubeMap f₁ f₂ t)
  have sq : IsPullback g'.hom f'.hom f.hom g.hom := isPullback_cubeMap_snd f₁ f₂ t
  have hfl : IsFlatHom (pullback.snd f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁
  have hg : IsQuasiAffineHom (pullback.fst f₂ t) :=
    IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht
  -- `θ_□` is invertible: flat base change (Stacks 08IR)
  have hθ : IsIso ((Mates.dqcPullPushData hZ h08F4 h08FA).theta (Mates.commSq_of_isPullback sq)) :=
    Mates.isIso_theta_of_torIndep h08F4 h08FA h08IR hA sq (htor f.hom g.hom hfl)
  -- `K ∈ D^b_coh`: pseudo-coherent and relatively perfect (Proposition 6.2)
  have hK : DbCoh _ K.obj := (h62 hZ (pullback.snd f₁ f₂) hY₂ hW (isProperHom_snd hf₁) K.obj
    (dminusCoh_of_isPseudoCoherent h08IKp hZ hW K.property hKpc)).2 hKrp
  -- `K_T` is relatively perfect over `Y₂ ×_{S'} T` (Theorem 6.16) and pseudo-coherent (08H4)
  have hKt : IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
      (baseChangeKernel f₁ f₂ t K.obj) :=
    isRelPerfOverSnd_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B h073B2 hsrc
      (h44 hZ) htor hsymm hN f₁ f₂ t hS' hTN hf₁ hfl₁ hf₂ ht hKrp
  have hKtpc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ t K.obj) := h08H4 _ K.obj hKpc
  have h1 := exists_adjunction_rightAdjointKernel (hassoc := hassoc) (hbraid := hbraid)
    (h08IN := h08IN) (hT := hT) (h06 := h06) (h08F3 := h08F3) (h0AEC := h0AEC) (h0AED := h0AED)
    (h0CR4 := h0CR4) (h08FA := h08FA) (h08F4 := h08F4) (h0E55 := h0E55) (h08F5 := h08F5)
    (h0A8A := h0A8A) (hPq := hPq) (h09M8 := h09M8) (hsuppT := hsuppT) (h08FAb := h08FAb)
    (h073B := h073B) (hsrc := hsrc) (hN := hN) (h08IKp := h08IKp) (hcoi := hcoi) (hcoz := hcoz)
    (hO := hO) (htr := htr) (h09MB := h09MB) (hbd := hbd) (h0GFH := h0GFH) (h0GFI := h0GFI)
    (h04NX := h04NX) (hcounit := hcounit) (hres := hres) (hEDS := hEDS) (h08GGu := h08GGu)
    (hdisj := hdisj) (h0AFJ := h0AFJ) (h62 := h62) (h515 := h515) (h53 := h53) hZ
    (pullback.snd f₁ t) (pullback.snd f₂ t) hTN (isProperHom_snd hf₁)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t) hfl₁) (isProperHom_snd hf₂)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t) hfl₂)
    ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj K) hKtpc hKt hpT adjZT
  -- `(K^r)_T ≅ (K_T)^r`: Lemma 9.2
  have h92K := h92 hZ sq hY₂ hW hU₂ hY' (isProperHom_snd hf₁) hfl hg hθ adjZ adjZT K hK hKrp
  exact ⟨⟨@asIso _ _ _ _ _ h92K⟩, h1.2, h1.1⟩

set_option maxHeartbeats 1000000 in
-- the statements unfold to large terms; their elaboration needs more heartbeats
include hassoc hbraid h08IN hT h06 h08F3 h0AEC h0AED h0CR4 h0A8A hPq h09M8 hsuppT h08FAb
  h08F4 h08F5 hsrc hN h08IKp hcoi hcoz hO htr h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hEDS
  h08GGu hdisj h0AFJ h09JB hGEt hpt h0GFD h62 h515 h53
  h08IR hA h073B2 htor hsymm h08H4 h44 h92 in
/-- **Proposition 9.6** (`prop:left_adjoint_pullback`), `LeftAdjointKernelBaseChangeStatement`:
Lemma 9.2 on the face `(t', q₁, p₁, t₁)` of the cube for the isomorphism, and Lemma 9.5 for `K_T`
over `T` (module docstring). -/
theorem leftAdjointKernel_baseChange :
    LeftAdjointKernelBaseChangeStatement h08F4 h08FA h0E55 := by
  intro hZ S' T Y₁ Y₂ f₁ f₂ t hS' hTN ht hf₁ hfl₁ hf₂ hfl₂ K hKpc hKrp hp Q adjZ hpT QT adjZT
  -- the spaces of the cube are Noetherian
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  have hU₁ := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hTN (isProperHom_snd hf₁)
  have hq₁ : IsProperHom (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
    isProperHom_fst (isProperHom_snd hf₂)
  have hY' := isNoetherianSpace_of_isProperHom hN hZ _ hU₁ hq₁
  -- the face `(t', q₁, p₁, t₁)` in `Sp`
  let f : spOfNoetherian hW ⟶ spOfNoetherian hY₁ := ObjectProperty.homMk (pullback.fst f₁ f₂)
  let g : spOfNoetherian hU₁ ⟶ spOfNoetherian hY₁ := ObjectProperty.homMk (pullback.fst f₁ t)
  let f' : spOfNoetherian hY' ⟶ spOfNoetherian hU₁ :=
    ObjectProperty.homMk (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
  let g' : spOfNoetherian hY' ⟶ spOfNoetherian hW := ObjectProperty.homMk (cubeMap f₁ f₂ t)
  have sq : IsPullback g'.hom f'.hom f.hom g.hom := isPullback_cubeMap_fst f₁ f₂ t
  have hfl : IsFlatHom (pullback.fst f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂
  have hg : IsQuasiAffineHom (pullback.fst f₁ t) :=
    IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₁ t).flip) ht
  -- `θ_□` is invertible: flat base change (Stacks 08IR)
  have hθ : IsIso ((Mates.dqcPullPushData hZ h08F4 h08FA).theta (Mates.commSq_of_isPullback sq)) :=
    Mates.isIso_theta_of_torIndep h08F4 h08FA h08IR hA sq (htor f.hom g.hom hfl)
  -- `K ∈ D^b_coh`: pseudo-coherent and relatively perfect (Proposition 6.2)
  have hK : DbCoh _ K.obj := (h62 hZ (pullback.fst f₁ f₂) hY₁ hW (isProperHom_fst hf₂) K.obj
    (dminusCoh_of_isPseudoCoherent h08IKp hZ hW K.property hKpc)).2 hKrp
  -- `K_T` is relatively perfect over `Y₁ ×_{S'} T` (Theorem 6.16) and pseudo-coherent (08H4)
  have hKt : IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (baseChangeKernel f₁ f₂ t K.obj) :=
    isRelPerfOverFst_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B h073B2 hsrc
      (h44 hZ) htor hsymm hN f₁ f₂ t hS' hTN hf₁ hf₂ hfl₂ ht hKrp
  have hKtpc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ t K.obj) := h08H4 _ K.obj hKpc
  have h1 := exists_adjunction_leftAdjointKernel (hassoc := hassoc) (hbraid := hbraid)
    (h08IN := h08IN) (hT := hT) (h06 := h06) (h08F3 := h08F3) (h0AEC := h0AEC) (h0AED := h0AED)
    (h0CR4 := h0CR4) (h08FA := h08FA) (h08F4 := h08F4) (h0E55 := h0E55) (h08F5 := h08F5)
    (h0A8A := h0A8A) (hPq := hPq) (h09M8 := h09M8) (hsuppT := hsuppT) (h08FAb := h08FAb)
    (h073B := h073B) (hsrc := hsrc) (hN := hN) (h08IKp := h08IKp) (hcoi := hcoi) (hcoz := hcoz)
    (hO := hO) (htr := htr) (h09MB := h09MB) (hbd := hbd) (h0GFH := h0GFH) (h0GFI := h0GFI)
    (h04NX := h04NX) (hcounit := hcounit) (hres := hres) (hEDS := hEDS) (h08GGu := h08GGu)
    (hdisj := hdisj) (h0AFJ := h0AFJ) (h09JB := h09JB) (hGEt := hGEt) (hpt := hpt)
    (h0GFD := h0GFD) (h62 := h62) (h515 := h515) (h53 := h53) hZ
    (pullback.snd f₁ t) (pullback.snd f₂ t) hTN (isProperHom_snd hf₁)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t) hfl₁) (isProperHom_snd hf₂)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t) hfl₂)
    ((pullQc h08F4 (cubeMap f₁ f₂ t)).obj K) hKtpc hKt hpT adjZT
  -- `(K^ℓ)_T ≅ (K_T)^ℓ`: Lemma 9.2
  have h92K := h92 hZ sq hY₁ hW hU₁ hY' (isProperHom_fst hf₂) hfl hg hθ adjZ adjZT K hK hKrp
  exact ⟨⟨@asIso _ _ _ _ _ h92K⟩, h1.2, h1.1⟩

end RelativeFM.Spaces.BaseChangeAdjoints
