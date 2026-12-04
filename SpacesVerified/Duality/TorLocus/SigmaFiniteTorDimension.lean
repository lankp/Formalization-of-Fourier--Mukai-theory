/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Sigma
import SpacesVerified.Duality.TorLocus.CoproductInduction
import SpacesVerified.Duality.FiniteTorDimension

/-!
# GL26 Lemma 2.24, last sentence: `σ(f,E,G)` for `f` of finite tor-dimension

Guisado Villalgordo–Lank (GL26), **Lemma 2.24** (`lem:neeman189`), last sentence: for `f : Y ⟶ X`
a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` of finite tor-dimension, `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶
f^!(E ⊗^L G)` is an isomorphism for all `E, G ∈ D_qc(X)`.  Neeman, *An improvement on the
base-change theorem and the functor f^!*, arXiv:1406.7599 ([Nee23]), Proposition 13.11.

The statement as printed, with `f` of finite tor-dimension, is
`isIso_sigma_of_hasFiniteTorDimension`; it reduces to the form with `f` perfect
(`isIso_sigma_of_isPerfect`) by Stacks 068B / 069C (`isPerfect_of_hasFiniteTorDimension`).

## Main results

* `isTriangulated_tensorQcBi_flip_obj`: `- ⊗^L G : D_qc(X) ⥤ D_qc(X)` is exact (AxiomMath's
  `liftBifunctor_isTriangulatedLeft`, for the restriction …
* `preservesCoproducts_tensorQcBi_flip_obj`: `- ⊗^L G : D_qc(X) ⥤ D_qc(X)` respects coproducts: it
  does on `D(𝒪_X)`, and `D_qc(X)` is closed under …
* `upperShriek'`: `f^! = Lj^* ∘ p^×` for a compactification `c : f = p ∘ j`, spelled with
  AxiomMath's functors (definitionally …
* `sigmaLeft`: `σ(f,-,G)` as a natural transformation `Lf^*(-) ⊗^L f^!G ⟶ f^!(- ⊗^L G)` of functors
  `D_qc(X) ⥤ D_qc(Y)`.
* `isIso_sigma_of_hasFiniteTorDimension`: GL26 Lemma 2.24, last sentence, for `f` perfect
  (`lem:neeman189`; [Nee23], Proposition 13.11).

## Proof ([Nee23], Proposition 13.11)

Fix `G` and a compactification `c : f = p ∘ j`, `f^! = Lj^*p^×`.  Both
`E ↦ Lf^*E ⊗^L f^!G` and `E ↦ f^!(E ⊗^L G)` are exact functors `D_qc(X) ⥤ D_qc(Y)` respecting
coproducts: `Lf^*` and `- ⊗^L G` do (they are left adjoints), and `f^! = Lj^*p^×` does by
[Nee23, Theorem 6.10], coproduct clause (`preservesCoproducts_upperTimes_comp_pullQc`: `p` is
proper, `j` étale and `p ∘ j = f` perfect).  `σ(f,-,G)` is invertible at perfect `E`
(`isIso_sigma_of_perf`), hence at every `E` by the localizing argument
(`isIso_of_isIso_app_of_isCompactObject`, Stacks 09SN): the compact objects of `D_qc(X)` are
the perfect ones.  Nothing is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- `- ⊗^L G : D_qc(X) ⥤ D_qc(X)` is exact (AxiomMath's `liftBifunctor_isTriangulatedLeft`, for
the restriction of the derived tensor product). -/
theorem isTriangulated_tensorQcBi_flip_obj (X : AlgebraicSpaces B S hS)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    ((quasicoherentDerivedTensor B S hS X).flip.obj G).IsTriangulated :=
  CategoryTheory.Pretriangulated.K0.liftBifunctor_isTriangulatedLeft (QcohDerived B S hS X)
    (smallEtaleDerivedTensor B S hS X)
    (fun K L hK hL => qcohDerived_smallEtaleDerivedTensor X K L hK hL)
    (smallEtaleDerivedTensorProduct B S hS X).commShift_left
    (smallEtaleDerivedTensorProduct B S hS X).exact_left G

/-- `- ⊗^L G : D_qc(X) ⥤ D_qc(X)` respects coproducts: it does on `D(𝒪_X)`, and `D_qc(X)` is
closed under coproducts there (Stacks 08F3). -/
theorem preservesCoproducts_tensorQcBi_flip_obj (X : AlgebraicSpaces B S hS)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((quasicoherentDerivedTensor B S hS X).flip.obj G) := by
  have : HasColimitsOfShape (Discrete J) (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) :=
    hasCoproducts_derivedCategory_modules B S hS X J
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS X J
  have := isGrothendieckAbelian_modules_ringUniverse B S hS X.1 X.2
  have : PreservesColimitsOfShape (Discrete J)
      ((smallEtaleDerivedTensor B S hS X).flip.obj G.obj) :=
    Stacks.SheafOfModules.DerivedTensorProduct.preservesColimitsOfShape_tensor_flip_obj _ _ J
  have : PreservesColimitsOfShape (Discrete J)
      ((quasicoherentDerivedTensor B S hS X).flip.obj G ⋙ (QcohDerived B S hS X).ι) :=
    preservesColimitsOfShape_of_natIso
      (CategoryTheory.Pretriangulated.K0.liftBifunctorFlipObjCompιIso (QcohDerived B S hS X)
        (smallEtaleDerivedTensor B S hS X)
        (fun K L hK hL => qcohDerived_smallEtaleDerivedTensor X K L hK hL) G).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (QcohDerived B S hS X).ι

/-- `f^! = Lj^* ∘ p^×` for a compactification `c : f = p ∘ j`, spelled with AxiomMath's functors
(definitionally `upperShriek c`). -/
abbrev upperShriek' {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
      Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 :=
  quasicoherentDerivedRightAdjoint hZ c.p (pQcqs hZ c hXqc hXqs).srcQc
    (pQcqs hZ c hXqc hXqs).srcQs (pQcqs hZ c hXqc hXqs).tgtQs ⋙
    quasicoherentDerivedModulePullback c.j

/-- `σ(f,-,G)` as a natural transformation `Lf^*(-) ⊗^L f^!G ⟶ f^!(- ⊗^L G)` of functors
`D_qc(X) ⥤ D_qc(Y)`. -/
def sigmaLeft {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : (Spaces.Dqc X).FullSubcategory) :
    quasicoherentDerivedModulePullback f ⋙
        (quasicoherentDerivedTensor B S hS Y).flip.obj ((upperShriek' c hXqc hXqs).obj G) ⟶
      (quasicoherentDerivedTensor B S hS X).flip.obj
          ((𝟭 (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)).obj G) ⋙
        upperShriek' c hXqc hXqs where
  app E := sigma c hXqc hXqs E G
  naturality {E E'} h := by
    have := sigma_naturality c hXqc hXqs h (𝟙 G)
    simp only [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id] at this
    exact this

/-- **GL26 Lemma 2.24, last sentence, for `f` perfect** (`lem:neeman189`; [Nee23],
Proposition 13.11): let `f : Y ⟶ X` be a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` which is perfect,
`c : f = p ∘ j` a compactification defining `f^!`, and `E, G ∈ D_qc(X)`.  Then
`σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)` is an isomorphism. -/
@[paper GL26 "lem:neeman189" "(σ, f perfect)",
  paper Nee23 "13.11" "Noetherian algebraic spaces, f perfect"]
theorem isIso_sigma_of_isPerfect {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsNoethSepFpHom hZ f) (hperf : Space.IsPerfect B S hS f.hom) (c : Compactification f)
    (E G : (Spaces.Dqc X).FullSubcategory) :
    IsIso (sigma c hf.noetherian_target.1 hf.noetherian_target.2.1 E G) := by
  have hXN := hf.noetherian_target
  have hYN := hf.noetherian_source
  have hP := pQcqs hZ c hXN.1 hXN.2.1
  have hPN := isNoetherian_of_isProper' hZ c.p hXN c.isProper_p
  have hjét : IsEtale B S hS c.j.hom := isEtale_of_isOpenImmersion B S hS c.isOpenImmersion_j
  have hjqc : IsQuasiCompact B S hS c.j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ c.space.2 hPN.2.1 hYN.1 c.j.hom
  have hjqs : IsQuasiSeparated B S hS c.j.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYN.2.1 c.j.hom
  have hfqcqs := hf.isQcqsHom
  -- exactness
  have : (quasicoherentDerivedRightAdjoint hZ c.p hP.srcQc hP.srcQs hP.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction hZ c.p hP.srcQc hP.srcQs hP.tgtQs).isTriangulated_rightAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS c.j hjqc hjqs).isTriangulated_leftAdjoint
  have :=
    (quasicoherentDerivedModuleAdjunction B S hS f hfqcqs.qc hfqcqs.qs).isTriangulated_leftAdjoint
  let G' := (𝟭 (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)).obj G
  let M := (upperShriek' c hXN.1 hXN.2.1).obj G
  have := isTriangulated_tensorQcBi_flip_obj X G'
  have := isTriangulated_tensorQcBi_flip_obj Y M
  -- respecting coproducts
  have hcop : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (quasicoherentDerivedRightAdjoint hZ c.p hP.srcQc hP.srcQs hP.tgtQs ⋙
        quasicoherentDerivedModulePullback c.j) := fun J => by
    have h := preservesCoproducts_upperTimes_comp_pullQc hXN c.p c.j hP c.isProper_p hPN hYN hjét
      (by rw [c.fac]; exact hperf) J
    exact h
  have h₁ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (quasicoherentDerivedModulePullback f ⋙
        (quasicoherentDerivedTensor B S hS Y).flip.obj M) :=
    fun J => by
      have : PreservesColimitsOfShape (Discrete J) (quasicoherentDerivedModulePullback f) :=
        preservesCoproducts_pullQc f hfqcqs.qc hfqcqs.qs J
      have := preservesCoproducts_tensorQcBi_flip_obj Y M J
      infer_instance
  have h₂ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((quasicoherentDerivedTensor B S hS X).flip.obj G' ⋙ upperShriek' c hXN.1 hXN.2.1) :=
    fun J => by
    have : PreservesColimitsOfShape (Discrete J) (upperShriek' c hXN.1 hXN.2.1) := hcop J
    have := preservesCoproducts_tensorQcBi_flip_obj X G' J
    infer_instance
  have : IsIso (sigmaLeft c hXN.1 hXN.2.1 G) :=
    isIso_of_isIso_app_of_isCompactObject hXN.1 hXN.2.1 (sigmaLeft c hXN.1 hXN.2.1 G)
      fun E hE => isIso_sigma_of_perf c hXN.1 hXN.2.1 E G
        ((isCompactObject_iff_isPerfect X hXN.1 hXN.2.1 E).1 hE)
  exact NatIso.isIso_app_of_isIso (sigmaLeft c hXN.1 hXN.2.1 G) E

/-- **GL26 Lemma 2.24, last sentence** (`lem:neeman189`; [Nee23], Proposition 13.11): let
`f : Y ⟶ X` be a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` of finite tor-dimension,
`c : f = p ∘ j` a compactification defining `f^!`, and `E, G ∈ D_qc(X)`.  Then
`σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)` is an isomorphism.  `f` is perfect by Stacks 068B /
069C (`isPerfect_of_hasFiniteTorDimension`), and `isIso_sigma_of_isPerfect` applies. -/
@[paper GL26 "lem:neeman189" "(σ, f of finite tor-dimension)"]
theorem isIso_sigma_of_hasFiniteTorDimension {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsNoethSepFpHom hZ f) (hftd : HasFiniteTorDimension f) (c : Compactification f)
    (E G : (Spaces.Dqc X).FullSubcategory) :
    IsIso (sigma c hf.noetherian_target.1 hf.noetherian_target.2.1 E G) :=
  isIso_sigma_of_isPerfect hf (isPerfect_of_hasFiniteTorDimension hZ f hf.noetherian_target
    (isFiniteType_of_isNoethSepFpHom hf).1 hftd) c E G

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isTriangulated_tensorQcBi_flip_obj
#print axioms RelativeFM.SpacesVerified.Duality.preservesCoproducts_tensorQcBi_flip_obj
#print axioms RelativeFM.SpacesVerified.Duality.upperShriek'
#print axioms RelativeFM.SpacesVerified.Duality.sigmaLeft
#print axioms RelativeFM.SpacesVerified.Duality.isIso_sigma_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.isIso_sigma_of_hasFiniteTorDimension
