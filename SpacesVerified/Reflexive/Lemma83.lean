/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.ReflexiveLocus
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeChartSections
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartDerivedSections
import StacksFrontier.Homology.DerivedCategory.IsZero

/-!
# GL26 Lemma 8.3, (2) ⇒ (1), and the full Lemma 8.3, unconditional

Guisado Villalgordo–Lank (GL26), **Lemma 8.3** (`lem:derived_reflexive_by_covers`): for `X`
Noetherian and `E, A ∈ D^b_coh(X)` with `E` and `R𝓗om(E, A)` bounded pseudo-coherent, an
isomorphism `E ≅ R𝓗om(R𝓗om(E, A), A)` makes `E` derived `A`-reflexive
(`isDerivedReflexive_of_nonempty_iso_bidual`); with the implications already proved
(`Spaces.Reflexive.tfae_isDerivedReflexive_nonempty_iso_pull`) all four conditions of the lemma
are equivalent (`tfae_isDerivedReflexive_nonempty_iso_pull_unconditional`).

## Main results

* `isDerivedReflexive_of_nonempty_iso_bidual`: **Lemma 8.3**, (2) ⇒ (1).
* `tfae_isDerivedReflexive_nonempty_iso_pull_unconditional`: **Lemma 8.3**, the four conditions
  are equivalent.
* `reflexMap_comp_map_reflexMap`: the triangle identity of biduality (Stacks 0A89).
* `comp_reflexMap`: the naturality of the canonical morphism `δ`.
* `isZero_of_iso_biprod`: cancellation for quasi-coherent modules of finite type.
* `isIso_of_isSplitMono_of_iso`: a split monomorphism `i : P ⟶ Q` with `Q ≅ P` is invertible
  when `P` has coherent cohomology.

## Implementation notes

### Proof of (2) ⇒ (1)

GL26 cites Avramov–Iyengar–Lipman, *Reflexivity and rigidity for complexes, II*, Proposition
1.3.3, on an étale presentation.  Here the argument is made directly on `X`, with `(-)^† =
R𝓗om(-, A)` and `δ` the canonical morphism (`Reflexive.reflexMap`):

* **Triangle identity** (Stacks 0A89; `reflexMap_comp_map_reflexMap`): `δ_{E^†} ≫ (δ_E)^† = 𝟙`.
  Proved on transposes under `- ⊗^L E ⊣ R𝓗om(E, -)` from the dinaturality of the evaluation
  (`Reflexive.homEquiv_symm_comp_sheafHom_map`), the naturality of the symmetry and its
  involutivity (`braid_hom_braid_hom`, from the symmetric monoidal structure `Mates.symmetricD`).
* **Naturality** (`comp_reflexMap`): `g ≫ δ_{E'} = δ_E ≫ (g^†)^†`.
* Let `F = E^†`.  By the triangle identity `δ_F` is a split monomorphism, and `F^{††} ≅ F`
  (`(α^†)` for the given `α : E ≅ E^{††}`).  The cohomology sheaves of `F` are coherent (`F` is
  pseudo-coherent with quasi-coherent cohomology, Stacks 0A8A and 08IK), so `δ_F` is an
  isomorphism (`isIso_of_isSplitMono_of_iso`, below).  The triangle identity at `F` makes
  `δ_{F^†} = δ_{E^{††}}` invertible, and naturality along `α` makes `δ_E` invertible.
* **A split monomorphism `i : P ⟶ Q` with `Q ≅ P` is invertible when `P` has coherent
  cohomology** (`isIso_of_isSplitMono_of_iso`): `Q ≅ P ⊕ C` for the cone `C` of `i`, so
  `H^n(P) ≅ H^n(P) ⊕ H^n(C)`, and **cancellation** (`isZero_of_iso_biprod`) gives `H^n(C) = 0`:
  over an affine étale chart `W` the sections `M(W)` of a quasi-coherent module of finite type
  form a finite `Γ(W, 𝒪)`-module (AxiomMath's `module_finite_sections_of_isFiniteTypeOnSite`), a
  surjective endomorphism of a finite module over a commutative ring is injective (Vasconcelos;
  Mathlib's `OrzechProperty.injective_of_surjective_endomorphism`), so `N(W) = 0`, and a module
  vanishing on the affine charts is zero (`isZero_of_forall_isAffineChart_subsingleton`).

This replaces GL26's appeal to [AIL, II, Proposition 1.3.3] and to Lemma 2.14 on an étale
presentation by the finiteness of `H^n(R𝓗om(E, A))` on `X` itself; the statement is GL26's.

### Non-vacuity

`Spaces.Reflexive.tfae_isDerivedReflexive_pull_hypotheses_satisfiable` with its input proved
(`tfae_isDerivedReflexive_nonempty_iso_pull_unconditional_nonVacuity`).

## References

* GL26 Lemma 8.3; Avramov–Iyengar–Lipman, *Reflexivity and rigidity for complexes, II*,
  Proposition 1.3.3; Stacks Project, Tags 08IK, 0A89, 0A8A.

## Tags

derived reflexivity, biduality, split monomorphism, coherent cohomology, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
  ZeroObject

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Reflexive

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- **The symmetry of `⊗^L` is involutive** (Stacks 0FPT): `braid(E, F) ≫ braid(F, E) = 𝟙`, from
the symmetric monoidal structure `Mates.symmetricD` (`Mates.braiding_symmetricD`). -/
@[reassoc]
theorem braid_hom_braid_hom (E F : D B S hS X) :
    (braid E F).hom ≫ (braid F E).hom = 𝟙 (tensorObj E F) := by
  let := Mates.monoidalD X
  let := Mates.symmetricD X
  have h := SymmetricCategory.symmetry (C := D B S hS X) E F
  rw [Mates.braiding_symmetricD, Mates.braiding_symmetricD] at h
  exact h

/-- Naturality of the symmetry in its first variable. -/
@[reassoc]
theorem map_app_comp_braid_hom {E E' : D B S hS X} (g : E ⟶ E') (Q : D B S hS X) :
    ((tensor X).map g).app Q ≫ (braid E' Q).hom = (braid E Q).hom ≫ ((tensor X).obj Q).map g :=
  congrArg (fun t => t.app Q) ((tensorBraiding X).hom.naturality g)

/-- The transpose of `f : P ⟶ R𝓗om(E, C)` is `f ⊗ E` followed by the evaluation. -/
theorem homEquiv_symm_eq {E P C : D B S hS X} (f : P ⟶ sheafHomObj E C) :
    ((tensorSheafHomAdj E).homEquiv P C).symm f = ((tensor X).map f).app E ≫ evalMap E C :=
  Adjunction.homEquiv_counit _ _ _ _

/-- **The triangle identity of biduality** (Stacks 0A89; cf. AxiomMath's
`RingedSite.derivedBiduality_comp_map_derivedBiduality`): the canonical morphism of `R𝓗om(E, A)`
followed by `R𝓗om(-, A)` of the canonical morphism of `E` is the identity. -/
theorem reflexMap_comp_map_reflexMap (E A : D B S hS X) :
    reflexMap (sheafHomObj E A) A ≫ ((sheafHom X).map (reflexMap E A).op).app A =
      𝟙 (sheafHomObj E A) := by
  apply ((tensorSheafHomAdj E).homEquiv (sheafHomObj E A) A).symm.injective
  rw [homEquiv_symm_comp_sheafHom_map, homEquiv_symm_reflexMap, map_comp_braid_hom_assoc]
  have h1 : ((tensor X).map (reflexMap E A)).app (sheafHomObj E A) ≫
      evalMap (sheafHomObj E A) A = (braid E (sheafHomObj E A)).hom ≫ evalMap E A := by
    rw [← homEquiv_symm_reflexMap, homEquiv_symm_eq]
  rw [h1, braid_hom_braid_hom_assoc, homEquiv_symm_eq, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp]

/-- **The canonical morphism is natural** in `E` (Stacks 0A89): for `g : E ⟶ E'`,
`g ≫ δ_{E'} = δ_E ≫ R𝓗om(R𝓗om(g, A), A)`. -/
theorem comp_reflexMap {E E' : D B S hS X} (g : E ⟶ E') (A : D B S hS X) :
    g ≫ reflexMap E' A = reflexMap E A ≫
      ((sheafHom X).map (((sheafHom X).map g.op).app A).op).app A := by
  apply ((tensorSheafHomAdj (sheafHomObj E' A)).homEquiv E A).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, homEquiv_symm_reflexMap,
    homEquiv_symm_comp_sheafHom_map, homEquiv_symm_reflexMap, map_comp_braid_hom_assoc]
  have hD : ((tensor X).obj (sheafHomObj E' A)).map g ≫ evalMap E' A =
      ((tensor X).map (((sheafHom X).map g.op).app A)).app E ≫ evalMap E A := by
    have h := homEquiv_symm_comp_sheafHom_map g (𝟙 (sheafHomObj E' A))
    rw [Category.id_comp, homEquiv_symm_eq, homEquiv_symm_eq, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at h
    exact h.symm
  change ((tensor X).map g).app (sheafHomObj E' A) ≫ _ = _
  rw [map_app_comp_braid_hom_assoc, hD]

/-! ### Cancellation for coherent modules -/

/-- **A module whose sections over every affine étale chart vanish is zero** (the affine charts
cover; AxiomMath's `exactAt_of_forall_isAffineChart`, as in its
`isZero_of_forall_isAffineChart`). -/
theorem isZero_of_forall_isAffineChart_subsingleton (N : Space.Modules.{u, u} B S hS X.1 X.2)
    (h : ∀ W : SmallEtale B S hS X.1, IsAffineChart B S hS X.1 W →
      Subsingleton (N.val.obj (op W))) : IsZero N := by
  let K :=
    (HomologicalComplex.single (Space.Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ) 0).obj N
  have hK : K.ExactAt 0 := by
    refine exactAt_of_forall_isAffineChart B S hS X.1 X.2 K 0 fun A hA => ?_
    let F := Stacks.Cohomology.SiteInverseLimits.sectionsFunctor
      (smallEtaleRingedSite B S hS X.1 X.2) A
    have : Subsingleton (N.val.obj (op A)) := h A hA
    have hz0 : IsZero (N.val.obj (op A)) := ModuleCat.isZero_of_subsingleton _
    have hz : IsZero (F.obj N) := Functor.map_isZero (forget₂ _ AddCommGrpCat) hz0
    refine HomologicalComplex.ExactAt.of_iso ?_
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app N).symm
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hz.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj N))
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hK
  exact hK.of_iso (HomologicalComplex.singleObjHomologySelfIso _ 0 N).symm

/-- **Cancellation for quasi-coherent modules of finite type**: if `M ≅ M ⊕ N` with `M`
quasi-coherent of finite type, then `N = 0`.  Over an affine étale chart `W` the sections of `M`
form a finite module over `Γ(W, 𝒪)` (AxiomMath's `module_finite_sections_of_isFiniteTypeOnSite`),
and the composite `M(W) ≅ M(W) ⊕ N(W) ⟶ M(W)` is a surjective endomorphism, hence injective
(Vasconcelos; Mathlib's `OrzechProperty.injective_of_surjective_endomorphism` for commutative
rings), so `N(W) = 0`; the affine charts cover. -/
theorem isZero_of_iso_biprod {M N : Space.Modules.{u, u} B S hS X.1 X.2}
    (hM : M.IsQuasicoherentOnSite) (hft : SheafOfModules.IsFiniteTypeOnSite M) (e : M ≅ M ⊞ N) :
    IsZero N := by
  refine isZero_of_forall_isAffineChart_subsingleton N fun W hW => ?_
  have := module_finite_sections_of_isFiniteTypeOnSite M hM hft W hW
  have happ : ∀ {P Q R : Space.Modules.{u, u} B S hS X.1 X.2} (a : P ⟶ Q) (b : Q ⟶ R) y,
      (a ≫ b).val.app (op W) y = b.val.app (op W) (a.val.app (op W) y) := fun _ _ _ => rfl
  have hzero : ∀ {P Q : Space.Modules.{u, u} B S hS X.1 X.2} y,
      (0 : P ⟶ Q).val.app (op W) y = 0 := fun _ => rfl
  let f := ((e.hom ≫ biprod.fst).val.app (op W)).hom
  have hsurj : Function.Surjective f := fun y => ⟨(biprod.inl ≫ e.inv).val.app (op W) y, by
    change (((biprod.inl ≫ e.inv) ≫ e.hom ≫ biprod.fst).val.app (op W)) y = y
    simp⟩
  have hinj := OrzechProperty.injective_of_surjective_endomorphism f hsurj
  refine ⟨fun n n' => ?_⟩
  have h0 : ∀ m : N.val.obj (op W), m = 0 := fun m => by
    have hx : (biprod.inr ≫ e.inv).val.app (op W) m = 0 := hinj (by
      change (((biprod.inr ≫ e.inv) ≫ e.hom ≫ biprod.fst).val.app (op W)) m = f 0
      simp [f, hzero])
    have : m = ((biprod.inr ≫ e.inv) ≫ e.hom ≫ biprod.snd).val.app (op W) m := by simp
    rw [this, happ, hx]
    exact map_zero _
  rw [h0 n, h0 n']

/-! ### A split monomorphism onto an isomorphic object -/

/-- **A split monomorphism `i : P ⟶ Q` of `D(X)` with `Q ≅ P` is an isomorphism when the cohomology
sheaves of `P` are quasi-coherent of finite type.**  Complete `i` to a distinguished triangle
`P ⟶ Q ⟶ C ⟶ P[1]`; its third morphism vanishes (`i` is a split monomorphism), so `Q ≅ P ⊕ C`, and
`H^n(P) ≅ H^n(Q) ≅ H^n(P) ⊕ H^n(C)` gives `H^n(C) = 0` (`isZero_of_iso_biprod`); so `C = 0` and `i`
is invertible. -/
theorem isIso_of_isSplitMono_of_iso {P Q : D B S hS X} (i : P ⟶ Q) [IsSplitMono i] (e : Q ≅ P)
    (hP : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor _ n).obj P).IsQuasicoherentOnSite ∧
        SheafOfModules.IsFiniteTypeOnSite ((DerivedCategory.homologyFunctor _ n).obj P)) :
    IsIso i := by
  obtain ⟨C, p, w, hT⟩ := Pretriangulated.distinguished_cocone_triangle i
  have hw : w = 0 :=
    Pretriangulated.Triangle.mor₃_eq_zero_of_mono₁ _ hT (IsSplitMono.mono i)
  obtain ⟨f, -, -⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang _ hT hw
  have hC : IsZero C := by
    refine (@DerivedCategory.isZero_iff_forall_isZero_homology
      (Space.Modules.{u, u} B S hS X.1 X.2) _ (SheafOfModules.instAbelian _)
      (HasDerivedCategory.standard _) C).2 fun n => ?_
    let H : D B S hS X ⥤ _ := DerivedCategory.homologyFunctor _ n
    have : H.Additive := inferInstanceAs (DerivedCategory.homologyFunctor _ n).Additive
    have : PreservesFiniteBiproducts H := Functor.preservesFiniteBiproductsOfAdditive H
    have : PreservesBinaryBiproduct P C H := preservesBinaryBiproduct_of_preservesBiproduct H P C
    exact isZero_of_iso_biprod (hP n).1 (hP n).2
      (H.mapIso e.symm ≪≫ H.mapIso f ≪≫ H.mapBiprod P C)
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 hC

/-! ### Lemma 8.3, (2) ⇒ (1) -/

variable (B S hS) in
/-- **Lemma 8.3, (2) ⇒ (1)** (`lem:derived_reflexive_by_covers`), proved: for `X` Noetherian and
`E, A ∈ D^b_coh(X)` with `E`, `R𝓗om(E, A)` bounded pseudo-coherent, an isomorphism
`E ≅ R𝓗om(R𝓗om(E, A), A)` makes `E` derived `A`-reflexive.  Proof in the module docstring. -/
theorem isDerivedReflexive_of_nonempty_iso_bidual (hZ : B.Contains (⊤_ Scheme.{u})) :
    IsDerivedReflexiveOfNonemptyIsoBidualStatement hZ (B := B) (S := S) (hS := hS) := by
  intro X hX E A hE hA hEb hDb ⟨α⟩
  -- `F = R𝓗om(E, A)` has quasi-coherent cohomology sheaves of finite type
  have hFqc : Spaces.Dqc X (sheafHomObj E A) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent (tag0A8A B S hS) hEb.2
      ⟨hA.1.1.1, fun n => hA.1.2 n⟩
  have hcoh := (((tag08IK B S hS) X.1 X.2 hZ hX (sheafHomObj E A) hFqc).1 hDb.2).2
  have hP : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor _ n).obj (sheafHomObj E A)).IsQuasicoherentOnSite ∧
        SheafOfModules.IsFiniteTypeOnSite
          ((DerivedCategory.homologyFunctor _ n).obj (sheafHomObj E A)) := fun n =>
    ⟨hFqc n, @isFiniteTypeOnSite_of_isCoherentOnSite B S hS X _ (hcoh n)⟩
  -- `δ_F` is a split monomorphism (triangle identity at `E`) onto `F^{††} ≅ F`
  have : IsSplitMono (reflexMap (sheafHomObj E A) A) :=
    IsSplitMono.mk' ⟨_, reflexMap_comp_map_reflexMap E A⟩
  have hδF : IsIso (reflexMap (sheafHomObj E A) A) :=
    isIso_of_isSplitMono_of_iso _ (((sheafHom X).mapIso α.op).app A) hP
  -- `δ_{F^†}` is invertible (triangle identity at `F`)
  have hδF' : IsIso (reflexMap (sheafHomObj (sheafHomObj E A) A) A) := by
    have h := reflexMap_comp_map_reflexMap (sheafHomObj E A) A
    have : IsIso (((sheafHom X).map (reflexMap (sheafHomObj E A) A).op).app A) := inferInstance
    have : IsIso (reflexMap (sheafHomObj (sheafHomObj E A) A) A ≫
        ((sheafHom X).map (reflexMap (sheafHomObj E A) A).op).app A) := by
      rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right _ (((sheafHom X).map (reflexMap (sheafHomObj E A) A).op).app A)
  -- `δ_E` is invertible (naturality along `α`)
  have hn := comp_reflexMap α.hom A
  have : IsIso (reflexMap E A ≫
      ((sheafHom X).map (((sheafHom X).map α.hom.op).app A).op).app A) := by
    rw [← hn]; infer_instance
  exact ⟨IsIso.of_isIso_comp_right _
    (((sheafHom X).map (((sheafHom X).map α.hom.op).app A).op).app A), hEb, hDb⟩

/-- **Lemma 8.3** (`lem:derived_reflexive_by_covers`), unconditional, all four conditions: for `X`
Noetherian and `E, A ∈ D^b_coh(X)` with `E`, `R𝓗om(E, A)` bounded pseudo-coherent, the following
are equivalent: (1) `E` is derived `A`-reflexive; (2) there is an isomorphism
`E ≅ R𝓗om(R𝓗om(E, A), A)`; (3) `Ls^*E` is derived `Ls^*A`-reflexive for every étale `s : Y ⟶ X`
from a scheme; (4) this holds for some étale presentation `s`.
(`Reflexive.tfae_isDerivedReflexive_nonempty_iso_pull`
with (2) ⇒ (1), `isDerivedReflexive_of_nonempty_iso_bidual`, and every input proved.) -/
@[paper GL26 "lem:derived_reflexive_by_covers" "(equivalences)"]
theorem tfae_isDerivedReflexive_nonempty_iso_pull_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hX : Statements.IsNoetherianSpace hZ X) {E A : D B S hS X}
    (hE : DbCoh X E) (hA : DbCoh X A) (hEb : IsBoundedPseudoCoherent E)
    (hDb : IsBoundedPseudoCoherent (sheafHomObj E A)) :
    List.TFAE
      [IsDerivedReflexive E A,
        Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A),
        ∀ (U : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X),
          IsEtale B S hS s.hom → IsDerivedReflexive ((pull s).obj E) ((pull s).obj A),
        ∃ (U : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X),
          IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A)] :=
  Reflexive.tfae_isDerivedReflexive_nonempty_iso_pull (hbr := pullTensorBraiding B S hS)
    (het := Section6.etalePullbackSheafHom B S hS) (hex := flatPullbackExact B S hS)
    (hpc := pseudoCoherentPullback B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (h06UQ := tag06UQ B S hS) (h0A8A := tag0A8A B S hS)
    (hZ := hZ) (isDerivedReflexive_of_nonempty_iso_bidual B S hS hZ) hX hE hA hEb hDb

variable (B S hS) in
/-- **Non-vacuity of Lemma 8.3**, unconditional: over an affine, locally Noetherian base scheme,
the base space is Noetherian and `E = A = 0` satisfy the hypotheses
(`Spaces.Reflexive.tfae_isDerivedReflexive_pull_hypotheses_satisfiable` with its input proved). -/
theorem tfae_isDerivedReflexive_nonempty_iso_pull_unconditional_nonVacuity (hZ : B.Contains (⊤_
    Scheme.{u}))
    [IsAffine S] [IsLocallyNoetherian S] :
    Statements.IsNoetherianSpace hZ (baseSpace B S hS) ∧ DbCoh (baseSpace B S hS) 0 ∧
      DbCoh (baseSpace B S hS) 0 ∧ IsBoundedPseudoCoherent (0 : D B S hS (baseSpace B S hS)) ∧
      IsBoundedPseudoCoherent (sheafHomObj (0 : D B S hS (baseSpace B S hS)) 0) :=
  Reflexive.tfae_isDerivedReflexive_pull_hypotheses_satisfiable B S hS (affineQuasiSeparated B S hS)
      hZ

end RelativeFM.SpacesVerified
