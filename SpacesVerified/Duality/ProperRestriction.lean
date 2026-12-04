/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Annihilator
import SpacesVerified.Duality.Chi
import SpacesVerified.Duality.BaseChange
import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.DerivedPullbackStructureSheaf
import StacksFrontier.AlgebraicGeometry.Spaces.DualityPushforwardTraceProper
import
    StacksFrontier.AlgebraicGeometry.Spaces.Perfect.AffineChartwiseBaseChangeSheafHomPseudoCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedModulePushforwardLeftTExact

/-!
# Stacks 0A9P (2) for algebraic spaces: `g^×` commutes with restriction to opens on `D^+_qc`

GL26 `lem:neeman188` (Lemma 2.23), second part, case (2), for an open immersion `v`: in a
cartesian square `W = X ×_Z Y` with `g : X ⟶ Z` proper between Noetherian algebraic spaces and
`v : Y ⟶ Z` a quasi-compact open immersion, the base change map `Lu^*g^×E ⟶ f^×Lv^*E` of
Stacks 0E5D is an isomorphism for `E ∈ D^+_qc(Z)`.  This is the open-immersion case of Neeman,
arXiv:1406.7599, Lemma 5.20 (ii) (`isIso_upperTimesBaseChange_app_of_isOpenImmersion`); the proof
is the one of Stacks 0A9N and 0A9P, on the small étale site:

* `isZero_pull_of_forall_exists_comp_eq_zero`: for a quasi-compact open immersion `v : V ⟶ X`
  of a quasi-compact quasi-separated space, `E ∈ D_qc(X)` vanishes on `V` as soon as every map
  `c ⟶ E` out of a compact object is killed by some `φ : M ⟶ c` invertible on `V` (a perfect
  generator of `D_qc(X)` and the roofs of AxiomMath's `exists_roof_of_locallySmall`);
* `exists_comp_eq_zero_upperTimes`: a map `c ⟶ g^×Q`, with `Q ∈ D^+_qc(Z)` vanishing on `Y` and
  `Rg_*c` pseudo-coherent, is killed by some `φ : M ⟶ c` invertible on `W` (Stacks 0A9C,
  `exists_annihilator`, moved up by the projection formula, Stacks 08IN);
* `isZero_pull_upperTimes_of_isProper`: for `g` proper between Noetherian spaces, `g^×Q`
  vanishes on `W` (`Rg_*` of a perfect object is pseudo-coherent, Stacks 08E8, 08IK);
* `isIso_upperTimesBaseChange_app_of_isOpenImmersion`: the base change map is `Lu^*g^×` of the
  unit `E ⟶ Rv_*Lv^*E` followed by isomorphisms (Stacks 0E5C), and the fibre of the unit lies in
  `D^+_qc(Z)` and vanishes on `Y`.

Nothing is assumed: every input is an AxiomMath theorem.  Not covered here: a flat `v` that is
not an open immersion, and unbounded `E` (where the map need not be invertible unless `f` has
finite tor-dimension: Neeman, loc. cit., Remark 5.21).

## Main results

* `isZero_pull_of_forall_exists_comp_eq_zero`: Vanishing on an open, tested on compact objects (the
  restriction criterion of the proof of Stacks 0A9P).
* `comp_eq_zero_of_natTrans'`: A morphism into `a(Q)` killed through a natural comparison
  (AxiomMath's …
* `isIso_pull_tensor_pull_map`: `Lu^*` inverts `Lu^*(Lg^*s ⊗^L c)` when `Lv^*s` is invertible, for a
  commutative square `u ≫ g = f ≫ v` …
* `upperTimesQ`: `g^×` with source and target spelled as AxiomMath's `QuasicoherentDerivedCategory`
  (the same functor as …
* `upperTimesQAdj`: `Rg_* ⊣ g^×` on `D_qc`, in the spelling of `upperTimesQ` and of `chiData`.
* `Annihilates`: `Annihilates v P E`: every map `α : P ⟶ E` is killed by `I ⊗^L P ⟶ 𝒪_Z ⊗^L P ≅ P`
  for some perfect …
* `exists_comp_eq_zero_upperTimes_of_annihilator`: A map out of `c` into `g^×Q` is killed on a
  neighbourhood, given an annihilator on the base (the formal half …
* `exists_comp_eq_zero_upperTimes`: A map out of `c` into `g^×Q` is killed on a neighbourhood (the
  core of the proof of Stacks 0A9P for algebraic …
* `isPseudoCoherent_pushQc_of_isCompactObject`: For `g : X ⟶ Z` proper with `X`, `Z` Noetherian,
  `Rg_*` carries compact (= perfect) objects of `D_qc(X)` to …
* `isZero_pull_upperTimes_of_isProper`: Stacks 0A9P (2), support form, for algebraic spaces (Neeman,
  arXiv:1406.7599, Lemma 5.20 (ii), for an open …
* `isIso_upperTimesBaseChange_app_of_isZero`: The base change map at `E` is invertible once
  `Lu^*g^×` kills the fibre of the unit (the reduction of Stacks …
* `isIso_upperTimesBaseChange_app_of_isOpenImmersion`: Stacks 0A9P (2) for algebraic spaces (GL26
  `lem:neeman188`, second part, case (2), for an open immersion …
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.LP26 RelativeFM.Spaces.Kernels RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Criterion

variable (hZ : B.Contains (⊤_ Scheme.{u})) {V X : AlgebraicSpaces B S hS} (v : V ⟶ X)
  (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)

include hZ hv hvqc hXqc hXqs in
/-- **Vanishing on an open, tested on compact objects** (the restriction criterion of the proof of
Stacks 0A9P): for a quasi-compact open immersion `v : V ⟶ X`, `X` quasi-compact and
quasi-separated, `E ∈ D_qc(X)` vanishes on `V` if every morphism `g : c ⟶ E` out of a compact
object is killed by some `φ : M ⟶ c` with `Lv^*φ` invertible. -/
theorem isZero_pull_of_forall_exists_comp_eq_zero
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (h : ∀ c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      IsCompactObject.{u} c → ∀ g : c ⟶ E,
        ∃ (M : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (φ : M ⟶ c),
          IsIso ((quasicoherentDerivedModulePullback v).map φ) ∧ φ ≫ g = 0) :
    IsZero ((quasicoherentDerivedModulePullback v).obj E) := by
  obtain ⟨K, hKc, hLK, hloc⟩ := openKernel hZ v hv hvqc hXqc hXqs
  have := isIso_openAdj_counit v hv hvqc
  have : (quasicoherentDerivedModulePullback v).IsTriangulated :=
    (openAdj v hv hvqc).isTriangulated_leftAdjoint
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1 V.2
  let adj := openAdj v hv hvqc
  let L := quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v
  -- the image of `L E` under the fully faithful `Rv_*` vanishes
  obtain ⟨P, hPperf, hPgen⟩ := exists_isPerfect_generator X hXqc hXqs
  let Pq : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
    ⟨P, qcohDerived_of_isPerfect_derivedCategoryB X P hPperf⟩
  have hPc : IsCompactObject.{u} Pq := (isCompactObject_iff_isPerfect X hXqc hXqs Pq).2 hPperf
  let GE := (quasicoherentDerivedPushforward B S hS v hvqc
    (isQuasiSeparated_of_isOpenImmersion v hv)).obj (L.obj E)
  suffices hG : IsZero GE.obj by
    have hG' : IsZero GE := (isZero_iff_isZero_obj _).2 hG
    exact (L.map_isZero hG').of_iso (asIso (adj.counit.app (L.obj E))).symm
  refine (hPgen GE).2 fun n => ⟨fun a b => ?_⟩
  suffices h0 : ∀ x : P⟦n⟧ ⟶ GE.obj, x = 0 by rw [h0 a, h0 b]
  intro x
  let e : ((Pq⟦n⟧).obj : D B S hS X) ≅ P⟦n⟧ := ((ObjectProperty.ι _).commShiftIso n).app Pq
  let x' : Pq⟦n⟧ ⟶ GE := ObjectProperty.homMk (e.hom ≫ x)
  have hc : IsCompactObject.{u} (Pq⟦n⟧) := isCompactObject_shift hPc n
  obtain ⟨c, s, g', hcc, hs, hfac⟩ := exists_roof_of_locallySmall adj
    (fun _ : PUnit.{u + 1} => K) (fun _ => hKc) (fun _ => hLK)
    (fun E hE => hloc E fun n g => hE PUnit.unit n g) hc ((adj.homEquiv _ _).symm x')
  obtain ⟨M, φ, hφ, hφg⟩ := h c hcc g'
  have hLg' : L.map g' = 0 := by
    rw [← cancel_epi (L.map φ), ← Functor.map_comp, hφg, Functor.map_zero, comp_zero]
  have hx0 : (adj.homEquiv _ _).symm x' = 0 := by
    rw [hLg'] at hfac
    rw [← cancel_epi (L.map s), ← hfac, comp_zero]
  have hx' : x' = 0 := by
    rw [← (adj.homEquiv _ _).apply_symm_apply x', hx0, Adjunction.homEquiv_unit,
      Functor.map_zero, comp_zero]
  have h2 : e.hom ≫ x = 0 := congrArg (fun f => f.hom) hx'
  exact (cancel_epi e.hom).1 (h2.trans comp_zero.symm)

end Criterion


section Kill

/-- **A morphism into `a(Q)` killed through a natural comparison** (AxiomMath's
`CategoryTheory.Adjunction.comp_eq_zero_of_natTrans`, the formal half of the proof of Stacks 0A9P,
restated here to avoid importing its scheme-theoretic module): for `G ⊣ a`,
`π : Ψ ⟶ Φ ⋙ G` invertible at `J`, `u : J ⟶ I`, `θ : Φ I ⟶ M` and `g : M ⟶ a(Q)`, if the transpose
of `g` is killed by `Ψ J ⟶ Ψ I ⟶ G (Φ I) ⟶ G M` then `g` is killed by `Φ J ⟶ Φ I ⟶ M`. -/
theorem comp_eq_zero_of_natTrans' {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] {G : D ⥤ C} {a : C ⥤ D} (adj : G ⊣ a) {Ψ : C ⥤ C} {Φ : C ⥤ D}
    (π : Ψ ⟶ Φ ⋙ G) {J I : C} [IsIso (π.app J)] (u : J ⟶ I) {M : D} (θ : Φ.obj I ⟶ M) {Q : C}
    (g : M ⟶ a.obj Q) (h : Ψ.map u ≫ π.app I ≫ G.map θ ≫ (adj.homEquiv _ _).symm g = 0) :
    (Φ.map u ≫ θ) ≫ g = 0 := by
  have := adj.isLeftAdjoint
  have h0 : (adj.homEquiv (Φ.obj J) Q).symm 0 = 0 := by
    simp [Adjunction.homEquiv_counit]
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, h0, ← cancel_epi (π.app J), comp_zero,
    Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Functor.comp_map, ← π.naturality,
    Category.assoc, Category.assoc, h]

variable (hZ : B.Contains (⊤_ Scheme.{u})) {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- `Lu^*` inverts `Lu^*(Lg^*s ⊗^L c)` when `Lv^*s` is invertible, for a commutative square
`u ≫ g = f ≫ v` (Stacks 0D6D, 07A4). -/
theorem isIso_pull_tensor_pull_map (w : u ≫ g = f ≫ v) {I O : D B S hS Z} (s : I ⟶ O)
    (hs : IsIso ((pull v).map s)) (c : D B S hS X) :
    IsIso ((pull u).map (((tensor X).map ((pull g).map s)).app c)) := by
  have h1 : IsIso ((pull u).map ((pull g).map s)) := by
    change IsIso ((pull g ⋙ pull u).map s)
    rw [NatIso.isIso_map_iff (smallEtaleDerivedPullbackCompIso B S hS u g) s, w,
      ← NatIso.isIso_map_iff (smallEtaleDerivedPullbackCompIso B S hS f v) s]
    exact Functor.map_isIso (pull f) ((pull v).map s)
  have e : (pull u).map (((tensor X).map ((pull g).map s)).app c) =
      (Functor.uncurry.obj (tensor X) ⋙ pull u).map
        (((pull g).map s, 𝟙 c) : ((pull g).obj I, c) ⟶ ((pull g).obj O, c)) := by
    simp
  rw [e, NatIso.isIso_map_iff (smallEtaleDerivedPullbackTensorIso u)]
  simp only [Functor.comp_map, Functor.prod_map, Functor.uncurry_obj_map]
  have h2 : IsIso ((tensor W).map ((pull u).map ((pull g).map s))) := Functor.map_isIso _ _
  exact IsIso.comp_isIso' (NatIso.isIso_app_of_isIso _ _) (Functor.map_isIso _ _)

variable {hZ} in
/-- `g^×` with source and target spelled as AxiomMath's `QuasicoherentDerivedCategory` (the
same functor as `upperTimes`; the spelling fixes the instances on its hom types). -/
abbrev upperTimesQ (g : X ⟶ Z) (hg : IsQcqsHom hZ g) :
    Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2 ⥤
      Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
  upperTimes g hg

variable {hZ} in
/-- `Rg_* ⊣ g^×` on `D_qc`, in the spelling of `upperTimesQ` and of `chiData`. -/
abbrev upperTimesQAdj (g : X ⟶ Z) (hg : IsQcqsHom hZ g) :
    (chiData g hg).pushforward ⊣ upperTimesQ g hg :=
  upperTimesAdj g hg

variable (v) in
/-- `Annihilates v P E`: every map `α : P ⟶ E` is killed by `I ⊗^L P ⟶ 𝒪_Z ⊗^L P ≅ P` for some
perfect `s : I ⟶ 𝒪_Z` with `Lv^*s` invertible (the conclusion of Stacks 0A9C). -/
def Annihilates (P E : D B S hS Z) : Prop :=
  ∀ α : P ⟶ E, ∃ (I : D B S hS Z) (s : I ⟶ structureObj Z), Spaces.Perf Z I ∧
    IsIso ((pull v).map s) ∧ ((tensor Z).map s).app P ≫ (tensorLeftUnitor Z).hom.app P ≫ α = 0

/-- **A map out of `c` into `g^×Q` is killed on a neighbourhood, given an annihilator on the
base** (the formal half of the proof of Stacks 0A9P for algebraic spaces): in a cartesian square
`W = X ×_Z Y` with `Lv^*` and `g` as in Stacks 0E55, let `β : c ⟶ g^×Q`.  If every map
`Rg_*c ⟶ Q` is killed by `I ⊗^L Rg_*c ⟶ 𝒪_Z ⊗^L Rg_*c ≅ Rg_*c` for some perfect `s : I ⟶ 𝒪_Z`
with `Lv^*s` invertible, then `β` is killed by some `φ : M ⟶ c` with `Lu^*φ` invertible: the
projection formula (Stacks 08IN, AxiomMath's
`isIso_quasicoherentPullbackComparisonData_projectionFormulaMap`) moves the vanishing up to
`Lg^*I ⊗^L c ⟶ c ⟶ g^×Q`, and `Lg^*I ⊗^L c ⟶ c` is invertible on `W`. -/
theorem exists_comp_eq_zero_upperTimes_of_annihilator (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (Q : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hann : Annihilates v ((pushQc g hg.qc hg.qs).obj c).obj Q.obj)
    (β : c ⟶ (upperTimesQ g hg).obj Q) :
    ∃ (M : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (φ : M ⟶ c),
      IsIso ((quasicoherentDerivedModulePullback u).map φ) ∧ φ ≫ β = 0 := by
  let Dd := chiData g hg
  let adj := upperTimesQAdj g hg
  let O : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2 :=
    ⟨structureObj Z, Dqc_structureObj Z⟩
  let θa : ((tensor X).obj ((pull g).obj (structureObj Z))).obj c.obj ≅ c.obj :=
    ((tensor X).mapIso (Stacks.Cohomology.DerivedPullbackOfToposHom.derivedPullbackUnitIsoGeneral
      (smallEtaleRingedToposHom B S hS g))).app c.obj ≪≫ (tensorLeftUnitor X).app c.obj
  let θ : (Dd.compareWithPullbackSource c).obj O ≅ c := ObjectProperty.isoMk _ θa
  let P : D B S hS Z := (Dd.pushforward.obj c).obj
  let Qo : D B S hS Z := Q.obj
  let rest : ((tensor Z).obj (structureObj Z)).obj P ⟶ Qo :=
    (Dd.projectionFormulaMap c O).hom ≫ (Dd.pushforward.map θ.hom).hom ≫
      ((adj.homEquiv _ _).symm β).hom
  let α' : P ⟶ Qo := (tensorLeftUnitor Z).inv.app P ≫ rest
  obtain ⟨I, s, hIperf, hsv, hz⟩ := hann α'
  have hz2 : ((tensor Z).map s).app P ≫ rest = 0 := by
    have e1 : (tensorLeftUnitor Z).hom.app P ≫ (tensorLeftUnitor Z).inv.app P ≫ rest = rest :=
      Iso.hom_inv_id_app_assoc _ _ _
    rw [← e1]
    exact hz
  let Iq : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2 :=
    ⟨I, qcohDerived_of_isPerfect_derivedCategoryB Z I hIperf⟩
  let sq' : Iq ⟶ O := ObjectProperty.homMk s
  have hz' : (Dd.tensorY.flip.obj (Dd.pushforward.obj c)).map sq' ≫
      (Dd.projectionFormulaNatTrans c).app O ≫ Dd.pushforward.map θ.hom ≫
        (adj.homEquiv _ _).symm β = 0 := by
    exact ObjectProperty.hom_ext _ hz2
  have : IsIso ((Dd.projectionFormulaNatTrans c).app Iq) :=
    isIso_quasicoherentPullbackComparisonData_projectionFormulaMap g hg.qc hg.qs c Iq
  refine ⟨(Dd.compareWithPullbackSource c).obj Iq,
    (Dd.compareWithPullbackSource c).map sq' ≫ θ.hom, ?_,
    comp_eq_zero_of_natTrans' adj (Dd.projectionFormulaNatTrans c) sq' θ.hom β hz'⟩
  refine (ObjectProperty.isIso_hom_iff _).1 ?_
  change IsIso ((pull u).map (((tensor X).map ((pull g).map s)).app c.obj ≫ θa.hom))
  rw [show (pull u).map (((tensor X).map ((pull g).map s)).app c.obj ≫ θa.hom) =
      (pull u).map (((tensor X).map ((pull g).map s)).app c.obj) ≫ (pull u).map θa.hom from
    Functor.map_comp _ _ _]
  exact IsIso.comp_isIso' (isIso_pull_tensor_pull_map sq.w s hsv c.obj)
    (Iso.isIso_hom ((pull u).mapIso θa))

attribute [local instance] Dqc_isTriangulated in
/-- **A map out of `c` into `g^×Q` is killed on a neighbourhood** (the core of the proof of
Stacks 0A9P for algebraic spaces): in a cartesian square `W = X ×_Z Y` with `v : Y ⟶ Z` a
quasi-compact open immersion, `g` satisfying the hypotheses of Stacks 0E55 and `Z` quasi-compact,
let `Q ∈ D^+_qc(Z)` vanish on `Y` and let `c ∈ D_qc(X)` have `Rg_*c` pseudo-coherent.  Every
`β : c ⟶ g^×Q` is killed by some `φ : M ⟶ c` with `Lu^*φ` invertible: the annihilator is
Stacks 0A9C (`exists_annihilator`). -/
theorem exists_comp_eq_zero_upperTimes (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
    (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
    (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (Q : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2) (hQ : DplusQc Z Q.obj)
    (hQv : IsZero ((pull v).obj Q.obj))
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hc : IsPseudoCoherent Z ((pushQc g hg.qc hg.qs).obj c).obj)
    (β : c ⟶ (upperTimesQ g hg).obj Q) :
    ∃ (M : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (φ : M ⟶ c),
      IsIso ((quasicoherentDerivedModulePullback u).map φ) ∧ φ ≫ β = 0 :=
  exists_comp_eq_zero_upperTimes_of_annihilator hZ sq hg Q c
    (fun α => exists_annihilator hZ v hv hvqc hZqc hg.tgtQs hc hQ hQv α) β

/-- For `g : X ⟶ Z` proper with `X`, `Z` Noetherian, `Rg_*` carries compact (= perfect) objects of
`D_qc(X)` to pseudo-coherent objects (Stacks 08E8, 08IK, 09M8; AxiomMath's
`derivedCategoryBMinus_derivedModulePushforward` and `isPseudoCoherent_iff_isCoherent_homology`). -/
theorem isPseudoCoherent_pushQc_of_isCompactObject (hg : IsQcqsHom hZ g)
    (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1)
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hc : IsCompactObject.{u} c) : IsPseudoCoherent Z ((pushQc g hg.qc hg.qs).obj c).obj := by
  have hperf := (isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs c).1 hc
  have hpc := RingedSite.isPseudoCoherent_of_isPerfect_general (smallEtaleRingedSite B S hS X.1 X.2)
    hperf
  have hL := (isPseudoCoherent_iff_isCoherent_homology hZ X hXN c).1 hpc
  have hfL := derivedCategoryBMinus_derivedModulePushforward hZ g hgp hZN c.obj ⟨hL.1, hL.2⟩
  exact (isPseudoCoherent_iff_isCoherent_homology hZ Z hZN ((pushQc g hg.qc hg.qs).obj c)).2
    ⟨hfL.1, hfL.2⟩

/-- **Stacks 0A9P (2), support form, for algebraic spaces** (Neeman, arXiv:1406.7599,
Lemma 5.20 (ii), for an open immersion): in a cartesian square `W = X ×_Z Y` with `g : X ⟶ Z`
proper between Noetherian spaces and `v : Y ⟶ Z` a quasi-compact open immersion, if
`Q ∈ D^+_qc(Z)` vanishes on `Y` then `g^×Q` vanishes on `W`. -/
theorem isZero_pull_upperTimes_of_isProper (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
    (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom)
    (Q : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (hQ : DplusQc Z Q.obj) (hQv : IsZero ((pull v).obj Q.obj)) :
    IsZero ((quasicoherentDerivedModulePullback u).obj ((upperTimesQ g hg).obj Q)) :=
  isZero_pull_of_forall_exists_comp_eq_zero hZ u (isOpenImmersion_of_isPullback _ _ _ sq.flip hv)
    (isQuasiCompact_of_isPullback' sq.flip hvqc) hg.srcQc hg.srcQs _ fun c hc β =>
      exists_comp_eq_zero_upperTimes hZ sq hg hv hvqc hZN.1 Q hQ hQv c
        (isPseudoCoherent_pushQc_of_isCompactObject hZ hg hgp hXN hZN c hc) β

end Kill

section Locality

variable (hZ : B.Contains (⊤_ Scheme.{u})) {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

attribute [local instance] Dqc_isTriangulated in
/-- **The base change map at `E` is invertible once `Lu^*g^×` kills the fibre of the unit**
(the reduction of Stacks 0A9N): in a cartesian square `W = X ×_Z Y` with `v : Y ⟶ Z` a
quasi-compact open immersion, the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is
`Lu^*` of `g^×` of the unit `E ⟶ Rv_*Lv^*E` followed by isomorphisms (Stacks 0E5C; the counit of
`Lu^* ⊣ Ru_*` is invertible).  So it is invertible as soon as `Lu^*g^×C = 0` for every `C`
vanishing on `Y` that is bounded below when `E` is (the fibre of the unit is such a `C`). -/
theorem isIso_upperTimesBaseChange_app_of_isZero (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hvf : IsFlat B S hS v.hom)
    (E : (Spaces.Dqc Z).FullSubcategory)
    (hker : ∀ C : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2,
      IsZero ((pull v).obj C.obj) →
        (DerivedCategoryB.IsBoundedBelow E.obj → DerivedCategoryB.IsBoundedBelow C.obj) →
          IsZero ((quasicoherentDerivedModulePullback u).obj ((upperTimesQ g hg).obj C))) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E) := by
  have hu : IsOpenImmersion B S hS u.hom := isOpenImmersion_of_isPullback _ _ _ sq.flip hv
  have huqc : IsQuasiCompact B S hS u.hom := isQuasiCompact_of_isPullback' sq.flip hvqc
  have hét : IsEtale B S hS v.hom := isEtale_of_isOpenImmersion B S hS hv
  unfold upperTimesBaseChange quasicoherentDerivedRightAdjointBaseChangeMap
  erw [RightAdjointBaseChange.map_app]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_)
  rotate_left
  · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    refine @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ ?_ _
    exact @IsIso.inv_isIso _ _ _ _ _ (isIso_quasicoherentDerivedRightAdjointBaseChange hZ sq
      hg.srcQc hg.srcQs hg.tgtQs hYqc hYqs (torIndependent_of_isFlat g hvf))
  · exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_openAdj_counit u hu huqc) _
  -- `Lu^*g^×` inverts the unit `E ⟶ Rv_*Lv^*E`
  let adjV := squareAdjG hZ (g := v) hg.tgtQs hYqc hYqs
  have := isIso_openAdj_counit v hv hvqc
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v).IsTriangulated :=
    (openAdj v hv hvqc).isTriangulated_leftAdjoint
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) u).IsTriangulated :=
    (openAdj u hu huqc).isTriangulated_leftAdjoint
  have : (quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction hZ g hg.srcQc hg.srcQs hg.tgtQs).isTriangulated_rightAdjoint
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle₁ (adjV.unit.app E)
  -- `C` vanishes on `Y`
  have hCv : IsZero ((quasicoherentDerivedModulePullback v).obj C) := by
    have hT' := (quasicoherentDerivedModulePullback v).map_distinguished _ hT
    refine (Triangle.isZero₁_iff_isIso₂ _ hT').2 ?_
    change IsIso ((quasicoherentDerivedModulePullback v).map (adjV.unit.app E))
    have h := adjV.left_triangle_components E
    have : IsIso (adjV.counit.app ((quasicoherentDerivedModulePullback v).obj E)) :=
      @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_openAdj_counit v hv hvqc) _
    have : IsIso ((quasicoherentDerivedModulePullback v).map (adjV.unit.app E) ≫
        adjV.counit.app ((quasicoherentDerivedModulePullback v).obj E)) := by
      rw [h]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ (adjV.counit.app _)
  -- `C` is bounded below when `E` is: `Rv_*` is left t-exact, `Lv^*` exact (`v` étale)
  have hCb : DerivedCategoryB.IsBoundedBelow E.obj → DerivedCategoryB.IsBoundedBelow C.obj := by
    intro hEb
    have hpush : DerivedCategoryB.IsBoundedBelow
        ((quasicoherentDerivedPushforward B S hS v
          (isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Z.2 hg.tgtQs hYqc v.hom)
          (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs v.hom)).obj
            ((quasicoherentDerivedModulePullback v).obj E)).obj := by
      obtain ⟨n, hn⟩ := (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).1
        (isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale v hét E.obj hEb)
      exact (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2
        ⟨n, isGE_derivedModulePushforward_obj_of_isGE B S hS v _ n hn⟩
    have hTD := (ObjectProperty.ι (Spaces.Dqc Z)).map_distinguished _ hT
    have hinv := inv_rot_of_distTriang _ hTD
    exact DerivedCategoryB.isBoundedBelow_mem_obj₂_of_distinguished _ hinv
      (DerivedCategoryB.isBoundedBelow_shift _ hpush) hEb
  have hZero := hker C ((isZero_iff_isZero_obj _).1 hCv) hCb
  have hT1 := (quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs).map_distinguished
    _ hT
  have hT2 := (quasicoherentDerivedModulePullback u).map_distinguished _ hT1
  exact (Triangle.isZero₁_iff_isIso₂ _ hT2).1 hZero

/-- **Stacks 0A9P (2) for algebraic spaces** (GL26 `lem:neeman188`, second part, case (2), for an
open immersion; Neeman, arXiv:1406.7599, Lemma 5.20 (ii)): in a cartesian square `W = X ×_Z Y`
with `g : X ⟶ Z` proper between Noetherian spaces and `v : Y ⟶ Z` a quasi-compact open immersion,
the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D, `upperTimesBaseChange`) is an
isomorphism for every `E ∈ D^+_qc(Z)`: the fibre of the unit `E ⟶ Rv_*Lv^*E` lies in
`D^+_qc(Z)` and vanishes on `Y`, so `isZero_pull_upperTimes_of_isProper` applies. -/
@[paper GL26 "lem:neeman188" "second part (2), v a quasi-compact open immersion"]
theorem isIso_upperTimesBaseChange_app_of_isOpenImmersion (sq : IsPullback u f g v)
    (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS hZ X.1)
    (hZN : IsNoetherian B S hS hZ Z.1) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hvf : IsFlat B S hS v.hom)
    (E : (Spaces.Dqc Z).FullSubcategory) (hE : DplusQc Z E.obj) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E) :=
  isIso_upperTimesBaseChange_app_of_isZero hZ sq hg hv hvqc hYqc hYqs hvf E fun C hCv hCb =>
    isZero_pull_upperTimes_of_isProper hZ sq hg hgp hXN hZN hv hvqc C ⟨hCb hE.1, C.property⟩ hCv

end Locality

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isZero_pull_of_forall_exists_comp_eq_zero
#print axioms RelativeFM.SpacesVerified.Duality.exists_comp_eq_zero_upperTimes
#print axioms RelativeFM.SpacesVerified.Duality.isZero_pull_upperTimes_of_isProper
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isZero
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion
