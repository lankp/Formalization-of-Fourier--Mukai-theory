/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.Triangulated
import FourierMukai.Prelim.MatesCalculus
import FourierMukai.Prelim.Lemma25
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Transadjunctions and triadjunctions

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Appendix B: Lemma B.4, Lemma B.5, Definition B.6, Lemma B.7 and Lemma B.10, for categories in
arbitrary universes.  The 2-categories `Trans` (Lemma B.2) and `Triang` (Definition B.8) are in
`FourierMukai/Prelim/TransTwoCategory.lean` and `FourierMukai/Prelim/TriangTwoCategory.lean`,
which import this file.

## Main definitions

* `RelativeFM.Trans.IsTransnatural`: transnatural transformations (Definition B.1,
  `def:cat_with_trans`, diagram `diag:transnat`), for categories `C`, `C'` with endofunctors
  `T`, `T'` and 1-morphisms `(F, ξ)`, `ξ : T ⋙ F ≅ F ⋙ T'` (the paper's `ξ : FT ≅ T'F`).
  `RelativeFM.Trans.compIso`, `RelativeFM.Trans.idIso`: composition and identity of 1-morphisms.
* `RelativeFM.Trans.AreMates`, `RelativeFM.Trans.CounitTransnatural`,
  `RelativeFM.Trans.UnitTransnatural`, `RelativeFM.Trans.HomSquare`,
  `RelativeFM.Trans.IsTransAdjunction`: the five conditions of Lemma B.4.
* `RelativeFM.Trans.rightAdjointIso`: the translation isomorphism of the right adjoint
  (Lemma B.5(1)).
* `RelativeFM.IsTrinaturalTriangulated`: trinatural transformations (**Definition B.6**,
  `def:trinat_trans`); `RelativeFM.IsTrinatural` for functors that need not be triangulated.

## Main results

* `RelativeFM.Trans.areMates_tfae_isTransAdjunction`: **Lemma B.4** (`lem:equiv_transadj`), with
  (5) in the form "the unit and the counit are transnatural".  With (5) as an adjunction in the
  2-category `Trans`: `RelativeFM.Trans.areMates_tfae` (`TransTwoCategory.lean`).
* `RelativeFM.Trans.isLeftAdjoint_iff_exists_isTransAdjunction`,
  `RelativeFM.Trans.existsUnique_isTransAdjunction`,
  `RelativeFM.Trans.isEquivalence_iff_exists_isTransnatural`: **Lemma B.5**
  (`lem:adj_and_equiv_in_trans`).
* `RelativeFM.isTrinaturalTriangulated_iff`: **Lemma B.7** (`lem:transnat_is_trinat`),
  from `RelativeFM.isTrinatural_iff` (the functors and the target need not be triangulated);
  `RelativeFM.isTrinatural_tfae`: its comparison with Mathlib's `NatTrans.CommShift` and with
  `RelativeFM.Trinatural`.
* `RelativeFM.isTriangulated_rightAdjoint_and_isTrinatural`,
  `RelativeFM.existsUnique_unitTransnatural`, `RelativeFM.isEquivalence_iff_exists_isTrinatural`:
  **Lemma B.10** (`lem:triadjoint_iff_adjoint`, `lem:triequiv_iff_equiv`); complements in all
  degrees: `RelativeFM.commShiftIso_inv_eq_mate_of_isTrinatural_unit`,
  `RelativeFM.commShift_eq_rightAdjointCommShift_of_isTrinatural_unit`.

## Implementation notes

* The proofs follow the paper: Lemma B.4 (1)–(4) is Lemma 7.4 (`RelativeFM.mate_eq_tfae`) for the
  pair `(ξ, ζ⁻¹)`; in Lemma B.5(1) the right mate of `ξ` is invertible by Lemma 7.11(3)
  (`RelativeFM.isIso_mate_iff_of_isEquivalence`), in Lemma B.5(2) by Lemma 7.11(2); the
  uniqueness in Lemma B.10(1) is Lemma B.4.
* As in the remark after Lemma B.5 in GL26, Lemma B.4 and Lemma B.5(2) are stated for arbitrary
  endofunctors `T`, `T'`; Lemma B.5(1) asks `T`, `T'` to be equivalences.
* An equivalence in `Trans` is rendered by transnatural isomorphisms `𝟭 ≅ F ⋙ G`, `G ⋙ F ≅ 𝟭`;
  the inverse of a transnatural isomorphism is transnatural (`Trans.IsTransnatural.inv`).
* Triangulated categories are Mathlib's pretriangulated categories; the translation is
  `shiftFunctor C (1 : ℤ)`.  A triangulated functor carries a `Functor.CommShift F ℤ`, a
  compatible family of isomorphisms in all degrees; the paper's `ξ` is `F.commShiftIso 1`.  In
  Lemma B.10(1), "`(G, ζ)` is a triangulated functor" therefore needs a whole `CommShift ℤ`
  structure on `G`: it is Mathlib's `Adjunction.rightAdjointCommShift`, and its uniqueness in
  all degrees is the complement named above.
* The "similar statements for left adjoints" of Lemma B.5(1) and Lemma B.10(1) are
  `RelativeFM.Trans.existsUnique_isTransAdjunction_left`,
  `RelativeFM.Trans.isRightAdjoint_iff_exists_isTransAdjunction`,
  `RelativeFM.isTriangulated_leftAdjoint_and_isTrinatural` and
  `RelativeFM.existsUnique_counitTransnatural`.

## References

* E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* J. Lipman, *Notes on derived functors and Grothendieck duality* (2009), §3.3

## Tags

category with translation, transnatural, trinatural, triangulated functor, adjunction, mate
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory Category Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ## Part I: categories with translation -/

namespace Trans

variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']

/-- **Definition B.1(3)** (`def:cat_with_trans`): the compatibility isomorphism of the identity
1-morphism `(𝟭, 1_T)` of a category with translation `(C, T)`. -/
@[paper GL26 "def:cat_with_trans" "(3)"]
def idIso (T : C ⥤ C) : T ⋙ 𝟭 C ≅ 𝟭 C ⋙ T :=
  NatIso.ofComponents (fun c => Iso.refl (T.obj c)) (by intros; simp)

@[simp] lemma idIso_hom_app (T : C ⥤ C) (c : C) : (idIso T).hom.app c = 𝟙 (T.obj c) := rfl

@[simp] lemma idIso_inv_app (T : C ⥤ C) (c : C) : (idIso T).inv.app c = 𝟙 (T.obj c) := rfl

/-- **Definition B.1(4)** (`def:cat_with_trans`): the compatibility isomorphism of the composite
`(G, ζ)(F, ξ) = (GF, ζ_F · Gξ)` of two 1-morphisms of categories with translation. -/
@[paper GL26 "def:cat_with_trans" "(4)"]
def compIso {T : C ⥤ C} {T' : C' ⥤ C'} {T'' : C'' ⥤ C''} {F : C ⥤ C'} {G : C' ⥤ C''}
    (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T'') : T ⋙ (F ⋙ G) ≅ (F ⋙ G) ⋙ T'' :=
  NatIso.ofComponents (fun c => G.mapIso (ξ.app c) ≪≫ ζ.app (F.obj c)) (by
    intro X Y f
    have h₁ := ξ.hom.naturality f
    have h₂ := ζ.hom.naturality (F.map f)
    dsimp at h₁ h₂ ⊢
    rw [← G.map_comp_assoc, h₁, G.map_comp_assoc, h₂, assoc])

@[simp] lemma compIso_hom_app {T : C ⥤ C} {T' : C' ⥤ C'} {T'' : C'' ⥤ C''} {F : C ⥤ C'}
    {G : C' ⥤ C''} (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T'') (c : C) :
    (compIso ξ ζ).hom.app c = G.map (ξ.hom.app c) ≫ ζ.hom.app (F.obj c) := rfl

/-- **Definition B.1(5)** (`def:cat_with_trans`), diagram `diag:transnat`: a **transnatural
transformation** `(F, ξ) ⇒ (G, ζ)` is a natural transformation `α : F ⟶ G` with
`ζ ∘ α_T = T'α ∘ ξ`. -/
@[paper GL26 "def:cat_with_trans" "(5)"]
def IsTransnatural {T : C ⥤ C} {T' : C' ⥤ C'} {F G : C ⥤ C'}
    (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T ⋙ G ≅ G ⋙ T') (α : F ⟶ G) : Prop :=
  ∀ c : C, α.app (T.obj c) ≫ ζ.hom.app c = ξ.hom.app c ≫ T'.map (α.app c)

/-- The inverse of a transnatural isomorphism is transnatural; so transnatural isomorphisms
are the 2-isomorphisms of `Trans`. -/
lemma IsTransnatural.inv {T : C ⥤ C} {T' : C' ⥤ C'} {F G : C ⥤ C'}
    {ξ : T ⋙ F ≅ F ⋙ T'} {ζ : T ⋙ G ≅ G ⋙ T'} {e : F ≅ G}
    (h : IsTransnatural ξ ζ e.hom) : IsTransnatural ζ ξ e.inv := by
  intro c
  have hc := h c
  rw [← cancel_epi (e.hom.app (T.obj c)), e.hom_inv_id_app_assoc, reassoc_of% hc,
    ← T'.map_comp, e.hom_inv_id_app, T'.map_id, comp_id]

section B4

variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T)

/-- Condition (1) of Lemma B.4: `(ξ, ζ⁻¹)` are mates for the square with `T`, `T'` as
horizontal edges and `F ⊣ G` on both vertical sides.  `RelativeFM.mate` is Mathlib's
`mateEquiv` (`mate_eq_mateEquiv`). -/
def AreMates : Prop := mate adj adj ξ.hom = ζ.inv

/-- Condition (2) of Lemma B.4: the counit `ε : (F, ξ)(G, ζ) ⇒ 1_{(C', T')}` is
transnatural. -/
def CounitTransnatural : Prop := IsTransnatural (compIso ζ ξ) (idIso T') adj.counit

/-- Condition (3) of Lemma B.4: the unit `η : 1_{(C, T)} ⇒ (G, ζ)(F, ξ)` is transnatural. -/
def UnitTransnatural : Prop := IsTransnatural (idIso T) (compIso ξ ζ) adj.unit

/-- Condition (4) of Lemma B.4: the square of Hom-sets
`C'(Fc, d) ≅ C(c, Gd)`, `C'(FTc, T'd) ≅ C(Tc, GT'd)` with vertical maps `ξ_c^* ∘ T'` and
`ζ⁻¹_{d,*} ∘ T` commutes. -/
def HomSquare : Prop :=
  ∀ (c : C) (d : C') (f : F.obj c ⟶ d),
    T.map (adj.homEquiv c d f) ≫ ζ.inv.app d =
      adj.homEquiv (T.obj c) (T'.obj d) (ξ.hom.app c ≫ T'.map f)

/-- Condition (5) of Lemma B.4, unit/counit form: `η` and `ε` are 2-cells of `Trans`.
Since 2-cells of `Trans` are composed as in `Cat` (Lemma B.2), the triangle identities in
`Trans` are those of `adj`; `Trans.isTransAdjunction_iff` (`Prelim/TransTwoCategory.lean`)
proves that this is equivalent to `(F, ξ) ⊣ (G, ζ)` being an adjunction in the bicategory
`Trans` with unit `η` and counit `ε`. -/
def IsTransAdjunction : Prop := UnitTransnatural adj ξ ζ ∧ CounitTransnatural adj ξ ζ

/-- Condition (2) of Lemma B.4 is condition (2) of Lemma 7.4 (`lem:morph_adj`) for the pair
`(ξ, ζ⁻¹)`: the square `ε T' ∘ F ζ⁻¹ = T' ε ∘ ξ G`. -/
lemma counitTransnatural_iff_counitSquare :
    CounitTransnatural adj ξ ζ ↔ CounitSquare adj adj ξ.hom ζ.inv := by
  have key (d : C') : adj.counit.app (T'.obj d) =
      F.map (ζ.hom.app d) ≫ ξ.hom.app (G.obj d) ≫ T'.map (adj.counit.app d) ↔
        ξ.hom.app (G.obj d) ≫ T'.map (adj.counit.app d) =
          F.map (ζ.inv.app d) ≫ adj.counit.app (T'.obj d) :=
    eq_comm.trans (Iso.eq_inv_comp (F.mapIso (ζ.app d))).symm
  rw [CounitSquare, NatTrans.ext_iff, funext_iff]
  refine forall_congr' fun d => ?_
  simpa [CounitTransnatural, IsTransnatural] using key d

/-- Condition (3) of Lemma B.4 is condition (3) of Lemma 7.4 (`lem:morph_adj`) for the pair
`(ξ, ζ⁻¹)`: the square `G ξ ∘ η T = ζ⁻¹ F ∘ T η`. -/
lemma unitTransnatural_iff_unitSquare :
    UnitTransnatural adj ξ ζ ↔ UnitSquare adj adj ξ.hom ζ.inv := by
  have key (c : C) : adj.unit.app (T.obj c) ≫ G.map (ξ.hom.app c) ≫ ζ.hom.app (F.obj c) =
      T.map (adj.unit.app c) ↔ adj.unit.app (T.obj c) ≫ G.map (ξ.hom.app c) =
        T.map (adj.unit.app c) ≫ ζ.inv.app (F.obj c) := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (ζ.app (F.obj c))).symm
  rw [UnitSquare, NatTrans.ext_iff, funext_iff]
  refine forall_congr' fun c => ?_
  simpa [UnitTransnatural, IsTransnatural, eq_comm] using key c

/-- Condition (4) of Lemma B.4 is condition (4) of Lemma 7.4 (`lem:morph_adj`) for the pair
`(ξ, ζ⁻¹)`. -/
lemma homSquare_iff_homLadder :
    HomSquare adj ξ ζ ↔ HomLadder adj adj ξ.hom ζ.inv :=
  forall₃_congr fun _ _ _ => eq_comm

/-- **Lemma B.4** (`lem:equiv_transadj`).  Let `(F, ξ) : (C, T) → (C', T')` and
`(G, ζ) : (C', T') → (C, T)` be 1-morphisms of categories with translation and `adj : F ⊣ G`
an adjunction in `Cat`.  The following are equivalent:
(1) `(ξ, ζ⁻¹)` are mates; (2) the counit is transnatural; (3) the unit is transnatural;
(4) the Hom-set square commutes; (5) `(F, ξ) ⊣ (G, ζ)` in `Trans` with the same unit and
counit, here in the unit/counit form `IsTransAdjunction` (equivalent to an adjunction in
the bicategory `Trans` by `Trans.isTransAdjunction_iff`; the TFAE with that form of (5) is
`Trans.areMates_tfae`).  As in the paper, the equivalence of (1)–(4) is Lemma 7.4
(`lem:morph_adj`, `mate_eq_tfae`) for the pair `(ξ, ζ⁻¹)`.  `T` and `T'` are arbitrary
endofunctors (GL26, the remark after Lemma B.5), and the categories are in arbitrary
universes. -/
@[paper GL26 "lem:equiv_transadj" "unit and counit transnatural, any universes"]
theorem areMates_tfae_isTransAdjunction :
    List.TFAE [AreMates adj ξ ζ, CounitTransnatural adj ξ ζ, UnitTransnatural adj ξ ζ,
      HomSquare adj ξ ζ, IsTransAdjunction adj ξ ζ] := by
  have h := mate_eq_tfae adj adj ξ.hom ζ.inv
  tfae_have 1 ↔ 2 := (h.out 1 2).trans (counitTransnatural_iff_counitSquare adj ξ ζ).symm
  tfae_have 1 ↔ 3 := (h.out 1 3).trans (unitTransnatural_iff_unitSquare adj ξ ζ).symm
  tfae_have 1 ↔ 4 := (h.out 1 4).trans (homSquare_iff_homLadder adj ξ ζ).symm
  tfae_have 5 → 3 := And.left
  tfae_have 3 → 5 := fun h₃ => ⟨h₃, tfae_1_iff_2.1 (tfae_1_iff_3.2 h₃)⟩
  tfae_finish

/-- Under the conditions of Lemma B.4, `ζ` is determined by `ξ`: `ζ⁻¹` is the mate of `ξ`.
(Uniqueness half of Lemma B.5(1).) -/
lemma inv_eq_mate_of_isTransAdjunction (h : IsTransAdjunction adj ξ ζ) :
    ζ.inv = mate adj adj ξ.hom := by
  have h₁ : AreMates adj ξ ζ := ((areMates_tfae_isTransAdjunction adj ξ ζ).out 5 1).1 h
  exact h₁.symm

end B4

section B5

variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T')

/-- If `T` and `T'` are equivalences and `ξ` is an isomorphism, then the right mate
`T G ⟶ G T'` of `ξ` is an isomorphism: Lemma 7.11(3)
(`lem:when_mate_correspondence_preserves_isos`, `isIso_mate_iff_of_isEquivalence`), as in the
paper's proof of Lemma B.5(1). -/
lemma isIso_mate [T.IsEquivalence] [T'.IsEquivalence] : IsIso (mate adj adj ξ.hom) :=
  (isIso_mate_iff_of_isEquivalence adj adj ξ.hom).2 inferInstance

/-- The translation isomorphism `ζ : G T' ≅ T G` of the right adjoint, defined as the inverse
of the mate of `ξ` (GL26, proof of Lemma B.5(1)). -/
noncomputable def rightAdjointIso [T.IsEquivalence] [T'.IsEquivalence] : T' ⋙ G ≅ G ⋙ T :=
  haveI := isIso_mate adj ξ
  (asIso (mate adj adj ξ.hom)).symm

/-- **Lemma B.5(1)** (`lem:adj_in_trans`).  Let `(F, ξ) : (C, T) → (C', T')` be a
1-morphism of categories with translation (`T`, `T'` autoequivalences) and `adj : F ⊣ G` an
adjunction in `Cat`.  There is a unique `ζ : G T' ≅ T G` such that `η` and `ε` are
transnatural, i.e. `(F, ξ) ⊣ (G, ζ)` in `Trans` with unit and counit those of `adj`.  It is
`rightAdjointIso adj ξ`, the inverse of the mate of `ξ`. -/
@[paper GL26 "lem:adj_in_trans" "(uniqueness)"]
theorem existsUnique_isTransAdjunction [T.IsEquivalence] [T'.IsEquivalence] :
    ∃! ζ : T' ⋙ G ≅ G ⋙ T, IsTransAdjunction adj ξ ζ := by
  refine ⟨rightAdjointIso adj ξ, ?_, fun ζ hζ => ?_⟩
  · have h1 : AreMates adj ξ (rightAdjointIso adj ξ) := rfl
    have := areMates_tfae_isTransAdjunction adj ξ (rightAdjointIso adj ξ)
    exact (this.out 1 5).1 h1
  · have h := inv_eq_mate_of_isTransAdjunction adj ξ ζ hζ
    ext1
    rw [← Iso.inv_eq_inv]
    exact h

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), first sentence: `F` has a right adjoint
in `Cat` if and only if `(F, ξ)` has a right adjoint in `Trans`. -/
@[paper GL26 "lem:adj_in_trans"]
theorem isLeftAdjoint_iff_exists_isTransAdjunction [T.IsEquivalence] [T'.IsEquivalence] :
    F.IsLeftAdjoint ↔
      ∃ (G : C' ⥤ C) (ζ : T' ⋙ G ≅ G ⋙ T) (adj : F ⊣ G), IsTransAdjunction adj ξ ζ := by
  constructor
  · intro _
    let adj := Adjunction.ofIsLeftAdjoint F
    obtain ⟨ζ, hζ, -⟩ := existsUnique_isTransAdjunction adj ξ
    exact ⟨_, ζ, adj, hζ⟩
  · rintro ⟨G, -, adj, -⟩
    exact adj.isLeftAdjoint

/-- **Lemma B.5(2)** (`lem:equiv_in_trans`).  `F` is an equivalence in `Cat` if and
only if `(F, ξ)` is an equivalence in `Trans`: there are `(G, ζ)` and transnatural
isomorphisms `𝟭 ≅ (G, ζ)(F, ξ)` and `(F, ξ)(G, ζ) ≅ 𝟭`.
  As in the remark after the proof in GL26, `T` and `T'` are
arbitrary endofunctors: the right mate of `ξ` is an isomorphism by Lemma 7.11(2)
(`lem:when_mate_correspondence_preserves_isos`, `RelativeFM.isIso_mate`). -/
@[paper GL26 "lem:equiv_in_trans"]
theorem isEquivalence_iff_exists_isTransnatural :
    F.IsEquivalence ↔
      ∃ (G : C' ⥤ C) (ζ : T' ⋙ G ≅ G ⋙ T) (u : 𝟭 C ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 C'),
        IsTransnatural (idIso T) (compIso ξ ζ) u.hom ∧
          IsTransnatural (compIso ζ ξ) (idIso T') v.hom := by
  constructor
  · intro _
    let adj : F ⊣ F.inv := F.asEquivalence.toAdjunction
    have : IsIso adj.unit := inferInstanceAs (IsIso F.asEquivalence.unitIso.hom)
    have : IsIso adj.counit := inferInstanceAs (IsIso F.asEquivalence.counitIso.hom)
    have := RelativeFM.isIso_mate adj adj ξ.hom
    let ζ : T' ⋙ F.inv ≅ F.inv ⋙ T := (asIso (mate adj adj ξ.hom)).symm
    have h1 : AreMates adj ξ ζ := rfl
    have h5 := ((areMates_tfae_isTransAdjunction adj ξ ζ).out 1 5).1 h1
    exact ⟨F.inv, ζ, F.asEquivalence.unitIso, F.asEquivalence.counitIso, h5.1, h5.2⟩
  · rintro ⟨G, -, u, v, -, -⟩
    exact (CategoryTheory.Equivalence.mk F G u v).isEquivalence_functor

end B5

section B5Left

variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), "there is a similar statement for left adjoints": let
`(G, ζ) : (C', T') → (C, T)` be a 1-morphism of categories with translation (`T`, `T'`
autoequivalences) and `adj : F ⊣ G` an adjunction in `Cat`.  There is a unique
`ξ : F T ≅ T' F` such that `η` and `ε` are transnatural, i.e. `(F, ξ) ⊣ (G, ζ)` in `Trans`.
By duality: `ξ` is the left mate of `ζ⁻¹`, an isomorphism by Lemma 7.11(3)
(`isIso_mate_iff_of_isEquivalence`), and uniqueness is Lemma B.4. -/
@[paper GL26 "lem:adj_in_trans" "(left adjoints, uniqueness)"]
theorem existsUnique_isTransAdjunction_left [T.IsEquivalence] [T'.IsEquivalence] :
    ∃! ξ : T ⋙ F ≅ F ⋙ T', IsTransAdjunction adj ξ ζ := by
  let α : T ⋙ F ⟶ F ⋙ T' := (mateEquiv adj adj).symm ζ.inv
  have hα : mate adj adj α = ζ.inv := (mateEquiv adj adj).apply_symm_apply ζ.inv
  have : IsIso (mate adj adj α) := hα ▸ inferInstance
  have : IsIso α := (isIso_mate_iff_of_isEquivalence adj adj α).1 inferInstance
  refine ⟨asIso α, ((areMates_tfae_isTransAdjunction adj (asIso α) ζ).out 1 5).1 hα,
    fun ξ hξ => ?_⟩
  have h : AreMates adj ξ ζ := ((areMates_tfae_isTransAdjunction adj ξ ζ).out 5 1).1 hξ
  ext1
  exact (mateEquiv adj adj).injective (h.trans hα.symm)

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), for left adjoints, first sentence: `G` has a left
adjoint in `Cat` if and only if `(G, ζ)` has a left adjoint in `Trans`. -/
@[paper GL26 "lem:adj_in_trans" "(left adjoints)"]
theorem isRightAdjoint_iff_exists_isTransAdjunction [T.IsEquivalence] [T'.IsEquivalence] :
    G.IsRightAdjoint ↔
      ∃ (F : C ⥤ C') (ξ : T ⋙ F ≅ F ⋙ T') (adj : F ⊣ G), IsTransAdjunction adj ξ ζ := by
  constructor
  · intro _
    obtain ⟨ξ, hξ, -⟩ := existsUnique_isTransAdjunction_left (Adjunction.ofIsRightAdjoint G) ζ
    exact ⟨_, ξ, _, hξ⟩
  · rintro ⟨F, -, adj, -⟩
    exact adj.isRightAdjoint

end B5Left

end Trans

/-! ## Part II: triangulated categories -/

section ShiftDegreeOne

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasShift C ℤ] [HasShift D ℤ]
  {F₁ F₂ : C ⥤ D} [F₁.CommShift ℤ] [F₂.CommShift ℤ] (τ : F₁ ⟶ F₂)

omit [HasShift C ℤ] [HasShift D ℤ] [F₁.CommShift ℤ] [F₂.CommShift ℤ] in
/-- Two natural transformations agreeing at an object agree at every isomorphic object. -/
lemma app_eq_app_of_iso {P Q : C ⥤ D} (α β : P ⟶ Q) {X Y : C} (e : X ≅ Y)
    (h : α.app X = β.app X) : α.app Y = β.app Y := by
  rw [← cancel_epi (P.map e.hom), α.naturality, β.naturality, h]

/-- Compatibility of `τ` with the shift by `a` implies compatibility with the shift by `-a`. -/
lemma commShiftCore_of_add_eq_zero {a b : ℤ} (h : a + b = 0)
    (ha : NatTrans.CommShiftCore τ a) : NatTrans.CommShiftCore τ b := by
  have hX : ∀ X : C, (F₁.commShiftIso b).hom.app (X⟦a⟧) ≫ (τ.app (X⟦a⟧))⟦b⟧' =
      τ.app (X⟦a⟧⟦b⟧) ≫ (F₂.commShiftIso b).hom.app (X⟦a⟧) := by
    intro X
    rw [← cancel_mono (((F₂.commShiftIso a).hom.app X)⟦b⟧' ≫
      (shiftFunctorCompIsoId D a b h).hom.app (F₂.obj X))]
    rw [assoc, assoc, ← F₂.map_shiftFunctorCompIsoId_hom_app X a b h,
      ← τ.naturality, ← (shiftFunctor D b).map_comp_assoc,
      ← NatTrans.CommShiftCore.shift_app_comm τ ha X, (shiftFunctor D b).map_comp_assoc]
    have hn := (shiftFunctorCompIsoId D a b h).hom.naturality (τ.app X)
    dsimp at hn
    rw [hn, F₁.map_shiftFunctorCompIsoId_hom_app X a b h, assoc, assoc]
    rfl
  refine ⟨?_⟩
  ext Y
  have hba : b + a = 0 := by omega
  refine app_eq_app_of_iso _ _ ((shiftFunctorCompIsoId C b a hba).app Y) ?_
  exact hX (Y⟦b⟧)

/-- A natural transformation between functors commuting with the shift by `ℤ` is compatible
with all shifts as soon as it is compatible with the shift by `1`. -/
lemma natTransCommShift_of_one (h1 : NatTrans.CommShiftCore τ (1 : ℤ)) :
    NatTrans.CommShift τ ℤ := by
  have hm1 := commShiftCore_of_add_eq_zero τ (by norm_num : (1 : ℤ) + -1 = 0) h1
  refine NatTrans.CommShift.of_core (fun n => ?_)
  induction n using Int.induction_on with
  | zero => exact NatTrans.CommShiftCore.zero ℤ
  | succ i hi => exact hi.add h1
  | pred i hi => rw [sub_eq_add_neg]; exact hi.add hm1

end ShiftDegreeOne

section Triangulated

open Limits Pretriangulated

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A **trinatural transformation** `(F, ξ) ⇒ (G, ζ)` (GL26, **Definition B.6**,
`def:trinat_trans`, diagram `diag:trinat`): a family of morphisms `η A : F A ⟶ G A`, not
assumed natural, such that for every distinguished triangle `A → B → C → A⟦1⟧` the ladder
between its images under `F` and `G` commutes; the last maps of the rungs are
`F h ≫ ξ_A` and `G h ≫ ζ_A`, with `ξ = F.commShiftIso 1`, `ζ = G.commShiftIso 1`.
This is the definition for functors of categories with translation out of a triangulated
category; the definition of the paper, for triangulated functors between triangulated
categories, is `IsTrinaturalTriangulated`. -/
@[paper GL26 "def:trinat_trans" "functors of categories with translation, source triangulated"]
def IsTrinatural (F G : C ⥤ D) [F.CommShift ℤ] [G.CommShift ℤ]
    (η : ∀ A : C, F.obj A ⟶ G.obj A) : Prop :=
  ∀ T ∈ distTriang C,
    F.map T.mor₁ ≫ η T.obj₂ = η T.obj₁ ≫ G.map T.mor₁ ∧
    F.map T.mor₂ ≫ η T.obj₃ = η T.obj₂ ≫ G.map T.mor₂ ∧
    (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ (η T.obj₁)⟦(1 : ℤ)⟧' =
      η T.obj₃ ≫ G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁

/-- **Definition B.6** (`def:trinat_trans`).  Let `(F, ξ), (G, ζ) : (D, T) → (D', T')` be
triangulated functors between triangulated categories.  A **trinatural transformation**
`(F, ξ) ⇒ (G, ζ)` is, for each object `A`, a morphism `η A : F A ⟶ G A` such that for every
distinguished triangle `A → B → C → T A` the diagram `diag:trinat` commutes (`IsTrinatural`,
where `ξ = F.commShiftIso 1` and `ζ = G.commShiftIso 1`). -/
@[paper GL26 "def:trinat_trans"]
abbrev IsTrinaturalTriangulated [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F G : C ⥤ D) [F.CommShift ℤ]
    [G.CommShift ℤ] [_hF : F.IsTriangulated] [_hG : G.IsTriangulated]
    (η : ∀ A : C, F.obj A ⟶ G.obj A) : Prop :=
  IsTrinatural F G η

section B7

variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]

/-- **Lemma B.7** (`lem:transnat_is_trinat`) for functors of categories with translation out
of a triangulated category: a family `η A : F A ⟶ G A` is a trinatural transformation
`(F, ξ) ⇒ (G, ζ)` if and only if it is a transnatural transformation, i.e. natural and
compatible with `ξ = F.commShiftIso 1` and `ζ = G.commShiftIso 1` (`ζ ∘ η_T = T η ∘ ξ`).  Here
`F`, `G` are not assumed triangulated, and only the source category is triangulated; the
statement of the paper is `isTrinaturalTriangulated_iff`. -/
@[paper GL26 "lem:transnat_is_trinat"
  "functors of categories with translation, source triangulated"]
theorem isTrinatural_iff (η : ∀ A : C, F.obj A ⟶ G.obj A) :
    IsTrinatural F G η ↔
      (∀ ⦃A B : C⦄ (f : A ⟶ B), F.map f ≫ η B = η A ≫ G.map f) ∧
        ∀ A : C, η (A⟦(1 : ℤ)⟧) ≫ (G.commShiftIso (1 : ℤ)).hom.app A =
          (F.commShiftIso (1 : ℤ)).hom.app A ≫ (η A)⟦(1 : ℤ)⟧' := by
  constructor
  · intro h
    refine ⟨fun A B f => ?_, fun A => ?_⟩
    · obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle f
      exact (h _ hT).1
    · have h3 : (F.map (𝟙 (A⟦(1 : ℤ)⟧)) ≫ (F.commShiftIso (1 : ℤ)).hom.app A) ≫
          (η A)⟦(1 : ℤ)⟧' =
          η (A⟦(1 : ℤ)⟧) ≫ G.map (𝟙 (A⟦(1 : ℤ)⟧)) ≫ (G.commShiftIso (1 : ℤ)).hom.app A :=
        (h _ (contractible_distinguished₂ A)).2.2
      rw [F.map_id, G.map_id, id_comp, id_comp] at h3
      exact h3.symm
  · rintro ⟨hnat, hsh⟩ T _
    refine ⟨hnat _, hnat _, ?_⟩
    rw [assoc, ← hsh, reassoc_of% (hnat T.mor₃)]

/-- **Lemma B.7** (`lem:transnat_is_trinat`).  Let `(F, ξ), (G, ζ) : (D, T) → (D', T')` be
triangulated functors between triangulated categories.  A collection of morphisms
`η A : F A ⟶ G A` defines a trinatural transformation `(F, ξ) ⇒ (G, ζ)` if and only if it
defines a transnatural transformation `(F, ξ) ⇒ (G, ζ)`: it is natural and compatible with
`ξ = F.commShiftIso 1` and `ζ = G.commShiftIso 1` (`ζ ∘ η_T = T η ∘ ξ`).  A corollary of
`isTrinatural_iff`, which does not use that `F`, `G` and the target are triangulated. -/
@[paper GL26 "lem:transnat_is_trinat"]
theorem isTrinaturalTriangulated_iff [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [F.IsTriangulated] [G.IsTriangulated] (η : ∀ A : C, F.obj A ⟶ G.obj A) :
    IsTrinaturalTriangulated F G η ↔
      (∀ ⦃A B : C⦄ (f : A ⟶ B), F.map f ≫ η B = η A ≫ G.map f) ∧
        ∀ A : C, η (A⟦(1 : ℤ)⟧) ≫ (G.commShiftIso (1 : ℤ)).hom.app A =
          (F.commShiftIso (1 : ℤ)).hom.app A ≫ (η A)⟦(1 : ℤ)⟧' :=
  isTrinatural_iff η

/-- A natural transformation compatible with the shifts (Mathlib's `NatTrans.CommShift`) is
trinatural. -/
lemma isTrinatural_of_commShift (α : F ⟶ G) [NatTrans.CommShift α ℤ] :
    IsTrinatural F G α.app :=
  (isTrinatural_iff α.app).2 ⟨fun _ _ f => α.naturality f,
    fun X => (NatTrans.shift_app_comm α (1 : ℤ) X).symm⟩

/-- A trinatural natural transformation is compatible with all shifts. -/
lemma commShift_of_isTrinatural (α : F ⟶ G) (h : IsTrinatural F G α.app) :
    NatTrans.CommShift α ℤ := by
  have h1 := ((isTrinatural_iff α.app).1 h).2
  refine natTransCommShift_of_one α ⟨?_⟩
  ext X
  exact (h1 X).symm

/-- The inverse of a trinatural isomorphism is trinatural: trinatural isomorphisms are the
2-isomorphisms of `Triang`. -/
lemma IsTrinatural.inv (e : F ≅ G) (h : IsTrinatural F G e.hom.app) :
    IsTrinatural G F e.inv.app := by
  have := commShift_of_isTrinatural e.hom h
  exact isTrinatural_of_commShift e.inv

variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [Preadditive D] in
/-- **Lemma B.7** (`lem:transnat_is_trinat`) for a natural transformation `α : F ⟶ G` of
triangulated functors, compared with the other renderings in the repository and Mathlib:
(1) `α` is trinatural (Definition B.6); (2) `α` is transnatural for the degree-1
translation isomorphisms (Definition B.1(5)); (3) Mathlib's `NatTrans.CommShift α ℤ`
(compatibility with the shift in every degree); (4) `α` underlies a
`RelativeFM.Trinatural F G`.  (3) ⇒ (4) is `Trinatural.ofNatTrans`. -/
@[paper GL26 "lem:transnat_is_trinat" "for a natural transformation"]
theorem isTrinatural_tfae (α : F ⟶ G) :
    List.TFAE [IsTrinatural F G α.app,
      Trans.IsTransnatural (F.commShiftIso (1 : ℤ)) (G.commShiftIso (1 : ℤ)) α,
      NatTrans.CommShift α ℤ, ∃ t : Trinatural F G, t.toNatTrans = α] := by
  tfae_have 1 ↔ 2 := by
    rw [isTrinatural_iff]
    exact ⟨fun h => h.2, fun h => ⟨fun _ _ f => α.naturality f, h⟩⟩
  tfae_have 1 → 3 := commShift_of_isTrinatural α
  tfae_have 3 → 1 := fun _ => isTrinatural_of_commShift α
  tfae_have 3 → 4 := fun _ => ⟨Trinatural.ofNatTrans α, rfl⟩
  tfae_have 4 → 2 := by
    rintro ⟨t, rfl⟩ X
    exact (t.comm_shift X 1).symm
  tfae_finish

end B7

section B10

variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), existence.  Let `F` be a triangulated
functor and `adj : F ⊣ G` an adjunction in `Cat`.  With the translation structure
`adj.rightAdjointCommShift ℤ` of Mathlib on `G`, the functor `G` is triangulated (Mathlib's
`Adjunction.isTriangulated_rightAdjoint`; the paper cites Lipman, (3.3.8)), `adj` is an
adjunction of triangulated functors (`Adjunction.IsTriangulated`), and the unit and counit are
trinatural (Lemma B.7); so `(F, ξ) ⊣ (G, ζ)` in `Triang`.  That the degree-one translation
isomorphism of this structure is the unique `ζ` of the paper's statement is
`existsUnique_unitTransnatural`. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(existence)"]
theorem isTriangulated_rightAdjoint_and_isTrinatural :
    letI := adj.rightAdjointCommShift ℤ
    G.IsTriangulated ∧ adj.IsTriangulated ∧
      IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  exact ⟨inferInstance, Adjunction.IsTriangulated.mk' adj, isTrinatural_of_commShift _,
    isTrinatural_of_commShift _⟩

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] in
/-- If the unit of `adj : F ⊣ G` is trinatural for `CommShift ℤ` structures on `F` and `G`, it is
transnatural for the translation isomorphisms `F.commShiftIso n`, `G.commShiftIso n` of every
degree `n` (condition (3) of Lemma B.4). -/
lemma unitTransnatural_commShiftIso [G.CommShift ℤ]
    (hη : IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app) (n : ℤ) :
    Trans.UnitTransnatural adj (F.commShiftIso n) (G.commShiftIso n) := by
  have := commShift_of_isTrinatural _ hη
  intro X
  have := NatTrans.shift_app_comm adj.unit n X
  simp only [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app,
    Functor.id_obj, Functor.comp_obj, id_comp] at this
  simpa using this.symm

omit [HasZeroObject C] [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [F.IsTriangulated] in
/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), uniqueness: for an adjunction `F ⊣ G` in
`Cat` with unit `η`, where `(F, ξ)` is a functor of categories with translation, there is a
unique natural isomorphism `ζ : G T ≅ T G` such that `η` is transnatural.  The proof is the
paper's: `ζ` is the isomorphism of Lemma B.5(1) (`Trans.existsUnique_isTransAdjunction`), and if
`η` is transnatural for `ζ'`, then by Lemma B.4 (`Trans.areMates_tfae_isTransAdjunction`) both
`(ξ, ζ'⁻¹)` and `(ξ, ζ⁻¹)` are mates, so `ζ' = ζ`.  By `unitTransnatural_commShiftIso` and
`isTriangulated_rightAdjoint_and_isTrinatural`, this `ζ` is the translation isomorphism of the
triangulated structure of `G`. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(uniqueness)"]
theorem existsUnique_unitTransnatural :
    ∃! ζ : shiftFunctor D (1 : ℤ) ⋙ G ≅ G ⋙ shiftFunctor C (1 : ℤ),
      Trans.UnitTransnatural adj (F.commShiftIso (1 : ℤ)) ζ := by
  obtain ⟨ζ, hζ, -⟩ := Trans.existsUnique_isTransAdjunction adj (F.commShiftIso (1 : ℤ))
  refine ⟨ζ, hζ.1, fun ζ' hζ' => ?_⟩
  have h : Trans.AreMates adj (F.commShiftIso (1 : ℤ)) ζ :=
    ((Trans.areMates_tfae_isTransAdjunction adj _ ζ).out 3 1).1 hζ.1
  have h' : Trans.AreMates adj (F.commShiftIso (1 : ℤ)) ζ' :=
    ((Trans.areMates_tfae_isTransAdjunction adj _ ζ').out 3 1).1 hζ'
  ext1
  rw [← Iso.inv_eq_inv]
  exact h'.symm.trans h

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] in
/-- Complement to **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`): the translation isomorphism
of the right adjoint is the one of Lemma B.5 in every degree: if the unit is trinatural then
`(G.commShiftIso n)⁻¹` is the mate of `F.commShiftIso n` (Lemma B.4, (3) ⇒ (1)). -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "the mate in all degrees"]
theorem commShiftIso_inv_eq_mate_of_isTrinatural_unit [G.CommShift ℤ]
    (hη : IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app) (n : ℤ) :
    (G.commShiftIso n).inv = mate adj adj (F.commShiftIso n).hom := by
  have h : Trans.AreMates adj (F.commShiftIso n) (G.commShiftIso n) :=
    ((Trans.areMates_tfae_isTransAdjunction adj (F.commShiftIso n)
      (G.commShiftIso n)).out 3 1).1 (unitTransnatural_commShiftIso adj hη n)
  exact h.symm

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] in
/-- Complement to **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), uniqueness in all degrees:
any `CommShift ℤ` structure on the right adjoint `G` for which the unit is trinatural is Mathlib's
`adj.rightAdjointCommShift ℤ` (the paper's uniqueness, `existsUnique_unitTransnatural`, concerns
the translation isomorphism of degree one). -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "uniqueness in all degrees"]
theorem commShift_eq_rightAdjointCommShift_of_isTrinatural_unit [inst : G.CommShift ℤ]
    (hη : IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app) :
    inst = adj.rightAdjointCommShift ℤ := by
  have := commShift_of_isTrinatural _ hη
  have : adj.CommShift ℤ := Adjunction.CommShift.mk' adj ℤ inferInstance
  have key : ∀ n : ℤ, G.commShiftIso n = Adjunction.RightAdjointCommShift.iso adj n := by
    intro n
    refine Adjunction.CommShift.compatibilityUnit_unique_right adj (F.commShiftIso n) _ _
      (fun X => ?_) (Adjunction.RightAdjointCommShift.compatibilityUnit_iso adj n)
    rw [← adj.unit_app_commShiftIso_hom_app ℤ n X, Functor.commShiftIso_comp_hom_app]
  revert key
  cases inst with
  | mk f h0 hadd =>
    intro key
    unfold Adjunction.rightAdjointCommShift
    congr 1
    funext n
    exact key n

/-- **Lemma B.10(2)** (`lem:triequiv_iff_equiv`).  A triangulated functor `F` is an
equivalence in `Cat` if and only if it is an equivalence in `Triang`: there are a
triangulated functor `G` and trinatural isomorphisms `𝟭 ≅ F ⋙ G`, `G ⋙ F ≅ 𝟭`. -/
@[paper GL26 "lem:triequiv_iff_equiv"]
theorem isEquivalence_iff_exists_isTrinatural :
    F.IsEquivalence ↔
      ∃ (G : D ⥤ C) (_ : G.CommShift ℤ), G.IsTriangulated ∧
        ∃ (u : 𝟭 C ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 D),
          IsTrinatural (𝟭 C) (F ⋙ G) u.hom.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) v.hom.app := by
  constructor
  · intro _
    let adj : F ⊣ F.inv := F.asEquivalence.toAdjunction
    obtain ⟨h1, -, h3, h4⟩ := isTriangulated_rightAdjoint_and_isTrinatural adj
    exact ⟨F.inv, adj.rightAdjointCommShift ℤ, h1, F.asEquivalence.unitIso,
      F.asEquivalence.counitIso, h3, h4⟩
  · rintro ⟨G, _, _, u, v, -, -⟩
    exact (CategoryTheory.Equivalence.mk F G u v).isEquivalence_functor

end B10

section B10Left

variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.CommShift ℤ] [G.IsTriangulated]

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", existence.  Let `G` be a triangulated functor and `adj : F ⊣ G` an adjunction in
`Cat`.  With the translation structure `adj.leftAdjointCommShift ℤ` of Mathlib on `F`, the
functor `F` is triangulated (Mathlib's `Adjunction.isTriangulated_leftAdjoint`), `adj` is an
adjunction of triangulated functors, and the unit and counit are trinatural (Lemma B.7); so
`(F, ξ) ⊣ (G, ζ)` in `Triang`. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, existence)"]
theorem isTriangulated_leftAdjoint_and_isTrinatural :
    letI := adj.leftAdjointCommShift ℤ
    F.IsTriangulated ∧ adj.IsTriangulated ∧
      IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  exact ⟨inferInstance, Adjunction.IsTriangulated.mk' adj, isTrinatural_of_commShift _,
    isTrinatural_of_commShift _⟩

omit [HasZeroObject C] [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [G.IsTriangulated] in
/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", uniqueness: for an adjunction `F ⊣ G` in `Cat` with counit `ε`, where `(G, ζ)` is a
functor of categories with translation, there is a unique natural isomorphism `ξ : F T ≅ T F`
such that `ε` is transnatural (the dual of the transnaturality of `η` in the statement for
right adjoints; by Lemma B.4 the two are equivalent).  By duality: `ξ` is the isomorphism of
Lemma B.5(1) for left adjoints (`Trans.existsUnique_isTransAdjunction_left`), and uniqueness is
Lemma B.4. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, uniqueness)"]
theorem existsUnique_counitTransnatural :
    ∃! ξ : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ),
      Trans.CounitTransnatural adj ξ (G.commShiftIso (1 : ℤ)) := by
  obtain ⟨ξ, hξ, -⟩ := Trans.existsUnique_isTransAdjunction_left adj (G.commShiftIso (1 : ℤ))
  refine ⟨ξ, hξ.2, fun ξ' hξ' => ?_⟩
  have h : Trans.AreMates adj ξ (G.commShiftIso (1 : ℤ)) :=
    ((Trans.areMates_tfae_isTransAdjunction adj ξ _).out 2 1).1 hξ.2
  have h' : Trans.AreMates adj ξ' (G.commShiftIso (1 : ℤ)) :=
    ((Trans.areMates_tfae_isTransAdjunction adj ξ' _).out 2 1).1 hξ'
  ext1
  exact (mateEquiv adj adj).injective (h'.trans h.symm)

end B10Left

end Triangulated

end RelativeFM
