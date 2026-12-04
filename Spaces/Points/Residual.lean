/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Statements.Notions
import StacksFrontier.AlgebraicGeometry.Spaces.Decent
import FourierMukai.Tags.Attribute

/-!
# GL26 Lemma 2.8: a morphism from a field represents its image point

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.2
(`sec:preliminaries_stacks_support`):

* **Lemma 2.8** (`lem:factor_residual_gerbes`): for an algebraic space `X` and a morphism
  `t : Spec k ⟶ X` from the spectrum of a field with `t(Spec k) = p`, `t` represents `p`
  (`ofHom_represents_of_mem_range`).  Proved, as stated.

Also, for later use: the space `Spec k` has exactly one point (`pts_fieldSpace_eq`), and every
morphism between spectra of fields is surjective on points (`ptsMap_fieldSpace_surjective`).

## The model and the proof

`|X|` is AxiomMath's quotient of the field-valued points of `X` by the relation "have a common
extension" (Stacks 03BT, 03BU; `Statements.Pts`), a representative is a field-valued point
(`Statements.Representative`), and `|t| : |Spec k| → |X|` is AxiomMath's `pointsMap`, which sends
the class of a field-valued point `y` to the class of `t ∘ y`.  A morphism `t : Spec k ⟶ X` of
algebraic spaces is turned into the representative `ofHom t` by the Yoneda lemma
(`Representative.hom (ofHom t) = t`, `hom_ofHom`).  The image of the tautological point
`𝟙 : Spec k ⟶ Spec k` under `|t|` is the class of `t` itself (`ptsMap_tautological`), so
`t(Spec k) = p` gives `[t] = p`.  This is GL26's proof.

## Rendering

* `Spec k` is the representable algebraic space of an object `(Spec k, σ)` of the big fppf site
  over the base (`fieldSpace hS hk σ`); the field `k` is one whose spectrum lies in the site, as for
  every representative (`Spaces/Statements/Notions.lean`).
* "`t(Spec k) = p`" is `p ∈ Set.range (ptsMap t)`, equivalently `Set.range (ptsMap t) = {p}`
  since `|Spec k|` is a point; "`t` represents `p`" is `(ofHom t).Represents p`.

## Assumptions

None.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Points

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The spectrum of a field as an algebraic space -/

section FieldSpace

variable (hS) {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The object `(Spec k, σ)` of the big fppf site over the base. -/
abbrev fieldObject : BigFppfOver B S hS :=
  Over.mk (⟨σ⟩ : B.obj hk ⟶ B.obj hS)

/-- `Spec k`, with structure morphism `σ : Spec k ⟶ S`, as an algebraic space. -/
abbrev fieldSpace : AlgebraicSpaces B S hS :=
  yonedaSpace B S hS (fieldObject hS hk σ)

/-- The tautological point `𝟙 : Spec k ⟶ Spec k` of `fieldSpace hS hk σ`. -/
def tautological : Representative (fieldSpace hS hk σ) where
  carrier := k
  contained := hk
  toBase := σ
  value := 𝟙 _

/-- **`Spec k` has one point**: every point of `|Spec k|` is the class of the tautological
point.  A field-valued point `y : Spec K ⟶ Spec k` dominates both itself and `𝟙`. -/
theorem pts_fieldSpace_eq (q : Pts (fieldSpace hS hk σ)) : q = (tautological hS hk σ).point := by
  induction q using Quot.ind with
  | mk y =>
    refine (FieldValuedPoint.class_eq_class_iff B S hS _ _ _).2
      ⟨y, FieldValuedPoint.dominates_refl B S hS _ y, y.value, ?_⟩
    change y.value ≫ 𝟙 _ = y.value
    exact Category.comp_id _

variable {hS hk σ}

/-- The representative given by a morphism `t : Spec k ⟶ X` (Yoneda). -/
def ofHom {X : AlgebraicSpaces B S hS} (t : fieldSpace hS hk σ ⟶ X) : Representative X where
  carrier := k
  contained := hk
  toBase := σ
  value := yonedaEquiv t.hom

/-- The morphism of the representative `ofHom t` is `t`. -/
@[simp]
theorem hom_ofHom {X : AlgebraicSpaces B S hS} (t : fieldSpace hS hk σ ⟶ X) :
    (ofHom t).hom = t := by
  apply ObjectProperty.hom_ext
  exact yonedaEquiv.symm_apply_apply t.hom

/-- Every representative is `ofHom` of its morphism. -/
theorem ofHom_hom {X : AlgebraicSpaces B S hS} (x : Representative X) : ofHom x.hom = x := by
  change ofHom (ObjectProperty.homMk (yonedaEquiv.symm x.value)) = x
  simp only [ofHom, ObjectProperty.homMk_hom, Equiv.apply_symm_apply]

/-- `|t|` sends the tautological point to the class of `t`. -/
theorem ptsMap_tautological {X : AlgebraicSpaces B S hS} (t : fieldSpace hS hk σ ⟶ X) :
    ptsMap t (tautological hS hk σ).point = (ofHom t).point :=
  rfl

/-- The image `t(Spec k)` of a morphism from the spectrum of a field is the point `[t]`. -/
theorem range_ptsMap {X : AlgebraicSpaces B S hS} (t : fieldSpace hS hk σ ⟶ X) :
    Set.range (ptsMap t) = {(ofHom t).point} := by
  ext q
  constructor
  · rintro ⟨q', rfl⟩
    rw [pts_fieldSpace_eq hS hk σ q']
    exact ptsMap_tautological t
  · rintro rfl
    exact ⟨_, ptsMap_tautological t⟩

/-- A morphism between spectra of fields is surjective on points. -/
theorem ptsMap_fieldSpace_surjective {l : Type u} [Field l] {hl : B.Contains (Spec (.of l))}
    {τ : Spec (.of l) ⟶ S} (a : fieldSpace hS hl τ ⟶ fieldSpace hS hk σ) :
    Function.Surjective (ptsMap a) := fun q =>
  ⟨(tautological hS hl τ).point, by
    rw [pts_fieldSpace_eq hS hk σ q]; exact pts_fieldSpace_eq hS hk σ _⟩

end FieldSpace

/-! ### Lemma 2.8 -/

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- **Lemma 2.8** (`lem:factor_residual_gerbes`): let `X` be an algebraic space.  A morphism
`t : Spec k ⟶ X` from the spectrum of a field whose image contains `p` represents `p`.  Since
`|Spec k|` is a point, "contains `p`" is "`t(Spec k) = p`". -/
@[paper GL26 "lem:factor_residual_gerbes"]
theorem ofHom_represents_of_mem_range {X : AlgebraicSpaces B S hS} (t : fieldSpace hS hk σ ⟶ X)
    {p : Pts X} (hp : p ∈ Set.range (ptsMap t)) : (ofHom t).Represents p := by
  rw [range_ptsMap t] at hp
  exact hp.symm

end RelativeFM.Spaces.Points
