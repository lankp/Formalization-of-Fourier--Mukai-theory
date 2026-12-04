/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Statements.Notions
import StacksFrontier.AlgebraicGeometry.Spaces.PrimeResidueFieldSite

/-!
# Extending the field of a representative of a point

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the fibre statement is applied over an
algebraically closed field.  A representative `x : Spec k ⟶ X` of a point `p ∈ |X|` (Stacks 03BT)
and a field extension `K / k` with `Spec K` in the site give the representative
`Spec K ⟶ Spec k ⟶ X` (`Representative.extend`), which represents the same point
(`Representative.extend_represents`, Stacks 03BU: it is a common extension of itself and `x`).
For `K` an algebraic closure of `k`, `Spec K` is in the site (`Representative.algClosure`;
AxiomMath's `BigFppfSite.contains_spec_algebraicClosure`, in the `Spaces` import closure), with
no hypothesis on the site.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

namespace Representative

variable (x : Statements.Representative X) (K : Type u) [Field K] [Algebra x.carrier K]
  (hK : B.Contains (Spec (.of K)))

/-- The structure map `Spec K ⟶ S` of the extension: `Spec K ⟶ Spec k ⟶ S`. -/
abbrev extendToBase : Spec (.of K) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap x.carrier K)) ≫ x.toBase

/-- The morphism `Spec K ⟶ Spec k` of the site over `S`. -/
def extendHom :
    (Over.mk (⟨extendToBase x K⟩ : B.obj hK ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
      x.siteObject B S hS X.1 :=
  Over.homMk ⟨Spec.map (CommRingCat.ofHom (algebraMap x.carrier K))⟩ rfl

/-- **The extension of a representative along a field extension** `K / k` with `Spec K` in the
site: the composite `Spec K ⟶ Spec k ⟶ X`. -/
def extend : Statements.Representative X where
  carrier := K
  contained := hK
  toBase := extendToBase x K
  value := X.1.map (extendHom x K hK).op x.value

/-- **The extension represents the same point** (Stacks 03BU): `Spec K ⟶ Spec k ⟶ X` and
`Spec k ⟶ X` have the common extension `Spec K ⟶ X`. -/
theorem extend_point : (extend x K hK).point = x.point :=
  FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS X.1
    ⟨extend x K hK, FieldValuedPoint.dominates_refl B S hS X.1 _, ⟨extendHom x K hK, rfl⟩⟩

/-- If `x` represents `p`, so does its extension. -/
theorem extend_represents {p : Pts X} (hx : x.Represents p) : (extend x K hK).Represents p :=
  (extend_point x K hK).trans hx

/-- **The representative over an algebraic closure**: `Spec k̄ ⟶ Spec k ⟶ X`, where `Spec k̄` is
in the site because `Spec k` is (AxiomMath's `BigFppfSite.contains_spec_algebraicClosure`). -/
def algClosure : Statements.Representative X :=
  extend x (AlgebraicClosure x.carrier) (BigFppfSite.contains_spec_algebraicClosure B x.contained)

/-- The representative over an algebraic closure represents the same point. -/
theorem algClosure_point : (algClosure x).point = x.point :=
  extend_point x _ _

end Representative

end RelativeFM.Spaces.Elliptic
