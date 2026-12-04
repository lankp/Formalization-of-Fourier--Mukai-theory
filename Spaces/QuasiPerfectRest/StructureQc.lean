/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Kernels.Basic

/-!
# The structure sheaf as an object of `D_qc(X)`

`structureQcObj X`: `𝒪_X ∈ D_qc(X)`, the object `Kernels.structureObj X` of `D(𝒪_X)` with the
proof `Kernels.Dqc_structureObj X` that it has quasi-coherent cohomology.  It is the unit of
`Mates.monoidalDqc`, the object at which GL26 evaluates `f^×` to form the relative dualizing
complex `f^×𝒪_X` (GL26 §5, §9), and is used by `Spaces/QuasiPerfectRest/` and
`Spaces/BaseChangeAdjoints/`.  (`Mates.structureQc` is the same object for a space of the category
`Sp`, as an object of the pseudofunctor of GL26 Lemma 2.13.)

A definition; nothing is assumed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `𝒪_X` as an object of `D_qc(X)`. -/
def structureQcObj (X : AlgebraicSpaces B S hS) : (Dqc X).FullSubcategory :=
  ⟨Kernels.structureObj X, Kernels.Dqc_structureObj X⟩

end RelativeFM.Spaces.QuasiPerfectRest
