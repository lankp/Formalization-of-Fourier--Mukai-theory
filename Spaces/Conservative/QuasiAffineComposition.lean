/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Conservative.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineComposition

/-!
# Composites of quasi-affine morphisms (Stacks 03WN)

`quasiAffineComp` discharges the tagged input `QuasiAffineCompInput` (Stacks 03WN: a composite of
quasi-affine morphisms of algebraic spaces is quasi-affine) in `Spaces`, by AxiomMath's
`AlgebraicGeometry.Space.IsQuasiAffineHom.comp`
(`StacksFrontier/AlgebraicGeometry/Spaces/QuasiAffineComposition.lean`, in the `Spaces` import
closure).  GL26 uses it in the proofs of Lemmas 2.18 and 2.19.
-/

namespace RelativeFM.Spaces.Conservative

universe u

variable {B : AlgebraicGeometry.BigFppfSite.{u}} {S : AlgebraicGeometry.Scheme.{u}}
  {hS : B.Contains S}

/-- **Stacks 03WN**: a composite of quasi-affine morphisms of algebraic spaces is quasi-affine
(AxiomMath's `IsQuasiAffineHom.comp`). -/
theorem quasiAffineComp : QuasiAffineCompInput B S hS := fun hX hY hZ _ _ hf hg =>
  AlgebraicGeometry.Space.IsQuasiAffineHom.comp hX hY hZ hf hg

end RelativeFM.Spaces.Conservative
