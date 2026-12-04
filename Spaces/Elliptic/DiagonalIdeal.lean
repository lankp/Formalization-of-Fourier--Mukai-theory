/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.StructureCone

/-!
# The cone `C_f` and the ideal sheaf `𝓘_{Δ_f}` of the diagonal (GL26 §11)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11
(`sec:autoequivalence`).  For a morphism `f : Y ⟶ X` of algebraic spaces with diagonal
`Δ_f : Y ⟶ Y ×_X Y`:

* `diagCone f`: **`C_f`**, the cone of the unit `𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y` (GL26 Lemma 11.1,
  `lem:ideal_sheaf_relatively_perfect`), i.e. `structureCone (pullback.diagonal f)`; the target
  `R(Δ_f)_*𝒪_Y` of the unit is the kernel `Kernels.diagKernel f` of GL26 Lemma 2.25;
* `diagIdeal f`: **`𝓘_{Δ_f} = C_f[-1]`**, the ideal sheaf of the diagonal, the kernel of GL26
  Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`) and Proposition 11.4
  (`prop:derived_pullback_ideal_sheaf`).

## The ideal sheaf as an object of `D(Y ×_X Y)`

GL26 defines `𝓘_{Δ_f}` as the ideal sheaf of the closed immersion `Δ_f` (for `f` proper, hence
separated), i.e. the kernel of the surjection `𝒪_{Y ×_X Y} ⟶ (Δ_f)_*𝒪_Y`, an object of
`D(Y ×_X Y)` in degree zero.  Here it is `C_f[-1]`, the fibre of the unit
`𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y`, which is how GL26 itself handles it: "Since `f` is proper, the
diagonal `Δ_f` is a closed immersion.  Hence, `𝓘_{Δ_f}` is the negative shift of the cone of the
unit `𝒪_{Y ×_X Y} → R(Δ_f)_*𝒪_Y`" (proof of Theorem 1.7), and the proof of Proposition 11.4
works with the triangle `𝓘_{Δ_f} ⟶ 𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y ⟶`.  The two agree for `f`
separated: `R(Δ_f)_*𝒪_Y = (Δ_f)_*𝒪_Y` and `𝒪 ⟶ (Δ_f)_*𝒪_Y` is surjective (`Δ_f` is a closed
immersion), so `C_f[-1]` is the ideal sheaf placed in degree zero: for `f` proper,
`diagIdeal f ≅ (ker(Δ_f^♯ : 𝒪_{Y ×_X Y} ⟶ (Δ_f)_*𝒪_Y))[0]` (`Elliptic.nonempty_diagIdeal_iso`,
`Spaces/Elliptic/IdealSheaf.lean`); Lemma 11.1, Proposition 11.4 and Theorem 1.7 for the ideal
sheaf itself are in `Spaces/Elliptic/IdealSheafResults.lean`.
Every statement about `diagIdeal f` is invariant under isomorphism, and for every `f` the triangle
`𝓘_{Δ_f} ⟶ 𝒪 ⟶ R(Δ_f)_*𝒪_Y ⟶ 𝓘_{Δ_f}[1]` is distinguished.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- **`C_f`** (GL26 Lemma 11.1, `lem:ideal_sheaf_relatively_perfect`): the cone of the unit
`𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y`, `Δ_f = pullback.diagonal f`. -/
abbrev diagCone : D B S hS (pullback f f) :=
  structureCone (pullback.diagonal f)

/-- **The ideal sheaf `𝓘_{Δ_f}` of the diagonal** (GL26 Theorem 1.7, Proposition 11.4), as the
object `C_f[-1]` of `D(Y ×_X Y)` (see the module docstring for the identification with the
ideal sheaf of the closed immersion `Δ_f`). -/
def diagIdeal : D B S hS (pullback f f) :=
  (diagCone f)⟦(-1 : ℤ)⟧

/-- The triangle `𝓘_{Δ_f} ⟶ 𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y ⟶ 𝓘_{Δ_f}[1]`: the inverse rotation of
the triangle of `C_f`. -/
def diagIdealTriangle : Triangle (D B S hS (pullback f f)) :=
  (structureConeTriangle (pullback.diagonal f)).invRotate

theorem diagIdealTriangle_obj₁ : (diagIdealTriangle f).obj₁ = diagIdeal f :=
  rfl

theorem diagIdealTriangle_mor₂ :
    (diagIdealTriangle f).mor₂ = structureUnit (pullback.diagonal f) :=
  rfl

/-- **The triangle `𝓘_{Δ_f} ⟶ 𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y ⟶ 𝓘_{Δ_f}[1]` is distinguished**
(GL26, proof of Proposition 11.4). -/
theorem diagIdealTriangle_distinguished :
    diagIdealTriangle f ∈ distTriang (D B S hS (pullback f f)) :=
  inv_rot_of_distTriang _ (structureConeTriangle_distinguished _)

end RelativeFM.Spaces.Elliptic
