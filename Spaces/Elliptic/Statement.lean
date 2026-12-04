/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.Fibration
import Spaces.Elliptic.DiagonalIdeal

/-!
# GL26 Theorem 1.7 over algebraic spaces: the statement

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`; proved in §11): for an elliptic
`X`-fibration `f : Y ⟶ X` (Reminder 11.2, `rem:elliptic_fibration`), `Φ_{𝓘_{Δ_f}}` induces an
autoequivalence of `D^b_coh(Y)`, `𝓘_{Δ_f}` being the ideal sheaf of the diagonal
`Δ_f : Y ⟶ Y ×_X Y`.

Nothing is proved here; `EllipticFibrationAutoequivalenceStatement` is the target, in the style of
`Spaces/Statements/Main.lean` (conventions there).

## Rendering

* "elliptic `X`-fibration": `Elliptic.IsEllipticFibration hZ f` (`Spaces/Elliptic/Fibration.lean`);
* `Φ_K` for `K ∈ D(Y ×_X Y)`: `transformOver f f K = Rp₂_*(Lp₁^*(-) ⊗^L K)`;
* `𝓘_{Δ_f}`: `Elliptic.diagIdeal f = C_f[-1]`, the fibre of the unit `𝒪 ⟶ R(Δ_f)_*𝒪_Y`, which is
  how GL26's proof handles it; for `f` proper it is isomorphic to the ideal sheaf of the closed
  immersion `Δ_f` in degree zero (`Elliptic.nonempty_diagIdeal_iso`), and the statement for the
  ideal sheaf itself is `Elliptic.isEquivalenceOn_transformOver_idealSheaf_of_diagIdeal`;
* "induces an autoequivalence of `D^b_coh(Y)`": `IsEquivalenceOn (DbCoh Y) (DbCoh Y) Φ`, i.e.
  `Φ` maps `D^b_coh(Y)` into itself and the induced functor is an equivalence
  (`Spaces/Statements/Notions.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Statements

open RelativeFM.Spaces RelativeFM.Spaces.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`).  Let `f : Y ⟶ X` be an elliptic
`X`-fibration (Reminder 11.2: a proper Gorenstein morphism of Noetherian algebraic spaces whose
fibre at some representative of each point of `|X|` is a geometrically integral `1`-dimensional
scheme of genus one).  Then `Φ_{𝓘_{Δ_f}}` induces an autoequivalence of `D^b_coh(Y)`, where
`𝓘_{Δ_f}` is the ideal sheaf of the diagonal `Δ_f : Y ⟶ Y ×_X Y`.

`𝓘_{Δ_f}` is rendered as `C_f[-1]` (module docstring), isomorphic to the ideal sheaf of `Δ_f`
in degree zero (`Elliptic.nonempty_diagIdeal_iso`);
`Elliptic.isEquivalenceOn_transformOver_idealSheaf_of_diagIdeal` states the
theorem for the ideal sheaf itself. -/
def EllipticFibrationAutoequivalenceStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS :
    B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X),
    IsEllipticFibration hZ f →
      IsEquivalenceOn (DbCoh Y) (DbCoh Y) (transformOver f f (diagIdeal f))

end RelativeFM.Spaces.Statements
