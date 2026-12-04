/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.BaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.TorIndependence
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceSchemeComparison

/-!
# Tor independence of algebraic spaces from one affine chart diagram

GL26 **Lemma 7.20** (`lem:characterize_tor-independence`), (1) ⟹ (3): the last step of GL26's
proof reduces to "a fibered square of affine schemes" and concludes with Lipman's Lemma 3.10.3.1.
This file records the passage from rings back to algebraic spaces: Tor independence of
`p : X ⟶ Z` and `q : Z' ⟶ Z` (Stacks 08IP, `TorIndep p q`) follows from Tor independence of the
rings of **one** diagram of affine étale charts

```
U₀ ⟶ W₀ ⟵ V₀
↓     ↓     ↓
X  ⟶  Z  ⟵ Z'
```

(`W₀ ⟶ Z` étale surjective, `U₀ ⟶ X ×_Z W₀` and `V₀ ⟶ Z' ×_Z W₀` étale surjective):
`torIndep_of_affine_chart_diagram`.  The ring condition is `Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for
`i > 0` (AxiomMath's `Algebra.TorIndependent`).

## Proof

Stacks 0FXV (AxiomMath's `AlgebraicGeometry.torIndependent_tfae`, (3) ⟹ (1), on the one-element
affine covers) turns the ring condition into Tor independence of the morphisms of schemes
`U₀ ⟶ W₀ ⟵ V₀` (Stacks 08IA), and Stacks 08IQ, (4) ⟹ (1) (AxiomMath's
`AlgebraicGeometry.Space.torIndependent_of_torIndependent_scheme_diagram`) carries it to the
algebraic spaces.

## Inputs

None: AxiomMath theorems of the `Spaces` import closure (the two modules imported here are on
`scripts/axiommath/spaces-imports.txt`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Stacks 0FXV for affine schemes**: two morphisms of affine schemes `U ⟶ W ⟵ V` are Tor
independent (Stacks 08IA, on local rings) as soon as their rings of global sections are
(`Tor_i^{Γ(W)}(Γ(U), Γ(V)) = 0` for `i > 0`).  AxiomMath's `torIndependent_tfae`, (3) ⟹ (1), on
the one-element affine covers. -/
theorem torIndependent_of_affine {W U V : Scheme.{u}} [IsAffine W] [IsAffine U] [IsAffine V]
    (f : U ⟶ W) (g : V ⟶ W)
    (h : letI : Algebra Γ(W, ⊤) Γ(U, ⊤) := (f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Algebra Γ(W, ⊤) Γ(V, ⊤) := (g.appLE ⊤ ⊤ le_top).hom.toAlgebra
      Algebra.TorIndependent Γ(W, ⊤) Γ(U, ⊤) Γ(V, ⊤)) :
    AlgebraicGeometry.TorIndependent f g := by
  refine ((AlgebraicGeometry.torIndependent_tfae f g).out 1 3).2 ?_
  refine ⟨PUnit, fun _ => ⊤, iSup_const, fun _ => isAffineOpen_top W, fun _ => ?_⟩
  refine ⟨PUnit, fun _ => ⊤, by simp, fun _ => isAffineOpen_top U, PUnit, fun _ => ⊤,
    by simp, fun _ => isAffineOpen_top V, fun _ _ => h⟩

/-- **Non-vacuity** of the ring hypothesis of `torIndependent_of_affine` (CLAUDE.md, step 5): it
holds whenever `f` is flat (AxiomMath's `torIndependent_of_flat_left` and Stacks 0FXV,
(1) ⟹ (2), at the affine opens `⊤`). -/
theorem algebra_torIndependent_of_flat {W U V : Scheme.{u}} [IsAffine W] [IsAffine U] [IsAffine V]
    (f : U ⟶ W) (g : V ⟶ W) [Flat f] :
    letI : Algebra Γ(W, ⊤) Γ(U, ⊤) := (f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Algebra Γ(W, ⊤) Γ(V, ⊤) := (g.appLE ⊤ ⊤ le_top).hom.toAlgebra
    Algebra.TorIndependent Γ(W, ⊤) Γ(U, ⊤) Γ(V, ⊤) := by
  have h := ((AlgebraicGeometry.torIndependent_tfae f g).out 1 2).1
    (AlgebraicGeometry.torIndependent_of_flat_left f g)
  exact h ⊤ (isAffineOpen_top U) ⊤ (isAffineOpen_top V) ⊤ (isAffineOpen_top W) le_top le_top

/-- **Tor independence of algebraic spaces from one affine chart diagram** (Stacks 0FXV and
08IQ (4) ⟹ (1)): given `p : X ⟶ Z`, `q : Z' ⟶ Z`, an étale surjective `c : h_{W₀} ⟶ Z`, and
étale charts `h_{U₀} ⟶ X`, `h_{V₀} ⟶ Z'` factoring étale surjectively through `X ×_Z h_{W₀}` and
`Z' ×_Z h_{W₀}` over morphisms `uw : U₀ ⟶ W₀`, `vw : V₀ ⟶ W₀` of affine schemes, if
`Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for `i > 0` then `X` and `Z'` are Tor independent over `Z`.
The hypotheses are those of AxiomMath's `torIndependent_of_torIndependent_scheme_diagram`. -/
theorem torIndep_of_affine_chart_diagram
    {Z X Z' PX PY : AlgebraicSpaces B S hS} (p : X ⟶ Z) (q : Z' ⟶ Z)
    {U₀ V₀ W₀ : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)]
    (c : yoneda.obj W₀ ⟶ Z.1) (a : yoneda.obj U₀ ⟶ X.1) (uw : U₀ ⟶ W₀)
    (b : yoneda.obj V₀ ⟶ Z'.1) (vw : V₀ ⟶ W₀)
    (pX : PX ⟶ X) (pW : PX.1 ⟶ yoneda.obj W₀) (qY : PY ⟶ Z') (qW : PY.1 ⟶ yoneda.obj W₀)
    (u' : yoneda.obj U₀ ⟶ PX.1) (v' : yoneda.obj V₀ ⟶ PY.1)
    (sqX : IsPullback pX.hom pW p.hom c) (sqY : IsPullback qY.hom qW q.hom c)
    (hu'X : u' ≫ pX.hom = a) (hu'W : u' ≫ pW = yoneda.map uw)
    (hv'Y : v' ≫ qY.hom = b) (hv'W : v' ≫ qW = yoneda.map vw)
    (hcEtale : IsEtale B S hS c) (hcSurj : IsSurjective B S hS c)
    (haEtale : IsEtale B S hS a) (hbEtale : IsEtale B S hS b)
    (huEtale : IsEtale B S hS u') (huSurj : IsSurjective B S hS u')
    (hvEtale : IsEtale B S hS v') (hvSurj : IsSurjective B S hS v')
    (h : letI : Algebra Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) :=
        (((BigFppfOver.toScheme B S hS).map uw).appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Algebra Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤) :=
        (((BigFppfOver.toScheme B S hS).map vw).appLE ⊤ ⊤ le_top).hom.toAlgebra
      Algebra.TorIndependent Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤)) :
    TorIndep p q :=
  torIndependent_of_torIndependent_scheme_diagram B S hS p q c a uw b vw pX pW qY qW u' v'
    sqX sqY hu'X hu'W hv'Y hv'W hcEtale hcSurj haEtale hbEtale huEtale huSurj hvEtale hvSurj
    (torIndependent_of_affine _ _ h)

end RelativeFM.Spaces.Mates
