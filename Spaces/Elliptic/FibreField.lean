/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.Fibration
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.FieldExtension

/-!
# Fibres of an elliptic fibration after extension of the ground field

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the fibre statement is applied to the
fibre over an algebraically closed field.  Reminder 11.2 (`rem:elliptic_fibration`) gives a fibre
`Z ⟶ Spec k` that is a geometrically integral `1`-dimensional `k`-scheme of genus one
(`IsGenusOneCurve`); this file shows that its base change to any field extension `K` of `k` has
the properties the fibre statement uses.

## Main results

For `π : Z ⟶ Spec k` proper with `IsGenusOneCurve π`, a field extension `K / k`, and a cartesian
square `Z_K ⟶ Z`, `π_K : Z_K ⟶ Spec K` over `Spec K ⟶ Spec k`:

* `IsGenusOneCurve.of_isPullback`: `π_K` is again a geometrically integral `1`-dimensional curve
  of genus one (geometric integrality is stable under base change; dimension and genus: Stacks
  0BY9), and it is proper (`isProper_of_isPullback`);
* `IsGenusOneCurve.isIso_globalSections`: `K ⟶ Γ(Z_K, 𝒪)` is an isomorphism, `H⁰(𝒪) = K`
  (Stacks 0BUG (7); a geometrically integral scheme is geometrically reduced and geometrically
  connected);
* `IsGenusOneCurve.isIntegral`: `Z_K` is integral;
* `isGorensteinLocalRing_stalk_of_isPullback`: if every local ring of `Z` is Gorenstein, so is
  every local ring of `Z_K` (Stacks 0C03, for `Z` locally of finite type over `k`).

All AxiomMath results used are in the `Spaces` import closure: `topologicalKrullDim_baseChange`
and `genus_baseChange` (Stacks 0BY9), `isIso_globalSections_of_isProper` (Stacks 0BUG),
`isGorensteinLocalRing_stalk_iff_of_locallyOfFiniteType` (Stacks 0C03).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace RelativeFM.Spaces.Elliptic

universe u

variable {k : Type u} [Field k] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of k))

/-- A geometrically irreducible morphism is geometrically connected (an irreducible space is
connected). -/
theorem geometricallyConnected_of_geometricallyIrreducible [GeometricallyIrreducible π] :
    GeometricallyConnected π :=
  ⟨fun _ _ y _ fst snd h =>
    have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := π) y fst snd h
    inferInstance⟩

/-- **`H⁰(Z, 𝒪_Z) = k`** for a proper geometrically integral `k`-scheme (Stacks 0BUG (7)): the
map `k ⟶ Γ(Z, 𝒪_Z)` induced by `π` is an isomorphism.  This is the side condition of the
definition of the genus (Stacks 0BY7) for the fibres of an elliptic fibration. -/
theorem IsGenusOneCurve.isIso_globalSections (h : IsGenusOneCurve π) [IsProper π] :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop) := by
  have : GeometricallyIntegral π := h.1
  have := geometricallyConnected_of_geometricallyIrreducible π
  exact Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper k π

/-- A geometrically integral `k`-scheme is integral. -/
theorem IsGenusOneCurve.isIntegral (h : IsGenusOneCurve π) : IsIntegral Z := by
  have : GeometricallyIntegral π := h.1
  exact GeometricallyIntegral.isIntegral_of_subsingleton π

variable (K : Type u) [Field K] [Algebra k K] {Z' : Scheme.{u}} (g' : Z' ⟶ Z)
  (π' : Z' ⟶ Spec (.of K))

/-- **Base change of a proper morphism to `Spec k`** along `Spec K ⟶ Spec k` is proper. -/
theorem isProper_of_isPullback
    (sq : IsPullback g' π' π (Spec.map (CommRingCat.ofHom (algebraMap k K)))) [IsProper π] :
    IsProper π' :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq inferInstance

/-- **Extension of the ground field of a genus one curve** (GL26 Reminder 11.2 and the proof of
Theorem 1.7): if `π : Z ⟶ Spec k` is proper, geometrically integral, of dimension one and of
genus one, so is its base change `π_K : Z_K ⟶ Spec K` to a field extension `K` of `k`.
Geometric integrality is stable under base change; dimension and genus are invariant (Stacks
0BY9). -/
theorem IsGenusOneCurve.of_isPullback
    (sq : IsPullback g' π' π (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (h : IsGenusOneCurve π) [IsProper π] : IsGenusOneCurve π' := by
  have : GeometricallyIntegral π := h.1
  refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @GeometricallyIntegral) sq inferInstance, ?_, ?_⟩
  · rw [topologicalKrullDim_baseChange k K g' π' π sq]
    exact h.2.1
  · rw [genus_baseChange k K g' π' π sq]
    exact h.2.2

/-- **Gorenstein local rings after extension of the ground field** (Stacks 0C03): if `Z` is
locally of finite type over `k` and every local ring of `Z` is Gorenstein, then every local ring
of the base change `Z ×_k K` is Gorenstein. -/
theorem isGorensteinLocalRing_stalk_baseChange [LocallyOfFiniteType π]
    (hG : ∀ z : Z,
      letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
      Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk z))
    (z' : (pullback π (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})) :
    letI : IsLocallyNoetherian
        (pullback π (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π _)
    Dualizing.IsGorensteinLocalRing
      ((pullback π (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).presheaf.stalk
        z') :=
  (isGorensteinLocalRing_stalk_iff_of_locallyOfFiniteType k K Z π _ z' rfl).1 (hG _)

end RelativeFM.Spaces.Elliptic
