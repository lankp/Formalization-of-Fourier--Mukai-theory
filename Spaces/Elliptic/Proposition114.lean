/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.DiagonalIdeal
import Spaces.Kernels.Diagonal
import Spaces.Statements.NonVacuity
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceFlatBaseChange
import FourierMukai.Tags.Attribute

/-!
# GL26 Proposition 11.4: the derived pullback of the ideal sheaf of the diagonal

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11,
**Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`).  Let `X` be an algebraic space,
`t : T ⟶ X` a morphism of algebraic spaces and `f : Y ⟶ X` a proper flat morphism of algebraic
spaces.  Then `L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}`, where
`f' : Y ×_X T ⟶ T` is the base change, `Δ_{f'} : Y ×_X T ⟶ Y ×_X Y ×_X T` its diagonal and
`t' : Y ×_X Y ×_X T ⟶ Y ×_X Y` the canonical morphism.

## Rendering

`Y ×_X Y ×_X T` is `(Y ×_X T) ×_T (Y ×_X T)` = `pullback (pullback.snd f t) (pullback.snd f t)`,
`t'` is `Statements.cubeMap f f t` (Setup 2.20 with `Y₁ = Y₂ = Y`), and `L(t')^*K` is
`Statements.baseChangeKernel f f t K`; `𝓘_{Δ_f}` is `diagIdeal f = C_f[-1]`
(`Spaces/Elliptic/DiagonalIdeal.lean`), isomorphic for `f` proper to the ideal sheaf of `Δ_f` in
degree zero (`nonempty_diagIdeal_iso`); `nonempty_baseChangeKernel_idealSheaf_iso` is the statement
for the
ideal sheaf itself.  The statement is an isomorphism `L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}`
(`Nonempty`), as in the paper; `nonempty_baseChangeKernel_diagCone_iso` is the same for `C_f`.

## Proof (GL26's)

`Δ_f` is a closed immersion (`f` proper), and `Δ_{f'}` is the base change of `Δ_f` along `t'`
(`isPullback_diagonal_cubeMap`, Stacks 03KL).  As `f` is flat, `Y` and `Y ×_X Y ×_X T` are Tor
independent over `Y ×_X Y` (Stacks 0CTQ, AxiomMath's
`Space.torIndependent_baseChange_product_of_isFlat`, for the square with sides `1_Y`, `1_Y`, `f`,
`f` and the base change along `t`), and `Δ_f` is quasi-compact and quasi-separated (`f` is
separated); so the base change morphism `L(t')^*R(Δ_f)_*𝒪_Y ⟶ R(Δ_{f'})_*𝒪` is an isomorphism
(Stacks 08IR).  Comparing the triangles `𝓘 ⟶ 𝒪 ⟶ RΔ_*𝒪 ⟶` before and after `L(t')^*`
(`nonempty_pull_structureCone_iso`), the two inner morphisms are isomorphisms, hence so is
`L(t')^*𝓘_{Δ_f} ⟶ 𝓘_{Δ_{f'}}`.

The statement as printed is `nonempty_baseChangeKernel_idealSheaf_iso` (for the ideal sheaf in
degree zero);
`nonempty_baseChangeKernel_diagIdeal_iso` is the same for `𝓘_{Δ_f} = C_f[-1]`.

## Inputs

`Mates.Tag08IRInput` (08IR), `Mates.TorIndependentSymmInput` (08IP is symmetric),
`Statements.IsFlatIdInput` (an identity is flat), `Elliptic.PullUnitCompInput` (0D6D at `𝒪`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y T : AlgebraicSpaces B S hS} (f : Y ⟶ X) (t : T ⟶ X)

/-- **The diagonal of the base change is the base change of the diagonal** (GL26, proof of
Proposition 11.4; Stacks 03KL): the square
`Δ_{f'} : Y ×_X T ⟶ Y ×_X Y ×_X T`, `t'`, `Δ_f`, `Y ×_X T ⟶ Y` is cartesian. -/
theorem isPullback_diagonal_cubeMap :
    IsPullback (pullback.fst f t) (pullback.diagonal (pullback.snd f t)) (pullback.diagonal f)
      (cubeMap f f t) := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => c.snd ≫ pullback.fst _ _) ?_ ?_ ?_⟩⟩
  · apply pullback.hom_ext <;> simp [cubeMap]
  · intro c
    have h := c.condition =≫ pullback.fst f f
    simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, cubeMap,
      pullback.lift_fst] at h
    simpa using h.symm
  · intro c
    have h₁ := c.condition =≫ pullback.fst f f
    have h₂ := c.condition =≫ pullback.snd f f
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      cubeMap, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        exact h₁.symm.trans h₂
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        exact c.snd ≫= pullback.condition
  · intro c m _ hm
    simpa using hm =≫ pullback.fst _ _

/-- **`Y` and `Y ×_X Y ×_X T` are Tor independent over `Y ×_X Y`** (along `Δ_f` and `t'`), for
`f` flat: Stacks 0CTQ (AxiomMath's `torIndependent_baseChange_product_of_isFlat`) for the
square `(𝟙_Y, 𝟙_Y; f, f)` and the base change `t`, and the symmetry of Tor independence. -/
theorem torIndependent_diagonal_cubeMap (hsymm : Mates.TorIndependentSymmInput B S hS)
    (hid : IsFlatIdInput B S hS) (hfl : IsFlatHom f) :
    TorIndependent Y.2 (pullback (pullback.snd f t) (pullback.snd f t)).2 (pullback f f).2
      (pullback.diagonal f).hom (cubeMap f f t).hom := by
  have sqT := AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f t)
  refine hsymm (torIndependent_baseChange_product_of_isFlat B S hS (zx := 𝟙 Y) (zy := 𝟙 Y)
    rfl sqT sqT
    (AlgebraicSpaces.isPullback_hom B S hS
      (IsPullback.of_hasPullback (pullback.snd f t) (pullback.snd f t)))
    (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f f))
    (cubeMap f f t) (by simp [cubeMap]) (by simp [cubeMap])
    (pullback.diagonal f) (by simp) (by simp) hfl (isFlatHom_id B S hS hid Y))

/-- **Proposition 11.4 for the cone `C_f`**, with only the hypotheses its proof uses (`f` proper
and flat): `L(t')^*C_f ≅ C_{f'}`. -/
theorem nonempty_baseChangeKernel_diagCone_iso (hIR : Mates.Tag08IRInput B S hS)
    (hU : PullUnitCompInput B S hS) (hsymm : Mates.TorIndependentSymmInput B S hS)
    (hid : IsFlatIdInput B S hS) (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (baseChangeKernel f f t (diagCone f) ≅ diagCone (pullback.snd f t)) :=
  nonempty_pull_structureCone_iso hU hIR (isPullback_diagonal_cubeMap f t)
    (isQuasiCompact_diagonal f hf) (isQuasiSeparated_diagonal f)
    (torIndependent_diagonal_cubeMap f t hsymm hid hfl)

/-- **Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`) for `𝓘_{Δ_f} = C_f[-1]`: for
`f : Y ⟶ X` proper and flat and any `t : T ⟶ X`, `L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}`.  Inputs: Stacks
08IR, the symmetry of 08IP, flatness of identities, Stacks 0D6D at `𝒪`. -/
@[paper GL26 "prop:derived_pullback_ideal_sheaf" "for C_f[-1]"]
theorem nonempty_baseChangeKernel_diagIdeal_iso (hIR : Mates.Tag08IRInput B S hS)
    (hU : PullUnitCompInput B S hS) (hsymm : Mates.TorIndependentSymmInput B S hS)
    (hid : IsFlatIdInput B S hS) (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (baseChangeKernel f f t (diagIdeal f) ≅ diagIdeal (pullback.snd f t)) := by
  obtain ⟨e⟩ := nonempty_baseChangeKernel_diagCone_iso f t hIR hU hsymm hid hf hfl
  exact ⟨((pull (cubeMap f f t)).commShiftIso (-1 : ℤ)).app (diagCone f) ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso e⟩

end RelativeFM.Spaces.Elliptic
