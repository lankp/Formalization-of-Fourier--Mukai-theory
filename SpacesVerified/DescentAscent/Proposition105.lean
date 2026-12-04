/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Mates

/-!
# GL26 Proposition 10.5, unconditional

Guisado Villalgordo–Lank (GL26), **Proposition 10.5**
(`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`),
`isIso_mateEquiv_symm_alphaQc_unconditional`:
`Spaces.DescentAscent.isIso_mateEquiv_symm_alphaQc` with every tagged input proved.

## Main results

* `isIso_mateEquiv_symm_alphaQc_unconditional`: **Proposition 10.5**, with every tagged input
  proved.

## Implementation notes

The statement is that one, with the deviation from GL26 recorded there (it is stated for every
pair of adjunctions and every `K, K' ∈ D_qc`; GL26's hypotheses on `t` and `K` are not used).
Non-vacuity: `setup_hypotheses_satisfiable_unconditional` (identities of the base space, `K = 0`).

## References

* GL26, §10, Proposition 10.5
  (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`).

## Tags

integral transform, Fourier–Mukai transform, mate, base change, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeWeakApprox RelativeFM.FMCube

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Duality RelativeFM.Spaces.BaseChangeAdjoints RelativeFM.Spaces.Supported
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Kernels RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.DescentAscent

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`),
unconditional.  Let `C` be a cube of algebraic spaces (Setup 2.20) with `f'₁`, `f'₂` flat and
`f'_i`, `g'_i`, `t_i`, `t'` quasi-compact and quasi-separated, and `K, K' ∈ D_qc(Y₁ ×_S Y₂)`.  For
every pair of adjunctions `Φ_K ⊣ Φ_{K'}` and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` on `D_qc`, the left
mate `λ^K : Φ_{L(t')^*K} L t₁^* ⟶ L t₂^* Φ_K` of `α^{K'}` (Lemma 6.11) is an isomorphism
(`Spaces.DescentAscent.isIso_mateEquiv_symm_alphaQc` with every input proved). -/
@[paper GL26 "prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms"
  "any adjunctions, cube hypotheses in place of Setup 2.20"]
theorem isIso_mateEquiv_symm_alphaQc_unconditional (C : FMCube (AlgebraicSpaces B S hS)) (hC :
    PushQcqs C)
    (hC' : PushQcqs (swapCube C)) {K K' : D B S hS C.Y₁₂} (hK : Spaces.Dqc C.Y₁₂ K)
    (hK' : Spaces.Dqc C.Y₁₂ K') (hfl₁ : IsFlat B S hS C.f'₁.hom) (hfl₂ : IsFlat B S hS C.f'₂.hom)
    (hqc : IsQuasiCompact B S hS C.t'.hom) (hqs : IsQuasiSeparated B S hS C.t'.hom)
    (adj : PhiQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK ⊣
      PhiQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC' hK')
    (adj' : PhiTQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK ⊣
      PhiTQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC' hK') :
    IsIso ((mateEquiv adj adj').symm
      (alphaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC' hK')) :=
  DescentAscent.isIso_mateEquiv_symm_alphaQc (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS)
    (hFA := tag08FA B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hIN := tag08IN B S hS) C hC hC' hK hK' hfl₁ hfl₂ hqc hqs
    adj adj'

end RelativeFM.SpacesVerified
