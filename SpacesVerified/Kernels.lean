/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.Discharge

/-!
# Kernels over algebraic spaces, unconditional: GL26 Lemmas 2.25 and 2.26

Guisado Villalgordo–Lank (GL26), §2.5.  `Spaces/Kernels/` adds no tagged input; its results use
Stacks 08F4, 08F5, 08IN, 0D6D and 0A1K/08IR (`Spaces/AxiomMathInputs.lean`,
`Spaces/BaseChange/Inputs.lean`), all proved in `SpacesVerified/Discharge.lean` and
`SpacesVerified/BaseChange.lean`.  With them:

* **Lemma 2.25** (`lem:funct_on_kernel`): `nonempty_transformOver_diagKernel_iso`
  (`Spaces.Kernels.nonempty_transformOver_diagKernel_iso_of_isProper`);
* **Lemma 2.26** (`lem:convolution`): `nonempty_transformOver_comp_iso_convolution`
  (`Spaces.Kernels.nonempty_transformOver_comp_iso_convolution_of_isProper`).

`Spaces/InternalHom/TensorHomNatural.lean` (Lemma 2.10's naturality in `M` and `K`,
`tensorSheafHomIsoApp_naturality_M`, `tensorSheafHomIsoApp_naturality_K`) uses no tagged input, so
it is unconditional in `Spaces`.

## Main results

* `nonempty_transformOver_diagKernel_iso`: Lemma 2.25 (`lem:funct_on_kernel`).
* `nonempty_transformOver_comp_iso_convolution`: Lemma 2.26 (`lem:convolution`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 2.25** (`lem:funct_on_kernel`), unconditional, as stated: for a proper morphism
`f : Y ⟶ S'` of algebraic spaces with diagonal `Δ : Y ⟶ Y ×_{S'} Y`, `Φ_{RΔ_*𝒪_Y} ≅ id` on
`D_qc(Y)` (`Spaces.Kernels.nonempty_transformOver_diagKernel_iso_of_isProper` with 08F4 and 08IN
proved). -/
@[paper GL26 "lem:funct_on_kernel"]
theorem nonempty_transformOver_diagKernel_iso {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')
    (hf : IsProperHom f) :
    Nonempty ((Spaces.Dqc Y).ι ⋙ transformOver f f (Kernels.diagKernel f) ≅ (Spaces.Dqc Y).ι) :=
  Kernels.nonempty_transformOver_diagKernel_iso_of_isProper f (tag08F4 B S hS) (tag08IN B S hS) hf

/-- **Lemma 2.26** (`lem:convolution`), unconditional, as stated: for morphisms
`f_i : Y_i ⟶ S'` of algebraic spaces with `f₁` proper and flat and `f₂` proper,
`K₁ ∈ D_qc(Y₁ ×_{S'} Y₂)` and `K₂ ∈ D_qc(Y₂ ×_{S'} Y₃)`, `Φ_{K₂} ∘ Φ_{K₁} ≅ Φ_{K₂ ⋆ K₁}` on
`D_qc(Y₁)` (`Spaces.Kernels.nonempty_transformOver_comp_iso_convolution_of_isProper` with 0A1K/08IR,
0D6D, 08IN, 08F4 and 08F5 proved). -/
@[paper GL26 "lem:convolution"]
theorem nonempty_transformOver_comp_iso_convolution {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS}
    {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'} {f₃ : Y₃ ⟶ S'} {K₁ : D B S hS (pullback f₁ f₂)}
    {K₂ : D B S hS (pullback f₂ f₃)} (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hK₁ : Spaces.Dqc _ K₁) (hK₂ : Spaces.Dqc _ K₂) :
    Nonempty ((Spaces.Dqc Y₁).ι ⋙ transformOver f₁ f₂ K₁ ⋙ transformOver f₂ f₃ K₂ ≅
      (Spaces.Dqc Y₁).ι ⋙ transformOver f₁ f₃ (Kernels.convolution f₁ f₂ f₃ K₁ K₂)) :=
  Kernels.nonempty_transformOver_comp_iso_convolution_of_isProper (flatBaseChange B S hS)
      (compIsoAgree B S hS) (tag08IN B S hS)
    (tag08F4 B S hS) (tag08F5 B S hS) hf₁ hfl₁ hf₂ hK₁ hK₂

end RelativeFM.SpacesVerified
