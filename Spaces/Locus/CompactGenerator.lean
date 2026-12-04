/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.BoxGeneration.Lemma54
import Spaces.Conservative.QuasiAffine

/-!
# Pullback of a compact generator along a quasi-affine morphism

Used in the proof of GL26 Proposition 12.8 (`prop:relatively_perfect_locus`,
`Spaces/Locus/Proposition128.lean`), over algebraic spaces, where GL26 writes "since
`L(t₁^p ∘ g₁^p)^*G₁ ⊗^L L(t₂^p ∘ g₂^p)^*G₂` is a compact generator".

`isCompactGeneratorQc_pull`: let `f : Y ⟶ X` be a quasi-affine morphism of quasi-compact
quasi-separated algebraic spaces.  If `G` compactly generates `D_qc(X)`, then `Lf^*G` compactly
generates `D_qc(Y)`.

Proof: `Lf^*G` is perfect (Stacks 09UA), hence compact (Stacks 09M8).  If `E ∈ D_qc(Y)` receives
only zero maps from the shifts of `Lf^*G`, then by `Lf^* ⊣ Rf_*` the object `Rf_*E ∈ D_qc(X)`
receives only zero maps from the shifts of `G`, so `Rf_*E ≅ 0`, and `E ≅ 0` by GL26 Lemma 3.2
(`lem:quasi-affine_is_conservative`).

Lemma 3.2 is the premise `Conservative.QuasiAffinePushConservativeStatement` (proved in
`SpacesVerified`).  AxiomMath inputs: `Tag08F4Input`, `Tag08FAInput`, `LP26.Tag09M8Input`,
`LP26.PerfectPullbackInput`, `LP26.Tag073BInput`, `LP26.Tag073BTwoInput`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Locus

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The pullback of a compact generator along a quasi-affine morphism is a compact generator**:
for `f : Y ⟶ X` quasi-affine between quasi-compact quasi-separated algebraic spaces and `G` a
compact generator of `D_qc(X)`, `Lf^*G` is a compact generator of `D_qc(Y)` (GL26 Lemma 3.2,
`lem:quasi-affine_is_conservative`, and `Lf^* ⊣ Rf_*`). -/
theorem isCompactGeneratorQc_pull (h32 : Conservative.QuasiAffinePushConservativeStatement B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (h08F4 : Tag08F4Input B S hS)
    (h08FA : Tag08FAInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
    (hpp : LP26.PerfectPullbackInput B S hS) (h073B : LP26.Tag073BInput B S hS)
    (h073B2 : LP26.Tag073BTwoInput B S hS) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQuasiAffineHom f) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hG : IsCompactGeneratorQc G) :
    ∃ hq : Dqc Y ((pull f).obj (qcObj G)),
      IsCompactGeneratorQc
        (⟨_, hq⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) := by
  have hq : Dqc Y ((pull f).obj (qcObj G)) := h08F4 f _ G.property
  have hp : Perf Y ((pull f).obj (qcObj G)) := hpp f _ ((h09M8 hZ X hXqc hXqs G).1 hG.1)
  refine ⟨hq, (h09M8 hZ Y hYqc hYqs ⟨_, hq⟩).2 hp, fun E hE horth => ?_⟩
  refine h32 hZ f hf hYqc hYqs hXqs E hE (hG.2 _
    (h08FA f (h073B hZ X.2 hXqs hYqc f.hom) (h073B2 hZ Y.2 hYqs f.hom) E hE) fun n g => ?_)
  have : Subsingleton (((pull f).obj (qcObj G))⟦n⟧ ⟶ E) :=
    ⟨fun a b => (horth n a).trans (horth n b).symm⟩
  have := (homEquivPushShift f (qcObj G) E n).subsingleton
  exact Subsingleton.elim _ _

end RelativeFM.Spaces.Locus
