/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.IdealSheaf
import Spaces.Elliptic.DescentPremises
import Spaces.Elliptic.Proposition114
import Spaces.Elliptic.Theorem17
import FourierMukai.Tags.Attribute

/-!
# Lemma 11.1, Proposition 11.4 and Theorem 1.7 for the ideal sheaf of the diagonal

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11.
GL26's `𝓘_{Δ_f}` is the ideal sheaf of the closed immersion `Δ_f : Y ⟶ Y ×_X Y` (for `f` proper),
`ker(𝒪_{Y ×_X Y} ⟶ (Δ_f)_*𝒪_Y)`, placed in degree zero: `idealSheaf f`.  The results of §11 are
stated and proved for `diagIdeal f = C_f[-1]`, the fibre of the unit `𝒪 ⟶ R(Δ_f)_*𝒪_Y`, as GL26's
proofs handle it; `nonempty_diagIdeal_iso` (`Spaces/Elliptic/IdealSheaf.lean`) identifies the two
for `f` proper.  This file transports the three results along that isomorphism (relative
perfectness, derived pullback and `Φ` are invariant under isomorphisms of kernels):

* `isRelativelyPerfect_fst_snd_idealSheaf`: **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`)
  for `𝓘_{Δ_f}`;
* `nonempty_baseChangeKernel_idealSheaf_iso`: **Proposition 11.4**
  (`prop:derived_pullback_ideal_sheaf`) for
  `𝓘_{Δ_f}` (`f` proper and flat, any `t`);
* `isEquivalenceOn_transformOver_idealSheaf_of_diagIdeal`: **Theorem 1.7**
  (`thm:elliptic_fibration_autoequivalence`) for
  `𝓘_{Δ_f}`, from `Statements.EllipticFibrationAutoequivalenceStatement`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The ideal sheaf `𝓘_{Δ_f}` of the diagonal** (GL26 §11), placed in degree zero: the kernel of
the structure map `Δ_f^♯ : 𝒪_{Y ×_X Y} ⟶ (Δ_f)_*𝒪_Y` (`structureMap`). -/
abbrev idealSheaf {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) : D B S hS (pullback f f) :=
  (DerivedCategory.singleFunctor _ 0).obj (kernel (structureMap (pullback.diagonal f)))

/-- **Relative perfectness is invariant under isomorphisms** (Definition 4.1,
`def:relative_perf_stacks`). -/
theorem isRelativelyPerfect_of_iso {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    {E E' : D B S hS Y} (e : E ≅ E') (hE : IsRelativelyPerfect f E) : IsRelativelyPerfect f E' := by
  have : (Dqc Y).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y
  exact ⟨(Dqc Y).prop_of_iso e hE.1, fun A hA => Perfectness.dbqc_of_iso
    (((tensor Y).flip.obj ((pull f).obj A)).mapIso e) (hE.2 A hA)⟩

variable (h06UQ : Tag06UQInput B S hS) (h08F4 : Tag08F4Input B S hS)
  (h08FA : Tag08FAInput B S hS) (hIN : BaseChange.Tag08INInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS) (hle : RelPerfect.AffinePushIsLEInput B S hS)

include h06UQ h08F4 h08FA hIN hex hle in
/-- **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`) for the ideal sheaf: for `f : Y ⟶ X`
proper and flat, `𝓘_{Δ_f}` is relatively perfect for both projections `Y ×_X Y ⟶ Y`.  From
`isRelativelyPerfect_fst_snd_diagCone` (for `C_f`), the shift `𝓘 ≅ C_f[-1]` and
`nonempty_diagIdeal_iso`.

As for `isRelativelyPerfect_fst_snd_diagCone`, `Y` is not assumed quasi-compact and quasi-separated.
-/
@[paper GL26 "lem:ideal_sheaf_relatively_perfect" "for the ideal sheaf, Y not assumed qcqs"]
theorem isRelativelyPerfect_fst_snd_idealSheaf {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf :
    IsProperHom f)
    (hfl : IsFlatHom f) :
    IsRelativelyPerfect (pullback.fst f f) (idealSheaf f) ∧
      IsRelativelyPerfect (pullback.snd f f) (idealSheaf f) := by
  obtain ⟨e⟩ := nonempty_diagIdeal_iso f hf
  have h := isRelativelyPerfect_fst_snd_diagCone f h06UQ h08F4 h08FA hIN hex hle hf hfl
  exact ⟨isRelativelyPerfect_of_iso _ e (isRelativelyPerfect_shift h06UQ _ h.1 (-1)),
    isRelativelyPerfect_of_iso _ e (isRelativelyPerfect_shift h06UQ _ h.2 (-1))⟩

/-- **Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`) for the ideal sheaf: for
`f : Y ⟶ X` proper and flat and any `t : T ⟶ X`, `L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}` with
`f' : Y ×_X T ⟶ T`.  From `nonempty_baseChangeKernel_diagIdeal_iso` (for `diagIdeal`) and
`nonempty_diagIdeal_iso`
for `f` and for `f'` (proper by base change).  This is the statement as printed. -/
@[paper GL26 "prop:derived_pullback_ideal_sheaf"]
theorem nonempty_baseChangeKernel_idealSheaf_iso (hIR : Mates.Tag08IRInput B S hS)
    (hU : PullUnitCompInput B S hS) (hsymm : Mates.TorIndependentSymmInput B S hS)
    (hid : IsFlatIdInput B S hS) {X Y T : AlgebraicSpaces B S hS} (f : Y ⟶ X) (t : T ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (baseChangeKernel f f t (idealSheaf f) ≅ idealSheaf (pullback.snd f t)) := by
  have hf' : IsProperHom (pullback.snd f t) :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f t) hf
  obtain ⟨e⟩ := nonempty_diagIdeal_iso f hf
  obtain ⟨e'⟩ := nonempty_diagIdeal_iso (pullback.snd f t) hf'
  obtain ⟨κ⟩ := nonempty_baseChangeKernel_diagIdeal_iso f t hIR hU hsymm hid hf hfl
  exact ⟨(pull (cubeMap f f t)).mapIso e.symm ≪≫ κ ≪≫ e'⟩

/-- **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`) for the ideal sheaf: if
`EllipticFibrationAutoequivalenceStatement` holds (stated for `diagIdeal f = C_f[-1]`), then for
every elliptic
`X`-fibration `f : Y ⟶ X`, `Φ_{𝓘_{Δ_f}}` induces an autoequivalence of `D^b_coh(Y)`, with
`𝓘_{Δ_f}` the ideal sheaf of the diagonal in degree zero. -/
theorem isEquivalenceOn_transformOver_idealSheaf_of_diagIdeal (h :
    EllipticFibrationAutoequivalenceStatement B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEllipticFibration hZ f) :
    IsEquivalenceOn (DbCoh Y) (DbCoh Y) (transformOver f f (idealSheaf f)) :=
  isEquivalenceOn_transformOver_of_iso f f (nonempty_diagIdeal_iso f hf.isProper).some
    (h hZ f hf)

end RelativeFM.Spaces.Elliptic
