/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Properness.Proposition62
import Spaces.Dbcoh.Reflecting
import Spaces.Statements.Main
import Spaces.QuasiPerfectRest.Theorem518

/-!
# GL26 Theorem 1.3: `f`-perfect, coherent test objects, `f`-quasi-perfect

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Theorem 1.3** (`thm:stacky_all_coincide`; proved in §6, `sec:properness`): let `f : Y ⟶ X` be a
proper morphism of Noetherian algebraic spaces.  For `E ∈ D_qc(Y)` pseudo-coherent, the following
are equivalent:

1. `E` is `f`-perfect;
2. `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)`;
3. `E` is `f`-quasi-perfect.

## What is proved

* `isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent`,
  `dbCoh_tensorObj_pull_of_isRelativelyPerfect`: (1) ⇔ (3) and (1) ⇒ (2), from Proposition 6.2
  (`h62 : IsRelativelyPerfectIffIsQuasiPerfectStatement`, proved:
  `isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`, `Spaces/Properness/Converse.lean`) and tagged
  AxiomMath inputs.
* `isQuasiPerfect_of_dbCoh_tensor`: (2) ⇒ (3), **conditional on `ClosedPointResidueStatement`**
  (below), by GL26's proof.
* `isRelativelyPerfect_tfae_of_closedPointResidue`: `Statements.IsRelativelyPerfectTFAEStatement`,
  conditional on that statement only (besides
  `h62`, and `h312c`, GL26 Proposition 3.12, proved in `SpacesVerified`).

## The residual-space step

`ClosedPointResidueStatement`: every closed point `p` of a Noetherian algebraic space `X` has a
representative `i : Spec k ⟶ X` with `Ri_*𝒪_{Spec k}` pseudo-coherent.  In GL26's proof: the
residual space `Z_p ⟶ X` at `p` (Stacks 06QZ, 06R0) is `Spec k` for a field `k` (0H1R) and, `p`
being closed, a closed immersion (0H1U), so `Ri_*𝒪_{Spec k} ∈ D^b_coh(X)`.  AxiomMath has 0H1U
(`IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion`,
`Spaces/Decent/ResidualSpaceClosedPoint.lean`, 59 modules beyond the `Spaces` closure) and the
pseudo-coherence of `i_*𝒪` for a closed immersion `i` into a Noetherian space
(`isPseudoCoherent_single_structureSheafPushforward`, with
`derivedModulePushforwardStructureModuleIso`; their modules have `MilnorPatching.Relative` in
their closure, so this step is proved in `SpacesVerified`, `closedPointResidue`, which gives
Theorem 1.3 as printed, `isRelativelyPerfect_tfae_unconditional`).

## Proof of (2) ⇒ (3) (GL26's)

Let `Q ∈ Perf(Y)`.  Taking `A = 𝒪_X` in (2), `E ∈ D^b_coh(Y)`, so `M = Rf_*(E ⊗^L Q) ∈ D^b_coh(X)`
(`f` proper, Stacks 08GK).  For a closed point `p` and `i` as in the residual-space step, (2) for
`A = Ri_*𝒪` gives `Q ⊗^L E ⊗^L Lf^*Ri_*𝒪 ∈ D^b_qc(Y)`, hence
`M ⊗^L Ri_*𝒪 ≅ Rf_*(E ⊗^L Q ⊗^L Lf^*Ri_*𝒪) ∈ D^b_qc(X)` (projection formula, Lemma 4.3), and
`Li^*M ∈ D^b_qc(Spec k)` by Lemma 3.3.  So every closed point has a representative at which the
derived fibre of `M` is bounded, and `M` is perfect by Proposition 3.12 (closed-point variant
⇒ (1); GL26 says: Lemma 6.7 and every point specializes to a closed point).

GL26 says "(1) ⇒ (2) is immediate": boundedness is (1), and `E ⊗^L Lf^*A` is pseudo-coherent as a
tensor product of pseudo-coherent objects on a Noetherian space (Stacks 09J9, 08H4).

## Remark

`COVERAGE.md` describes Theorem 1.3 as "Proposition 6.2 + Proposition 6.8"; it is not a
consequence of these two (the proof of Proposition 6.8, "⇐", uses Theorem 1.3, (2) ⇒ (1)): (2) ⇒ (3)
is the separate argument above.

## Non-vacuity

`Spaces/Properness/NonVacuity.lean` (`isQuasiPerfect_of_isRelativelyPerfect_nonVacuity`): a
Noetherian base, `f = 𝟙` proper, `E = 0` pseudo-coherent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Properness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness
  RelativeFM.Spaces.RelPerfect RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **The residual-space step of Theorem 1.3** (`thm:stacky_all_coincide`, (2) ⇒ (3); stated here
and proved in `SpacesVerified`, `closedPointResidue`; module docstring): every closed point `p` of
a Noetherian algebraic space `X` has a representative `i : Spec k ⟶ X` such that `Ri_*𝒪_{Spec k}`
is pseudo-coherent.  GL26: the
residual space at a closed point is a closed immersion `Spec k ⟶ X` (Stacks 06QZ, 0H1R, 0H1U),
so `Ri_*𝒪_{Spec k} ∈ D^b_coh(X)`. -/
def ClosedPointResidueStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}, IsNoetherianSpace hZ X →
    ∀ p : Pts X, IsClosedPt p →
      ∃ x : Representative X, x.Represents p ∧
        IsPseudoCoherent X ((push x.hom).obj (unitD x.space))

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Theorem

variable (h62 : IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h312c : Dbcoh.PerfOfFibreBoundedSomeClosedStatement B S hS)
  (hR : ClosedPointResidueStatement B S hS)
  (h08IK : Tag08IKInput B S hS) (h08IKl : LP26.Tag08IKInput B S hS)
  (h08GK : Tag08GKInput B S hS) (hps : ProperFiniteTypeSupportInput B S hS)
  (hft : CoherentFiniteTypeInput B S hS) (hpt : PerfectTensorPseudoCoherentInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hcons : Conservative.AffinePushforwardConservativeInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : Dbcoh.TensorIsLEInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)

include h62 h08IK in
/-- **Theorem 1.3, (1) ⇔ (3)** (`thm:stacky_all_coincide`): for a proper morphism `f : Y ⟶ X` of
Noetherian algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent, `E` is `f`-perfect iff it is
`f`-quasi-perfect.  This is Proposition 6.2 (`h62`, proved by
`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), a pseudo-coherent object of `D_qc(Y)` being in
`D^-_coh(Y)` (Stacks 08IK). -/
theorem isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent (hX : IsNoetherianSpace hZ X) (hY
    : IsNoetherianSpace hZ Y)
    (hf : IsProperHom f) {E : D B S hS Y} (hEq : Dqc Y E) (hEpc : IsPseudoCoherent Y E) :
    IsRelativelyPerfect f E ↔ IsQuasiPerfect f E :=
  (h62 hZ f hX hY hf E (dminusCoh_of_isPseudoCoherent h08IK hZ hY hEq hEpc)).1

include h08IKl h08F4 h08F5 hPq h08H4 h08HP h073B hqcs hiso hle hpt in
/-- **Theorem 1.3, (1) ⇒ (2)** (`thm:stacky_all_coincide`): for `Y` Noetherian and `E ∈ D_qc(Y)`
pseudo-coherent and `f`-perfect, `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for every `A ∈ D^b_coh(X)`: it is
bounded by `f`-perfectness and pseudo-coherent as a tensor product of pseudo-coherent objects
(Stacks 08H4, 09J9). -/
theorem dbCoh_tensorObj_pull_of_isRelativelyPerfect (hY : IsNoetherianSpace hZ Y) {E : D B S hS Y}
    (hEq : Dqc Y E)
    (hEpc : IsPseudoCoherent Y E) (h : IsRelativelyPerfect f E) (A : D B S hS X)
    (hA : DbCoh X A) : DbCoh Y (tensorObj E ((pull f).obj A)) :=
  ⟨h.2 A hA.1, Dbcoh.isPseudoCoherent_tensorObj h08IKl hZ hY h08F5 hPq h08HP h073B hqcs hiso
    hle hpt hEq hEpc (h08F4 f A hA.1.2) (h08H4 f A hA.2)⟩

include h312c hR h08IK h08GK hps hft hpt h08F4 h08F5 h08FA h08FAb hPq h08IN hO hLE hGE hGEt hLEt
  hcons in
/-- **Theorem 1.3, (2) ⇒ (3)** (`thm:stacky_all_coincide`), **conditional on
`ClosedPointResidueStatement`** (`hR`; `h312c`, GL26 Proposition 3.12, is proved in
`SpacesVerified`).  Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and
`E ∈ D_qc(Y)` pseudo-coherent.  If `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)`, then `E`
is `f`-quasi-perfect.  GL26's proof (module docstring). -/
theorem isQuasiPerfect_of_dbCoh_tensor (hX : IsNoetherianSpace hZ X)
    (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f) {E : D B S hS Y} (hEq : Dqc Y E)
    (hEpc : IsPseudoCoherent Y E)
    (h2 : ∀ A : D B S hS X, DbCoh X A → DbCoh Y (tensorObj E ((pull f).obj A))) :
    IsQuasiPerfect f E := by
  refine ⟨hEq, fun Q hQ => ?_⟩
  have hfqc : IsQuasiCompact B S hS f.hom := hf.2.1.2
  have hfqs : IsQuasiSeparated B S hS f.hom := isQuasiSeparated_of_isSeparated B S hS hf.1
  -- `E ∈ D^b_qc(Y)`: take `A = 𝒪_X`
  have hOc : DbCoh X (unitD X) :=
    ⟨Perfectness.dbqc_unitD hO X,
      LP26.perfectPseudoCoherent X (QuasiPerfectRest.perf_structureObj X)⟩
  have hEb : Dbqc Y E :=
    Perfectness.dbqc_of_iso (((tensor Y).obj E).mapIso (pullUnitIso f) ≪≫
      (smallEtaleDerivedTensorProduct B S hS Y).unitIso E) (h2 _ hOc).1
  -- `M = Rf_*(E ⊗^L Q) ∈ D^b_coh(X)`
  have hQf := hasFiniteFlatDimension_of_perf hPq h08F5 hGEt hLEt hY.1 hQ
  let bE : tensorObj Q E ≅ tensorObj E Q := ((tensorBraiding Y).app E).app Q |>.symm
  have hMY : DbCoh Y (tensorObj E Q) :=
    ⟨Perfectness.dbqc_of_iso bE (hQf.2 E hEb),
      isPseudoCoherent_of_iso bE (hpt (Z := Y) Q E hQ hEpc)⟩
  have hM : DbCoh X ((push f).obj (tensorObj E Q)) :=
    dbCoh_push_of_isProper h08IK h08GK hps hft hZ f hY hX hf hMY
  refine h312c hZ hX.1 hX.2.1 hM.1 hM.2 fun p hp => ?_
  obtain ⟨x, hx, hxc⟩ := hR hZ hX p hp
  refine ⟨x, hx, ?_⟩
  -- condition (3) of Proposition 3.12 for `M` at `x`, then Lemma 3.3
  have hA : Dbqc X ((push x.hom).obj (unitD x.space)) :=
    dbqc_push_representative_unitD h08FA hLE hGE hO hZ hX.2.1 x
  let L := (pull f).obj ((push x.hom).obj (unitD x.space))
  have h₁ : Dbqc Y (tensorObj E L) := (h2 _ ⟨hA, hxc⟩).1
  have h₂ : Dbqc Y (tensorObj Q (tensorObj E L)) := hQf.2 _ h₁
  let e₁ : tensorObj (tensorObj E Q) L ≅ tensorObj Q (tensorObj E L) :=
    ((tensor Y).flip.obj L).mapIso (((tensorBraiding Y).app E).app Q) ≪≫
      (tensorAssoc E L).app Q
  have h₃ : Dbqc Y (tensorObj (tensorObj E Q) L) := Perfectness.dbqc_of_iso e₁.symm h₂
  have h₄ := dbqc_push_of_isQuasiCompact_of_isQuasiSeparated h08FA h08FAb f hfqc hfqs hX.1 h₃
  have := h08IN f hfqc hfqs (tensorObj E Q) hMY.1.2 _ hA.2
  exact dbqc_pull_representative_of_dbqc_tensorObj_push h08F4 h08IN hcons hLE hGE hO hZ hX.2.1 x
      hM.1.2
    (Perfectness.dbqc_of_iso (asIso (BaseChange.projectionFormulaMap f (tensorObj E Q) _)).symm h₄)

include h62 h312c hR h08IK h08IKl h08GK hps hft hpt h08F4 h08F5 h08FA h08FAb hPq h08IN hO hLE hGE
  hGEt hLEt hcons h08H4 h08HP h073B hqcs hiso hle in
/-- **Theorem 1.3** (`thm:stacky_all_coincide`), the statement of the paper
(`Statements.IsRelativelyPerfectTFAEStatement`), **conditional on `ClosedPointResidueStatement`**
(`hR`, the residual-space step of (2) ⇒ (3), proved in `SpacesVerified`; module docstring).  The
other statement hypotheses are proved: `h62` is Proposition 6.2
(`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), `h312c` is GL26 Proposition 3.12, closed-point
variant (`SpacesVerified`).  (1) ⇔ (3):
`isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent`; (1) ⇒ (2):
`dbCoh_tensorObj_pull_of_isRelativelyPerfect`; (2) ⇒ (3): `isQuasiPerfect_of_dbCoh_tensor`. -/
theorem isRelativelyPerfect_tfae_of_closedPointResidue : IsRelativelyPerfectTFAEStatement B S hS :=
    by
  intro hZ X Y f hX hY hf E hEq hEpc
  tfae_have 1 ↔ 3 := isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent h62 h08IK hZ f hX hY
      hf hEq hEpc
  tfae_have 1 → 2 := fun h A hA =>
    dbCoh_tensorObj_pull_of_isRelativelyPerfect h08IKl hpt h08F4 h08F5 hPq h08H4 h08HP h073B hqcs
        hiso hle hZ f
      hY hEq hEpc h A hA
  tfae_have 2 → 3 := isQuasiPerfect_of_dbCoh_tensor h312c hR h08IK h08GK hps hft hpt h08F4 h08F5
    h08FA h08FAb hPq h08IN hO hLE hGE hGEt hLEt hcons hZ f hX hY hf hEq hEpc
  tfae_finish

end Theorem

end RelativeFM.Spaces.Properness
