/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.ClopenSplit
import Spaces.Mates.TorConverse
import Spaces.Mates.DeltaQc
import StacksFrontier.AlgebraicGeometry.Spaces.ClopenPointSetDecomposition
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionPoints
import StacksFrontier.AlgebraicGeometry.Spaces.UnramifiedDiagonal
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartBaseChange

/-!
# Lank 2026c, Proposition 1.4: `Ls^*` is essentially dense for `s` separated étale

**Lank 2026c, Proposition 1.4**, as used in the proof of GL26 **Lemma 7.20**
(`lem:characterize_tor-independence`), (1) ⟹ (3): for a separated étale morphism `s : Y ⟶ X` of
quasi-compact quasi-separated algebraic spaces, every `F ∈ D_qc(Y)` is a retract of `Ls^*E` for
some `E ∈ D_qc(X)`.  This proves `EssentialDensityStatement` of `Spaces/Mates/TorConverse.lean`.

## Results

* `SepEtale.exists_retract_pull_push`: for `s : Y ⟶ X` étale, separated, quasi-compact and
  quasi-separated and `F ∈ D_qc(Y)`, `F` is a retract of `Ls^* Rs_* F` (on `D(𝒪)`; the spaces
  need not be quasi-compact or quasi-separated).
* **`essentialDensity : EssentialDensityStatement hZ h08F4 h08FA`**: the statement on `D_qc` of
  quasi-compact quasi-separated spaces, with `E = Rs_*F`.
* `essentiallyDense₀_pull`: `Ls^* : D_qc(X) ⥤ D_qc(Y)` is essentially dense in the sense of
  GL26 §2.1 (`RelativeFM.EssentiallyDense₀`), the hypothesis of GL26 Lemma 2.3 (3).

* `SepEtale.exists_iso_biprod_pull_push`: the direct summand form, `Ls^* Rs_* F ≅ F ⊕ G'` with
  `G' ∈ D_qc(Y)` (on `D(𝒪)`).

The statement wanted, as confirmed by the author of Lank 2026c, is the retract form, for `s`
separated étale between quasi-compact quasi-separated spaces on `D_qc`; the two forms are
equivalent since `D_qc` is idempotent complete.  The summand form is
proved here directly (it is what the proof gives), without idempotent completeness.

## Proof

Let `W = Y ×_X Y` with projections `p₁, p₂` and diagonal `Δ`.

1. *Geometry* (`SepEtale.exists_complement`): `Δ` is an open immersion (`s` is unramified,
   Stacks 05W1, AxiomMath's `isOpenImmersion_diagonal_of_isUnramified`) and a closed immersion
   (`s` is separated), so its image in `|W|` is open and closed, and its complement is the image
   of an open and closed subspace `j : V ⟶ W` (AxiomMath's
   `exists_clopen_subspace_decomposition_of_isClopen`; this is the argument of AxiomMath's
   `exists_diagonalComplement_decomposition`, repeated from results inside the import closure).
   `Δ` and `j` are flat, quasi-compact, quasi-separated monomorphisms.
2. *Splitting* (`Spaces/Mates/ClopenSplit.lean`): the unit `G ⟶ RΔ_* LΔ^* G` has a section for
   `G ∈ D_qc(W)`.
3. *Base change*: `Ls^* Rs_* F ≅ Rp₂_* Lp₁^* F` (flat base change, Stacks 08IR), and
   `Rp₂_* RΔ_* LΔ^* Lp₁^* F ≅ F` (`diagIso`: `Δ ≫ p₁ = 𝟙 = Δ ≫ p₂`).  With `G = Lp₁^*F`, the
   section of step 2 exhibits `F` as a retract of `Ls^* Rs_* F` (`exists_retract_of_section`),
   and the decomposition `G ≅ RΔ_*LΔ^*G ⊕ Rj_*Lj^*G` gives the summand form
   (`nonempty_iso_biprod_of_isIso`), with `G' = Rp₂_* Rj_* Lj^* Lp₁^* F`.

No sheaf-level computation is used: AxiomMath's Stacks 0HAP (`counitSplitEpiOfSeparatedEtale`,
the underived statement for modules) is not needed.

## Assumptions

Tagged AxiomMath inputs only, all already in the tree (no new input): `Tag08IRInput`,
`CompIsoAgreeInput`, `TorIndependentOfFlatInput`, `TorIndependentSymmInput`, `Tag08F4Input`,
`Tag08FAInput`, `Tag06UQInput`, `Conservative.FlatPullbackExactInput`,
`Conservative.FlatPullbackSupportInput`, `LP26.SupportEmptyInput`.  AxiomMath theorems used
directly lie inside the import closure of `Spaces`.

## Non-vacuity

`isEtale_isSeparated_id`: the identity of a space is étale and separated, so the hypotheses on
`s` are satisfiable (and `Sp` is inhabited, `nonempty_sp`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.Mates

/- `tensorPullPushData` is a `def` (see its docstring); the proofs of this file read its
components through instance search, so it is reducible here. -/
set_option allowUnsafeReducibility true in
attribute [local reducible] RelativeFM.Spaces.BaseChange.tensorPullPushData

/- `pullPseudofunctor` is a `def` (see its docstring); the proofs of this file read its components
through instance search, so it is reducible here. -/
set_option allowUnsafeReducibility true in
attribute [local reducible] RelativeFM.Spaces.BaseChange.pullPseudofunctor

open RelativeFM.Spaces RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace SepEtale

variable {Y X : AlgebraicSpaces B S hS} (s : Y ⟶ X)

/-- The fibre square `Y ×_X Y` (AxiomMath's `AlgebraicSpaces.fiberProduct`). -/
abbrev sq : AlgebraicSpaces B S hS := AlgebraicSpaces.fiberProduct B S hS s s

/-- The first projection. -/
abbrev p₁ : sq s ⟶ Y := ObjectProperty.homMk (pullback.fst s.hom s.hom)

/-- The second projection. -/
abbrev p₂ : sq s ⟶ Y := ObjectProperty.homMk (pullback.snd s.hom s.hom)

/-- The diagonal `Δ : Y ⟶ Y ×_X Y`. -/
abbrev diag : Y ⟶ sq s := ObjectProperty.homMk (pullback.diagonal s.hom)

lemma diag_p₁ : diag s ≫ p₁ s = 𝟙 Y :=
  ObjectProperty.hom_ext _ (pullback.diagonal_fst s.hom)

lemma diag_p₂ : diag s ≫ p₂ s = 𝟙 Y :=
  ObjectProperty.hom_ext _ (pullback.diagonal_snd s.hom)

instance mono_diag : Mono (diag s) := mono_of_mono_fac (diag_p₁ s)

attribute [local instance] pointTopology

/-- The complement of the diagonal of a separated étale morphism `s`: an algebraic space `V` with
a flat, quasi-compact, quasi-separated monomorphism `j : V ⟶ Y ×_X Y` whose image in
`|Y ×_X Y|` is the complement of the image of the diagonal (the diagonal is open and closed). -/
theorem exists_complement (het : IsEtale B S hS s.hom) (hsep : IsSeparated B S hS s.hom) :
    ∃ (V : AlgebraicSpaces B S hS) (j : V ⟶ sq s), Mono j ∧ IsFlatHom j ∧
      IsQuasiCompact B S hS j.hom ∧ IsQuasiSeparated B S hS j.hom ∧
      Set.range (pointsMap B S hS V.1 j.hom) =
        (Set.range (pointsMap B S hS Y.1 (diag s).hom))ᶜ := by
  have hΔo : IsOpenImmersion B S hS (pullback.diagonal s.hom) :=
    isOpenImmersion_diagonal_of_isUnramified B S hS Y.2 X.2 s.hom
      (isUnramified_of_isEtale B S hS het)
  have hW := isAlgebraicSpace_pullback B S hS s.hom s.hom Y.2 Y.2 X.2
  have hopen := isOpen_range_pointsMap_of_isOpenImmersion B S hS (pullback.diagonal s.hom) hΔo
  have hclosed := isClosed_range_pointsMap_of_isClosedImmersion B S hS hW
    (pullback.diagonal s.hom) hsep
  obtain ⟨C, D', hCo, hCc, -, -, -, -, -, hC⟩ :=
    exists_clopen_subspace_decomposition_of_isClopen B S hS hW _ hopen hclosed
  have hmono : Mono C.ι := mono_of_isOpenImmersion B S hS C.ι hCo.2
  refine ⟨⟨C.toFunctor, hCo.1⟩, ObjectProperty.homMk C.ι, ?_, ?_, ?_, ?_, hC⟩
  · exact (ObjectProperty.ι _).mono_of_mono_map hmono
  · exact isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hCo.2)
  · exact isQuasiCompact_of_isClosedImmersion' B S hS hCc.2
  · exact isQuasiSeparated_of_mono B S hS _ hmono

/-- The diagonal of an étale morphism is flat: it is an open immersion (Stacks 05W1). -/
theorem isFlat_diag (het : IsEtale B S hS s.hom) : IsFlatHom (diag s) :=
  isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS
    (isOpenImmersion_diagonal_of_isUnramified B S hS Y.2 X.2 s.hom
      (isUnramified_of_isEtale B S hS het)))

/-- The diagonal of a separated morphism is quasi-compact: it is a closed immersion. -/
theorem isQuasiCompact_diag (hsep : IsSeparated B S hS s.hom) :
    IsQuasiCompact B S hS (diag s).hom :=
  isQuasiCompact_of_isClosedImmersion' B S hS hsep

/-- The diagonal is quasi-separated: it is a monomorphism. -/
theorem isQuasiSeparated_diag : IsQuasiSeparated B S hS (diag s).hom :=
  isQuasiSeparated_of_mono B S hS _ (mono_of_mono_fac (pullback.diagonal_fst s.hom))

/-- `Lp₁^* ⋙ LΔ^* ≅ 𝟭`. -/
def diagPullIso : pull (p₁ s) ⋙ pull (diag s) ≅ 𝟭 (D B S hS Y) :=
  (pullComp B S hS (diag s) (p₁ s)).symm ≪≫ eqToIso (by rw [diag_p₁]) ≪≫
    (canon B S hS).idIso Y

/-- `RΔ_* ⋙ Rp₂_* ≅ 𝟭`. -/
def diagPushIso : push (diag s) ⋙ push (p₂ s) ≅ 𝟭 (D B S hS Y) :=
  ((pullPushData B S hS).pushComp (diag s) (p₂ s)).symm ≪≫ eqToIso (by rw [diag_p₂]) ≪≫
    (pullPushData B S hS).pushId Y

/-- `Rp₂_* RΔ_* LΔ^* Lp₁^* F ≅ F`. -/
def diagIso (F : D B S hS Y) :
    (push (p₂ s)).obj ((push (diag s)).obj ((pull (diag s)).obj ((pull (p₁ s)).obj F))) ≅ F :=
  (diagPushIso s).app _ ≪≫ (diagPullIso s).app F

variable (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (hTF : TorIndependentOfFlatInput B S hS) (hTS : TorIndependentSymmInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h06UQ : Tag06UQInput B S hS) (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)

include h08IR hA hTF hTS hempty h08F4 h08FA h06UQ hex hsupp in
/-- **Lank 2026c, Proposition 1.4** on `D(𝒪)`: for `s : Y ⟶ X` étale, separated, quasi-compact
and quasi-separated, every `F ∈ D_qc(Y)` is a retract of `Ls^* Rs_* F`. -/
theorem exists_retract_pull_push (het : IsEtale B S hS s.hom)
    (hsep : IsSeparated B S hS s.hom) (hqc : IsQuasiCompact B S hS s.hom)
    (hqs : IsQuasiSeparated B S hS s.hom) (F : D B S hS Y) (hF : Dqc Y F) :
    ∃ (i : F ⟶ (push s ⋙ pull s).obj F) (r : (push s ⋙ pull s).obj F ⟶ F), i ≫ r = 𝟙 F := by
  obtain ⟨V, j, hjm, hjfl, hjqc, hjqs, hj⟩ := exists_complement s het hsep
  have hsq := AlgebraicSpaces.isPullback_fiberProduct B S hS s s
  have hθ := isIso_theta_app_of_isFlat h08IR hA hTF hTS hsq hqc hqs
    (isFlat_of_isEtale B S hS het) F hF
  have hG : Dqc (sq s) ((pull (p₁ s)).obj F) := h08F4 (p₁ s) F hF
  obtain ⟨τ, hτ⟩ := exists_section_unit_of_clopen_pair h08IR hA hTF hTS (diag s) j hempty
    h08F4 h08FA h06UQ hex hsupp (isFlat_diag s het) (isQuasiCompact_diag s hsep)
    (isQuasiSeparated_diag s) hjfl hjqc hjqs
    (fun x => by
      by_cases hx : x ∈ Set.range (pointsMap B S hS Y.1 (diag s).hom)
      · exact Or.inl hx
      · exact Or.inr (hj ▸ hx))
    (fun x y h => by
      have hy : pointsMap B S hS V.1 j.hom y ∈
          (Set.range (pointsMap B S hS Y.1 (diag s).hom))ᶜ := hj ▸ ⟨y, rfl⟩
      exact hy ⟨x, h⟩)
    ((pull (p₁ s)).obj F) hG
  exact exists_retract_of_section hθ (diagIso s F) τ _ hτ

include h08IR hA hTF hTS hempty h08F4 h08FA h06UQ hex hsupp in
/-- **Lank 2026c, Proposition 1.4**, direct summand form: for `s : Y ⟶ X` étale, separated,
quasi-compact and quasi-separated and `F ∈ D_qc(Y)`, `Ls^* Rs_* F ≅ F ⊕ G'` for some
`G' ∈ D_qc(Y)`. -/
theorem exists_iso_biprod_pull_push (het : IsEtale B S hS s.hom)
    (hsep : IsSeparated B S hS s.hom) (hqc : IsQuasiCompact B S hS s.hom)
    (hqs : IsQuasiSeparated B S hS s.hom) (F : D B S hS Y) (hF : Dqc Y F) :
    ∃ G' : D B S hS Y, Dqc Y G' ∧ Nonempty ((push s ⋙ pull s).obj F ≅ F ⊞ G') := by
  obtain ⟨V, j, hjm, hjfl, hjqc, hjqs, hj⟩ := exists_complement s het hsep
  have hsq := AlgebraicSpaces.isPullback_fiberProduct B S hS s s
  have hθ := isIso_theta_app_of_isFlat h08IR hA hTF hTS hsq hqc hqs
    (isFlat_of_isEtale B S hS het) F hF
  have hG : Dqc (sq s) ((pull (p₁ s)).obj F) := h08F4 (p₁ s) F hF
  have hiso := isIso_unitPair_of_clopen_pair h08IR hA hTF hTS (diag s) j hempty
    h08F4 h08FA h06UQ hex hsupp (isFlat_diag s het) (isQuasiCompact_diag s hsep)
    (isQuasiSeparated_diag s) hjfl hjqc hjqs
    (fun x => by
      by_cases hx : x ∈ Set.range (pointsMap B S hS Y.1 (diag s).hom)
      · exact Or.inl hx
      · exact Or.inr (hj ▸ hx))
    (fun x y h => by
      have hy : pointsMap B S hS V.1 j.hom y ∈
          (Set.range (pointsMap B S hS Y.1 (diag s).hom))ᶜ := hj ▸ ⟨y, rfl⟩
      exact hy ⟨x, h⟩)
    ((pull (p₁ s)).obj F) hG
  have := delta_push (p₂ s)
  refine ⟨(push (p₂ s)).obj ((push j).obj ((pull j).obj ((pull (p₁ s)).obj F))),
    h08FA (p₂ s) (Kernels.isQuasiCompact_of_isPullback' hsq hqc)
      (Kernels.isQuasiSeparated_of_isPullback' hsq hqs) _
      (h08FA j hjqc hjqs _ (h08F4 j _ hG)), ?_⟩
  exact nonempty_iso_biprod_of_isIso hθ
    (asIso (unitPair (pullPushAdj (diag s)) (pullPushAdj j) ((pull (p₁ s)).obj F)))
    (diagIso s F)

end SepEtale

section Statement

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (hTF : TorIndependentOfFlatInput B S hS) (hTS : TorIndependentSymmInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h06UQ : Tag06UQInput B S hS) (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)

include h08IR hA hTF hTS hempty h06UQ hex hsupp in
/-- **Lank 2026c, Proposition 1.4** (`EssentialDensityStatement`, GL26 Lemma 7.20 (1) ⟹ (3)):
for a separated étale morphism `s : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces,
every `F ∈ D_qc(Y)` is a retract of `Ls^*E` for some `E ∈ D_qc(X)` (namely `E = Rs_*F`). -/
theorem essentialDensity : EssentialDensityStatement hZ h08F4 h08FA := by
  intro Y X s het hsep F
  obtain ⟨i, r, hir⟩ := SepEtale.exists_retract_pull_push s.hom h08IR hA hTF hTS hempty h08F4
    h08FA h06UQ hex hsupp het hsep (isQcqsHom s).qc (isQcqsHom s).qs F.obj F.property
  exact ⟨⟨(push s.hom).obj F.obj, h08FA s.hom (isQcqsHom s).qc (isQcqsHom s).qs F.obj F.property⟩,
    ⟨{ i := ObjectProperty.homMk i
       r := ObjectProperty.homMk r
       retract := ObjectProperty.hom_ext _ hir }⟩⟩

include h08IR hA hTF hTS hempty h06UQ hex hsupp in
/-- **Lank 2026c, Proposition 1.4**, in the terminology of GL26 §2.1: for a separated étale
morphism `s : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces,
`Ls^* : D_qc(X) ⥤ D_qc(Y)` is essentially dense (`RelativeFM.EssentiallyDense₀`: every object
of `D_qc(Y)` lies in `⟨Ls^*E⟩₁` for some `E`; here it is even a retract of `Ls^*E`), the
hypothesis of GL26 Lemma 2.3 (3) (`lem:prewhiskering_by_ess_dense_reflects_isos`). -/
theorem essentiallyDense₀_pull {Y X : Sp B S hS hZ} (s : Y ⟶ X)
    (het : IsEtale B S hS s.hom.hom) (hsep : IsSeparated B S hS s.hom.hom) :
    haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
    EssentiallyDense₀ ((dqcRestriction hZ h08F4 h08FA).pull s) :=
  haveI := dqcRestriction_isTriangulated hZ h08F4 h08FA h06UQ
  essentiallyDense₀_of_retract _ fun F =>
    essentialDensity hZ h08IR hA hTF hTS hempty h08F4 h08FA h06UQ hex hsupp s het hsep F

/-- Non-vacuity: the identity of an algebraic space is étale and separated. -/
theorem isEtale_isSeparated_id (X : AlgebraicSpaces B S hS) :
    IsEtale B S hS (𝟙 X : X ⟶ X).hom ∧ IsSeparated B S hS (𝟙 X : X ⟶ X).hom :=
  ⟨isEtale_of_isIso B S hS (𝟙 X.1), isSeparated_of_isIso B S hS (𝟙 X.1)⟩

end Statement

end RelativeFM.Spaces.Mates
