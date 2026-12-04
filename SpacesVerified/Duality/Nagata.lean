/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.RhoComposite
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.NagataCompactification.Nagata
import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceGeneralizations
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae

/-!
# Compactifications exist (Nagata, Stacks 0F4D), and so do the data defining `ρ`

GL26 `sec:duality_functors` defines `f^! := Lj^* ∘ p^×` for a compactification `f = p ∘ j` of a
separated morphism of finite type (Neeman 2023, Construction 9.4), which exists by Nagata's
theorem for algebraic spaces (Stacks 0F4D; Conrad–Lieblich–Olsson).  This file brings
AxiomMath's theorem (`AlgebraicGeometry.Space.hasCompactification_of_isSeparated_of_isFiniteType`)
to the structure `Spaces.Duality.Compactification`:

* `nonempty_compactification`: a separated morphism of finite type `f : Y ⟶ X` with `X`
  quasi-compact and quasi-separated has a compactification;
* `nonempty_rhoData`: for composable separated morphisms of finite type `f : Z ⟶ Y`,
  `g : Y ⟶ X` with `X`, `Y` quasi-compact and quasi-separated, the data `RhoData f g` defining
  `ρ(f,g)` (GL26 Lemma 2.21, `lem:neeman186`) exist: compactifications of `f`, `g` and of
  `p₁ ∘ j₂`, which is separated (Stacks 03KR) and of finite type;
* `exists_rhoData_isIso_rho_app_of_dplusQc`, `exists_rhoData_isIso_rho_app_of_isProper`,
  `exists_rhoData_isIso_rho_app_of_isProper_comp`: GL26
  Lemma 2.21, cases (4), (2), (3), for every composable pair of 1-morphisms of
  `(Sp/S)_{Noeth,sep,fp}`: a datum defining `ρ(f,g)` exists, and `ρ(f,g)` is invertible on
  `D^+_qc` (case (4)), on all of `D_qc` for `g` proper (case (2)) or `g ∘ f` proper (case (3)).

Nothing is assumed: every input is an AxiomMath theorem.

## Main results

* `nonempty_compactification`: Nagata's compactification theorem for algebraic spaces (Stacks 0F4D).
* `qcqs_compactification_space`: The compactifying space of a compactification over a quasi-compact
  and quasi-separated space is quasi-compact …
* `nonempty_rhoData`: The data defining `ρ(f,g)` exist (GL26 `lem:neeman186`; Neeman 2023, Theorem
  1.8 (iii)).
* `isFiniteType_of_isNoethSepFpHom`: A 1-morphism of `(Sp/S)_{Noeth,sep,fp}` is separated and of
  finite type.
* `nonempty_rhoData_of_isNoethSepFpHom`: The data defining `ρ(f,g)` exist for every composable pair
  of 1-morphisms of `(Sp/S)_{Noeth,sep,fp}` …
* `exists_rhoData_isIso_rho_app_of_dplusQc`: Lemma 2.21, case (4), for every composable pair
  (`lem:neeman186`; Neeman 2023, Theorem 1.8 (iii)).
* `exists_rhoData_isIso_rho_app_of_isProper`: Lemma 2.21, case (2), for every composable pair
  (`lem:neeman186`).
* `exists_rhoData_isIso_rho_app_of_isProper_comp`: Lemma 2.21, case (3), for every composable pair
  (`lem:neeman186`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- **Nagata's compactification theorem for algebraic spaces** (Stacks 0F4D), as used in GL26
`sec:duality_functors`: a separated morphism of finite type `f : Y ⟶ X` with `X` quasi-compact
and quasi-separated has a compactification `f = p ∘ j`. -/
theorem nonempty_compactification {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hsep : IsSeparated B S hS f.hom) (hft : IsFiniteType B S hS f.hom) :
    Nonempty (Compactification f) := by
  obtain ⟨Y', j, p, hY', hj, -, hp, hfac⟩ :=
    hasCompactification_of_isSeparated_of_isFiniteType hZ Y.2 X.2 hXqc hXqs f.hom hsep hft
  exact ⟨{ space := ⟨Y', hY'⟩
           j := ObjectProperty.homMk j
           p := ObjectProperty.homMk p
           isOpenImmersion_j := hj
           isProper_p := hp
           fac := ObjectProperty.hom_ext _ hfac }⟩

/-- The compactifying space of a compactification over a quasi-compact and quasi-separated
space is quasi-compact and quasi-separated. -/
theorem qcqs_compactification_space {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c : Compactification f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    IsQuasiCompactSpace B S hS c.space.1 ∧ IsAbsolutelyQuasiSeparated B S hS hZ c.space.1 :=
  ⟨isQuasiCompactSpace_source_of_isQuasiCompact B S hS X.2 hXqc c.isProper_p.2.1.2,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ c.space.2 hXqs
      (isQuasiSeparated_of_isSeparated B S hS c.isProper_p.1)⟩

/-- **The data defining `ρ(f,g)` exist** (GL26 `lem:neeman186`; Neeman 2023, Theorem 1.8 (iii)):
for composable separated morphisms of finite type `f : Z ⟶ Y`, `g : Y ⟶ X` with `X`, `Y`
quasi-compact and quasi-separated, there are compactifications of `f`, of `g` and of
`p₁ ∘ j₂ : Z̄ ⟶ Ȳ` (Stacks 0F4D). -/
theorem nonempty_rhoData {Z Y X : AlgebraicSpaces B S hS} (f : Z ⟶ Y) (g : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hfsep : IsSeparated B S hS f.hom) (hfft : IsFiniteType B S hS f.hom)
    (hgsep : IsSeparated B S hS g.hom) (hgft : IsFiniteType B S hS g.hom) :
    Nonempty (RhoData f g) := by
  obtain ⟨c₁⟩ := nonempty_compactification hZ f hYqc hYqs hfsep hfft
  obtain ⟨c₂⟩ := nonempty_compactification hZ g hXqc hXqs hgsep hgft
  have h₂ := qcqs_compactification_space hZ c₂ hXqc hXqs
  have hj₂sep : IsSeparated B S hS c₂.j.hom :=
    isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS c₂.isOpenImmersion_j)
  have hj₂ft : IsFiniteType B S hS c₂.j.hom :=
    ⟨tag06LT B S hS _ (isEtale_of_isOpenImmersion B S hS c₂.isOpenImmersion_j),
      isQuasiCompact_of_isQuasiCompactSpace B S hS hZ c₂.space.2 h₂.2 hYqc c₂.j.hom⟩
  obtain ⟨c₃⟩ := nonempty_compactification hZ (c₁.p ≫ c₂.j) h₂.1 h₂.2
    (isSeparated_comp B S hS c₁.p.hom c₂.j.hom c₁.isProper_p.1 hj₂sep)
    (isFiniteType_comp B S hS c₁.space.2 Y.2 c₂.space.2 c₁.p.hom c₂.j.hom c₁.isProper_p.2.1
      hj₂ft)
  exact ⟨⟨c₁, c₂, c₃⟩⟩

variable {hZ} in
/-- A 1-morphism of `(Sp/S)_{Noeth,sep,fp}` is separated and of finite type. -/
theorem isFiniteType_of_isNoethSepFpHom {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsNoethSepFpHom hZ f) : IsFiniteType B S hS f.hom :=
  ⟨isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.finitePresentation.1,
    hf.finitePresentation.2.1⟩

/-- **The data defining `ρ(f,g)` exist for every composable pair of 1-morphisms of
`(Sp/S)_{Noeth,sep,fp}`** (`nonempty_rhoData`). -/
theorem nonempty_rhoData_of_isNoethSepFpHom {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y}
    {g : Y ⟶ X} (hf : IsNoethSepFpHom hZ f) (hg : IsNoethSepFpHom hZ g) :
    Nonempty (RhoData f g) :=
  nonempty_rhoData hZ f g hf.noetherian_target.1 hf.noetherian_target.2.1
    hg.noetherian_target.1 hg.noetherian_target.2.1 hf.separated
    (isFiniteType_of_isNoethSepFpHom hf) hg.separated (isFiniteType_of_isNoethSepFpHom hg)

/-- **Lemma 2.21, case (4), for every composable pair** (`lem:neeman186`; Neeman 2023,
Theorem 1.8 (iii)): for composable 1-morphisms `f : Z ⟶ Y`, `g : Y ⟶ X` of
`(Sp/S)_{Noeth,sep,fp}`, compactifications defining `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` exist
(Nagata, Stacks 0F4D: `nonempty_rhoData`), and for any such datum `ρ(f,g)` is an isomorphism on
`D^+_qc(X)` (`isIso_rho_app_of_dplusQc`).  Non-vacuity: `f = g = 𝟙_{h_S}` over an affine Noetherian
base
(`nagata_nonVacuity`, `nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable_unconditional`).
The other cases of
Lemma 2.21: (1) `exists_rhoData_isIso_rho_of_hasFiniteTorDimension`,
(2) `exists_rhoData_isIso_rho_app_of_isProper`, (3) `exists_rhoData_isIso_rho_app_of_isProper_comp`.
-/
theorem exists_rhoData_isIso_rho_app_of_dplusQc {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y
    ⟶ X}
    (hf : IsNoethSepFpHom hZ f) (hg : IsNoethSepFpHom hZ g) :
    ∃ D : RhoData f g, ∀ (E : (Spaces.Dqc X).FullSubcategory), DplusQc X E.obj →
      IsIso ((rho D hg.noetherian_target hf.noetherian_target).app E) := by
  obtain ⟨D⟩ := nonempty_rhoData_of_isNoethSepFpHom hZ hf hg
  exact ⟨D, fun E hE => isIso_rho_app_of_dplusQc D _ _ E hE⟩

/-- **Lemma 2.21, case (2), for every composable pair** (`lem:neeman186`): for composable
1-morphisms `f`, `g` of `(Sp/S)_{Noeth,sep,fp}` with `g` proper, a datum defining `ρ(f,g)` exists
(`nonempty_rhoData`), and `ρ(f,g)` is an isomorphism on all of `D_qc(X)`
(`isIso_rho_app_of_isProper`). -/
theorem exists_rhoData_isIso_rho_app_of_isProper {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y
    ⟶ X}
    (hf : IsNoethSepFpHom hZ f) (hg : IsNoethSepFpHom hZ g) (hgp : IsProper B S hS g.hom) :
    ∃ D : RhoData f g, ∀ (E : (Spaces.Dqc X).FullSubcategory),
      IsIso ((rho D hg.noetherian_target hf.noetherian_target).app E) := by
  obtain ⟨D⟩ := nonempty_rhoData_of_isNoethSepFpHom hZ hf hg
  exact ⟨D, fun E => isIso_rho_app_of_isProper D _ _ hgp E⟩

/-- **Lemma 2.21, case (3), for every composable pair** (`lem:neeman186`): for composable
1-morphisms `f`, `g` of `(Sp/S)_{Noeth,sep,fp}` with `g ∘ f` proper, a datum defining `ρ(f,g)`
exists (`nonempty_rhoData`), and `ρ(f,g)` is an isomorphism on all of `D_qc(X)`
(`isIso_rho_app_of_isProper_comp`). -/
theorem exists_rhoData_isIso_rho_app_of_isProper_comp {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y}
    {g : Y ⟶ X} (hf : IsNoethSepFpHom hZ f) (hg : IsNoethSepFpHom hZ g)
    (hgfp : IsProper B S hS (f ≫ g).hom) :
    ∃ D : RhoData f g, ∀ (E : (Spaces.Dqc X).FullSubcategory),
      IsIso ((rho D hg.noetherian_target hf.noetherian_target).app E) := by
  obtain ⟨D⟩ := nonempty_rhoData_of_isNoethSepFpHom hZ hf hg
  exact ⟨D, fun E => isIso_rho_app_of_isProper_comp D _ _ hgfp E⟩

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.nonempty_compactification
#print axioms RelativeFM.SpacesVerified.Duality.nonempty_rhoData
#print axioms RelativeFM.SpacesVerified.Duality.isFiniteType_of_isNoethSepFpHom
#print axioms RelativeFM.SpacesVerified.Duality.exists_rhoData_isIso_rho_app_of_dplusQc
#print axioms RelativeFM.SpacesVerified.Duality.nonempty_rhoData_of_isNoethSepFpHom
#print axioms RelativeFM.SpacesVerified.Duality.exists_rhoData_isIso_rho_app_of_isProper
#print axioms RelativeFM.SpacesVerified.Duality.exists_rhoData_isIso_rho_app_of_isProper_comp
