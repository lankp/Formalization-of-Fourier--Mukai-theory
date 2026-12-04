/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.FlatBoundedBaseChange

/-!
# Base change after a flat map from a source of finite Tor dimension (Neeman, Lemma 6.2)

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), **Lemma 6.2**, for Noetherian algebraic spaces: given cartesian squares
```
U --u'--> W --u--> X
|e        |f       |g
v         v        v
V --v'--> Y --v--> Z
```
with `g` proper, `v` and `v'` flat and `e` of finite Tor dimension, `Lu'^*` takes the base
change map `Φ : Lu^*g^× ⟶ f^×Lv^*` of the right square to an isomorphism, on all of `D_qc(Z)`.

Proof ([Nee23]): the base change maps of the left square and of the rectangle are invertible by
[Nee23, Lemma 5.20 (i)] (`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`), and the map
of the rectangle is `Lu'^*Φ` followed by the map of the left square (Stacks 0E5F,
`upperTimesBaseChange_paste_app`).

"Of finite Tor dimension" is rendered by `Space.IsPerfect`, as in
`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`; the two agree for morphisms of finite
type of locally Noetherian spaces (Stacks 068B).

## Main results

* `isIso_pullQc_map_upperTimesBaseChange_app`: [Nee23, Lemma 6.2].
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {U W X V Y Z : AlgebraicSpaces B S hS} {u' : U ⟶ W} {e : U ⟶ V} {v' : V ⟶ Y} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **[Nee23, Lemma 6.2]** for Noetherian algebraic spaces: in cartesian squares
`U = W ×_Y V`, `W = X ×_Z Y` with `g : X ⟶ Z` proper, `v`, `v'` flat and `e : U ⟶ V` perfect
(of finite Tor dimension), `Lu'^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` of the right
square is an isomorphism for every `E ∈ D_qc(Z)`. -/
@[paper Nee23 "6.2" "for Noetherian algebraic spaces"]
theorem isIso_pullQc_map_upperTimesBaseChange_app (sq : IsPullback u f g v)
    (sq' : IsPullback u' e f v') (hg : IsQcqsHom hZ g) (hgp : IsProper B S hS g.hom)
    (hXN : IsNoetherian B S hS hZ X.1) (hZN : IsNoetherian B S hS hZ Z.1)
    (hYN : IsNoetherian B S hS hZ Y.1) (hVN : IsNoetherian B S hS hZ V.1)
    (hvf : IsFlat B S hS v.hom) (hv'f : IsFlat B S hS v'.hom)
    (he : Space.IsPerfect B S hS e.hom) (E : (Spaces.Dqc Z).FullSubcategory) :
    IsIso ((pullQc u').map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E)) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := isNoetherian_of_isProper' hZ f hYN hfp
  have hf : IsQcqsHom hZ f := isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1
  have hvv'f : IsFlat B S hS (v' ≫ v).hom :=
    isFlat_comp B S hS V.2 Y.2 Z.2 v'.hom v.hom hv'f hvf
  -- the rectangle and the left square, by [Nee23, Lemma 5.20 (i)]
  have ho := isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect hZ (sq'.paste_horiz sq) hg hgp
    hXN hZN hVN hvv'f he E
  have hl := isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect hZ sq' hf hfp hWN hYN hVN hv'f
    he ((pullQc v).obj E)
  rw [upperTimesBaseChange_paste_app hZ sq sq' hg hYN.1 hYN.2.1 hVN.1 hVN.2.1 hvf hv'f hvv'f E]
    at ho
  have h₁ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso u' u).app _).inv)) ho
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (IsIso.comp_isIso' hl
    (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso v' v).app E).hom)) h₁

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.isIso_pullQc_map_upperTimesBaseChange_app
