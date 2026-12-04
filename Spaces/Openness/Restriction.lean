/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.DescentAscent.Generation

/-!
# Transport of "fully faithful (an equivalence) on a subcategory"

Used in GL26 §12 (`sec:loci`), over algebraic spaces, where a fibre transform is replaced by an
isomorphic one between equivalent categories ("pseudofunctoriality identifies the fibre
kernels", proofs of Lemma 12.2, Corollary 12.4 and Theorem 12.9).

For functors `F : C ⥤ D`, `F' : C' ⥤ D'` and fully faithful `G₁ : C' ⥤ C`, `G₂ : D ⥤ D'` with
`F' ≅ G₁ ⋙ F ⋙ G₂`, and object properties `P'`, `P`, `Q`, `Q'` matched by `G₁`, `G₂` up to
isomorphism: if `F` restricts to a fully faithful functor (resp. an equivalence) `P → Q`, then
`F'` restricts to one `P' → Q'` (`fFOrEquivOn_conj`).  The notions are
`Statements.FullyFaithfulOn`, `IsEquivalenceOn`, `FFOrEquivOn`.
-/

open CategoryTheory

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces.Statements RelativeFM.Spaces.DescentAscent

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {C' : Type*} [Category* C']
  {D' : Type*} [Category* D']

/-- **Conjugation by fully faithful functors, fully faithful case**: let `F' ≅ G₁ ⋙ F ⋙ G₂` with
`G₁`, `G₂` fully faithful, `G₁` mapping `P'` into `P` and `G₂` mapping `Q` into `Q'`.  If `F`
restricts to a fully faithful functor `P → Q`, then `F'` restricts to one `P' → Q'`. -/
theorem fullyFaithfulOn_conj {P' : ObjectProperty C'} {P : ObjectProperty C}
    {Q : ObjectProperty D} {Q' : ObjectProperty D'} [Q'.IsClosedUnderIsomorphisms]
    (G₁ : C' ⥤ C) [G₁.Full] [G₁.Faithful] (G₂ : D ⥤ D') [G₂.Full] [G₂.Faithful] {F : C ⥤ D}
    {F' : C' ⥤ D'} (e : F' ≅ G₁ ⋙ F ⋙ G₂) (hP : ∀ X, P' X → P (G₁.obj X))
    (hQ : ∀ Y, Q Y → Q' (G₂.obj Y)) (h : FullyFaithfulOn P Q F) : FullyFaithfulOn P' Q' F' := by
  rw [fullyFaithfulOn_iff] at h ⊢
  obtain ⟨hm, hb⟩ := h
  refine ⟨fun X hX => Q'.prop_of_iso (e.app X).symm (hQ _ (hm _ (hP X hX))),
    fun X Y hX hY => ?_⟩
  have hc : (F'.map : (X ⟶ Y) → _) =
      (Iso.homCongr (e.app X).symm (e.app Y).symm) ∘ G₂.map ∘ F.map ∘ G₁.map := by
    funext g
    simpa [Iso.homCongr] using (NatIso.naturality_2 e g).symm
  rw [hc]
  exact (Iso.homCongr (e.app X).symm (e.app Y).symm).bijective.comp
    (((Functor.FullyFaithful.ofFullyFaithful G₂).map_bijective _ _).comp
      ((hb _ _ (hP X hX) (hP Y hY)).comp
        ((Functor.FullyFaithful.ofFullyFaithful G₁).map_bijective X Y)))

/-- **Conjugation by fully faithful functors, equivalences**: as `fullyFaithfulOn_conj`, with
moreover every object of `P` isomorphic to the image under `G₁` of one of `P'` and every object
of `Q'` isomorphic to the image under `G₂` of one of `Q`.  If `F` restricts to an equivalence
`P → Q`, then `F'` restricts to one `P' → Q'`. -/
theorem isEquivalenceOn_conj {P' : ObjectProperty C'} {P : ObjectProperty C}
    {Q : ObjectProperty D} {Q' : ObjectProperty D'} [Q'.IsClosedUnderIsomorphisms]
    (G₁ : C' ⥤ C) [G₁.Full] [G₁.Faithful] (G₂ : D ⥤ D') [G₂.Full] [G₂.Faithful] {F : C ⥤ D}
    {F' : C' ⥤ D'} (e : F' ≅ G₁ ⋙ F ⋙ G₂) (hP : ∀ X, P' X → P (G₁.obj X))
    (hPes : ∀ X, P X → ∃ X', P' X' ∧ Nonempty (X ≅ G₁.obj X'))
    (hQ : ∀ Y, Q Y → Q' (G₂.obj Y))
    (hQes : ∀ Y', Q' Y' → ∃ Y, Q Y ∧ Nonempty (Y' ≅ G₂.obj Y))
    (h : IsEquivalenceOn P Q F) : IsEquivalenceOn P' Q' F' := by
  rw [isEquivalenceOn_iff] at h ⊢
  refine ⟨fullyFaithfulOn_conj G₁ G₂ e hP hQ h.1, fun Y' hY' => ?_⟩
  obtain ⟨Y, hY, ⟨i⟩⟩ := hQes Y' hY'
  obtain ⟨X, hX, ⟨j⟩⟩ := h.2 Y hY
  obtain ⟨X', hX', ⟨k⟩⟩ := hPes X hX
  exact ⟨X', hX', ⟨i ≪≫ G₂.mapIso (j ≪≫ F.mapIso k) ≪≫ (e.app X').symm⟩⟩

/-- **Conjugation by fully faithful functors** (`fullyFaithfulOn_conj`, `isEquivalenceOn_conj`),
for GL26's "fully faithful (resp. an equivalence)". -/
theorem fFOrEquivOn_conj (equiv : Bool) {P' : ObjectProperty C'} {P : ObjectProperty C}
    {Q : ObjectProperty D} {Q' : ObjectProperty D'} [Q'.IsClosedUnderIsomorphisms]
    (G₁ : C' ⥤ C) [G₁.Full] [G₁.Faithful] (G₂ : D ⥤ D') [G₂.Full] [G₂.Faithful] {F : C ⥤ D}
    {F' : C' ⥤ D'} (e : F' ≅ G₁ ⋙ F ⋙ G₂) (hP : ∀ X, P' X → P (G₁.obj X))
    (hPes : ∀ X, P X → ∃ X', P' X' ∧ Nonempty (X ≅ G₁.obj X'))
    (hQ : ∀ Y, Q Y → Q' (G₂.obj Y))
    (hQes : ∀ Y', Q' Y' → ∃ Y, Q Y ∧ Nonempty (Y' ≅ G₂.obj Y))
    (h : FFOrEquivOn equiv P Q F) : FFOrEquivOn equiv P' Q' F' := by
  cases equiv
  · exact fullyFaithfulOn_conj G₁ G₂ e hP hQ h
  · exact isEquivalenceOn_conj G₁ G₂ e hP hPes hQ hQes h

end RelativeFM.Spaces.Openness
