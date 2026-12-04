/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Elliptic.TwistRestriction
import Spaces.Elliptic.StructureTransform
import Spaces.Elliptic.KernelTriangle
import Spaces.Elliptic.SphericalFibre
import Spaces.Elliptic.Coherence
import Spaces.Elliptic.Central
import FourierMukai.SphericalTwist.Twist
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# GL26 Theorem 1.7: the twist `Φ_{C_π}` on `D^b_coh` of a spherical fibre

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`), the fibre statement (in GL26 by
Hernández Ruipérez–López Martín–Sancho de Salas 2009, Proposition 2.16), by the twist theorem of
Seidel–Thomas (`SphericalTwist.EvaluationData.isEquivalence_of_isSphericalFamily`).  For
`π : C ⟶ P`:

* `pullPushDbAdj`: the adjunction `Lπ^* ⊣ Rπ_*` between `D^b_coh(P)` and `D^b_coh(C)`, when both
  functors preserve `D^b_coh` (`π` flat; `π` proper, Stacks 08GK);
* `structureShiftDb X n`: `𝒪_X[n]` as an object of `D^b_coh(X)`, with
  `pullStructureShiftIso : Lπ^*(𝒪_P[n]) ≅ 𝒪_C[n]`;
* `isSphericalFamily_structureShiftDb`: the objects `𝒪_C[n]` form a spherical family of
  `D^b_coh(C)`, from facts about `Hom` groups of `D(𝒪_C)`;
* **`isEquivalence_resFunctor_diagCone`**: for `IsSphericalFibre π`, the restriction of
  `Φ_{C_π}` (`C_π` the cone of `𝒪 ⟶ RΔ_*𝒪`, `Elliptic.diagCone`) to `D^b_coh(C)` is an
  equivalence, given a lift `Lπ^*Rπ_* ≅ Φ_𝒪` of the counit, the semisimplicity of `D^b_coh(P)`,
  and a right adjoint of the restriction.

## Boundedness

The category is `D^b_coh(C)`: `Rπ_*F ∈ D^b_coh(P)` (hypothesis `hpush`) is what makes the groups
`Hom(𝒪_C[n], F)` finitely generated and almost all zero (`finite_of_adjunction`,
`bounded_of_adjunction`); `Lπ^*` preserves `D^b_coh` (`hpull`) only because `π` is flat, which is
where flatness of the fibration enters.

The triangulated structure of `D^b_coh` (`Dbcoh.isTriangulated_dbCoh`) is an instance argument.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Pretriangulated
  AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements
  RelativeFM.SphericalTwist

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {C P : AlgebraicSpaces B S hS} (π : C ⟶ P)
  [(DbCoh C).IsTriangulated] [(DbCoh P).IsTriangulated]
  (hpull : ∀ V, DbCoh P V → DbCoh C ((pull π).obj V))
  (hpush : ∀ F, DbCoh C F → DbCoh P ((push π).obj F))

/-- `Lπ^*` on `D^b_coh`. -/
abbrev pullDb : (DbCoh P).FullSubcategory ⥤ (DbCoh C).FullSubcategory :=
  (DbCoh C).lift ((DbCoh P).ι ⋙ pull π) fun V => hpull V.obj V.property

/-- `Rπ_*` on `D^b_coh`. -/
abbrev pushDb : (DbCoh C).FullSubcategory ⥤ (DbCoh P).FullSubcategory :=
  (DbCoh P).lift ((DbCoh C).ι ⋙ push π) fun F => hpush F.obj F.property

/-- The adjunction `Lπ^* ⊣ Rπ_*` on `D^b_coh`. -/
def pullPushDbAdj : pullDb π hpull ⊣ pushDb π hpush :=
  (pullPushAdj π).restrictFullyFaithful (DbCoh P).fullyFaithfulι (DbCoh C).fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

omit [(DbCoh C).IsTriangulated] [(DbCoh P).IsTriangulated] in
theorem map_pullPushDbAdj_counit_app (F : (DbCoh C).FullSubcategory) :
    (DbCoh C).ι.map ((pullPushDbAdj π hpull hpush).counit.app F) =
      (pullPushAdj π).counit.app F.obj := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (pullPushAdj π)
    (DbCoh P).fullyFaithfulι (DbCoh C).fullyFaithfulι (L := pullDb π hpull)
    (R := pushDb π hpush) (Iso.refl _) (Iso.refl _) F
  refine h.trans ?_
  simp

instance pushDb_additive : (pushDb π hpush).Additive := by
  have : (push π).Additive := (pullPushAdj π).right_adjoint_additive
  infer_instance

/-! ### The objects `𝒪[n]` of `D^b_coh` -/

/-- `𝒪_X[n]` as an object of `D^b_coh(X)`. -/
abbrev structureShiftDb (X : AlgebraicSpaces B S hS) [(DbCoh X).IsTriangulated] (n : ℤ) :
    (DbCoh X).FullSubcategory :=
  ⟨(structureObj X)⟦n⟧, (DbCoh X).le_shift n _ (dbCoh_structureObj X)⟩

/-- `Lπ^*(𝒪_P[n]) ≅ 𝒪_C[n]` in `D^b_coh(C)`. -/
def pullStructureShiftIso (n : ℤ) :
    (pullDb π hpull).obj (structureShiftDb P n) ≅ structureShiftDb C n :=
  (DbCoh C).isoMk (((pull π).commShiftIso n).app (structureObj P) ≪≫
    (shiftFunctor (D B S hS C) n).mapIso (pullStructureIso π))

omit [(DbCoh C).IsTriangulated] in
/-- `Hom(𝒪_P[n], 𝒪_P[m]) = 0` for `n ≠ m`, if `Hom(𝒪_P, 𝒪_P[k]) = 0` for `k ≠ 0`. -/
theorem hom_structureShiftDb_eq_zero
    (hext : ∀ k : ℤ, k ≠ 0 → ∀ g : structureObj P ⟶ (structureObj P)⟦k⟧, g = 0) (n m : ℤ)
    (h : n ≠ m) (g : structureShiftDb P n ⟶ structureShiftDb P m) : g = 0 := by
  ext
  let e := (shiftFunctorAdd' (D B S hS P) (m - n) n m (by omega)).app (structureObj P)
  obtain ⟨g₀, hg₀⟩ := (shiftFunctor (D B S hS P) n).map_surjective (g.hom ≫ e.hom)
  rw [hext (m - n) (by omega) g₀, Functor.map_zero] at hg₀
  have hg : g.hom = (g.hom ≫ e.hom) ≫ e.inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hg, ← hg₀, zero_comp]
  rfl

/-- Every endomorphism of `𝒪_C[n]` is induced by an endomorphism of `𝒪_P[n]`, if every
endomorphism of `𝒪_C` is the pullback of one of `𝒪_P`. -/
theorem exists_indHom_structureShiftDb
    (hend : ∀ t : structureObj C ⟶ structureObj C, ∃ s : structureObj P ⟶ structureObj P,
      t = (pullStructureIso π).inv ≫ (pull π).map s ≫ (pullStructureIso π).hom)
    (n : ℤ) (t : structureShiftDb C n ⟶ structureShiftDb C n) :
    ∃ s : structureShiftDb P n ⟶ structureShiftDb P n,
      t = indHom (pullStructureShiftIso π hpull) s := by
  obtain ⟨t₀, ht₀⟩ := (shiftFunctor (D B S hS C) n).map_surjective t.hom
  obtain ⟨s₀, rfl⟩ := hend t₀
  refine ⟨ObjectProperty.homMk (s₀⟦n⟧'), ?_⟩
  ext
  have hnat := (pull π).commShiftIso_hom_naturality s₀ n
  change t.hom = ((shiftFunctor (D B S hS C) n).map (pullStructureIso π).inv ≫
      ((pull π).commShiftIso n).inv.app (structureObj P)) ≫ (pull π).map (s₀⟦n⟧') ≫
        ((pull π).commShiftIso n).hom.app (structureObj P) ≫
          (shiftFunctor (D B S hS C) n).map (pullStructureIso π).hom
  rw [reassoc_of% hnat, Category.assoc, Iso.inv_hom_id_app_assoc, ← ht₀, Functor.map_comp,
    Functor.map_comp]

omit [(DbCoh C).IsTriangulated] in
/-- `Rπ_*F` is a finite coproduct of objects `𝒪_P[n]` in `D^b_coh(P)`, if it is one in
`D(𝒪_P)`. -/
theorem exists_isColimit_pushDb
    (hsplit : ∀ V : D B S hS P, DbCoh P V →
      ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (a : ∀ i, (structureObj P)⟦n i⟧ ⟶ V),
        Nonempty (IsColimit (Cofan.mk V a)))
    (F : (DbCoh C).FullSubcategory) :
    ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ)
      (c : ∀ i, structureShiftDb P (n i) ⟶ (pushDb π hpush).obj F),
      Nonempty (IsColimit (Cofan.mk ((pushDb π hpush).obj F) c)) := by
  obtain ⟨ι, hι, n, a, ⟨ha⟩⟩ := hsplit _ (hpush F.obj F.property)
  exact ⟨ι, hι, n, fun i => ObjectProperty.homMk (a i),
    ⟨isColimitOfReflects (DbCoh P).ι ((isColimitMapCoconeCofanMkEquiv (DbCoh P).ι _ _).symm ha)⟩⟩

/-! ### The spherical family `𝒪_C[n]` of `D^b_coh(C)` -/

omit [(DbCoh P).IsTriangulated] in
/-- **The objects `𝒪_C[n]` form a spherical family of `D^b_coh(C)`** (the hypotheses of the twist
theorem on the family, `SphericalTwist.IsSphericalFamily`, from the corresponding facts about
`Hom` groups of `D(𝒪_C)`; the first five fields are the lemmas behind
`SphericalTwist.isSphericalFamily_shift`, applied in `D(𝒪_C)` to objects of `D^b_coh(C)` that are
shifts there). -/
theorem isSphericalFamily_structureShiftDb
    (hE₀ : ∀ t : structureObj C ⟶ structureObj C, t ≠ 0 → IsIso t)
    (θ₀ : structureObj C ⟶ (structureObj C)⟦(1 : ℤ)⟧) (hθ₀ : θ₀ ≠ 0)
    (hθr : ∀ g : structureObj C ⟶ (structureObj C)⟦(1 : ℤ)⟧,
      ∃ t : structureObj C ⟶ structureObj C, g = t ≫ θ₀)
    (hθl : ∀ g : structureObj C ⟶ (structureObj C)⟦(1 : ℤ)⟧,
      ∃ t : structureObj C ⟶ structureObj C, g = θ₀ ≫ t⟦(1 : ℤ)⟧')
    (hEn : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → ∀ g : structureObj C ⟶ (structureObj C)⟦n⟧, g = 0)
    (hfin : ∀ (F : (DbCoh C).FullSubcategory) (n : ℤ),
      ∃ s : Finset (structureShiftDb C n ⟶ F), ∀ b : structureShiftDb C n ⟶ F,
        ∃ k : (structureShiftDb C n ⟶ F) → (structureShiftDb C n ⟶ structureShiftDb C n),
          b = ∑ a ∈ s, k a ≫ a)
    (hbdd : ∀ F : (DbCoh C).FullSubcategory,
      {n : ℤ | ∃ b : structureShiftDb C n ⟶ F, b ≠ 0}.Finite)
    (horth : ∀ F : D B S hS C, DbCoh C F →
      (∀ (n : ℤ) (a : (structureObj C)⟦n⟧ ⟶ F), a = 0) →
        ∀ (n : ℤ) (b : F ⟶ (structureObj C)⟦n⟧), b = 0) :
    IsSphericalFamily (fun n : ℤ => structureShiftDb C n) 1
      (fun j => ObjectProperty.homMk (shiftHom (structureObj C) θ₀ j)) where
  d_ne_zero := one_ne_zero
  isIso_of_ne_zero n t ht := by
    have : IsIso ((DbCoh C).ι.map t) :=
      isIso_shift_of_ne_zero (structureObj C) hE₀ n t.hom fun h0 => ht (by
        ext
        exact h0)
    exact (DbCoh C).fullyFaithfulι.isIso_of_isIso_map t
  θ_ne_zero j h :=
    shiftHom_ne_zero (structureObj C) θ₀ hθ₀ j (congrArg InducedCategory.Hom.hom h)
  exists_comp_θ j g := by
    obtain ⟨t, ht⟩ := exists_comp_shiftHom (structureObj C) θ₀ hθr j g.hom
    exact ⟨ObjectProperty.homMk t, by
      ext
      exact ht⟩
  exists_θ_comp j g := by
    obtain ⟨t, ht⟩ := exists_shiftHom_comp (structureObj C) θ₀ hθl j g.hom
    exact ⟨ObjectProperty.homMk t, by
      ext
      exact ht⟩
  eq_zero j n hn hn' g := by
    ext
    exact hom_shift_eq_zero (structureObj C) 1 hEn j n hn hn' g.hom
  finite := hfin
  bounded := hbdd
  orth F h n b := by
    ext
    exact horth F.obj F.property
      (fun m a => congrArg InducedCategory.Hom.hom (h m (ObjectProperty.homMk a))) n b.hom
  shift n m h := ⟨(DbCoh C).isoMk
    (((DbCoh C).ι.commShiftIso (1 : ℤ)).app (structureShiftDb C n) ≪≫
      ((shiftFunctorAdd' (D B S hS C) n 1 m h).app (structureObj C)).symm)⟩

/-! ### The twist on `D^b_coh(C)` -/

variable (hG : ∀ F, DbCoh C F →
    DbCoh C ((transformOver π π (structureObj (pullback π π))).obj F))
  (hT : ∀ F, DbCoh C F → DbCoh C ((transformOver π π (diagCone π)).obj F))

/-- A natural transformation `Lπ^*Rπ_* ⟶ Φ_𝒪`, on `D^b_coh(C)`. -/
def structureLiftDb
    (lam : push π ⋙ pull π ⟶ transformOver π π (structureObj (pullback π π))) :
    pushDb π hpush ⋙ pullDb π hpull ⟶
      resFunctor (DbCoh C) (transformOver π π (structureObj (pullback π π))) hG where
  app F := ObjectProperty.homMk (lam.app F.obj)
  naturality F F' φ := by
    ext
    exact lam.naturality φ.hom

include hpull hpush hG in
/-- **The twist `Φ_{C_π}` is an equivalence of `D^b_coh(C)`** (GL26 Theorem 1.7, the fibre
statement, in the form given by the twist theorem of Seidel–Thomas): for `π : C ⟶ P` with
`IsSphericalFibre π`, such that `Lπ^*` and `Rπ_*` preserve `D^b_coh`, the counit of
`Lπ^* ⊣ Rπ_*` lifts to an isomorphism `Lπ^*Rπ_* ≅ Φ_𝒪` on `D_qc(C)`, `D^b_coh(P)` is semisimple
generated by `𝒪_P`, and the restriction of `Φ_{C_π}` to `D^b_coh(C)` has a right adjoint, that
restriction is an equivalence. -/
theorem isEquivalence_resFunctor_diagCone (h4 : Tag08F4Input B S hS)
    (hIN : BaseChange.Tag08INInput B S hS) (hπ : IsProperHom π)
    (lam : push π ⋙ pull π ⟶ transformOver π π (structureObj (pullback π π)))
    (hlam : lam ≫ structureEval π = (pullPushAdj π).counit)
    (hiso : ∀ F : D B S hS C, Dqc C F → IsIso (lam.app F))
    (hs : IsSphericalFibre π)
    (hext : ∀ k : ℤ, k ≠ 0 → ∀ g : structureObj P ⟶ (structureObj P)⟦k⟧, g = 0)
    (hsplit : ∀ V : D B S hS P, DbCoh P V →
      ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (a : ∀ i, (structureObj P)⟦n i⟧ ⟶ V),
        Nonempty (IsColimit (Cofan.mk V a)))
    [(resFunctor (DbCoh C) (transformOver π π (diagCone π)) hT).IsLeftAdjoint] :
    (resFunctor (DbCoh C) (transformOver π π (diagCone π)) hT).IsEquivalence := by
  obtain ⟨θ₀, hθ₀, hθr⟩ := hs.exists_generator
  have hτ : ∀ A, DbCoh C A → IsIso ((diagTrans π).app A) := fun A hA =>
    isIso_diagTrans_app π h4 hIN hπ hA.1.2
  have hvan := hom_structureShiftDb_eq_zero (P := P) hext
  have hdec := exists_isColimit_pushDb π hpush hsplit
  have : ∀ A, IsIso ((structureLiftDb π hpull hpush hG lam).app A) := fun A => by
    have : IsIso ((DbCoh C).ι.map ((structureLiftDb π hpull hpush hG lam).app A)) :=
      hiso A.obj A.property.1.2
    exact (DbCoh C).fullyFaithfulι.isIso_of_isIso_map _
  exact isEquivalence_resFunctor_of_twist (DbCoh C) hG hT
    (transformOverMap π π (structureUnit (pullback.diagonal π)))
    (transformOverMap π π (structureConeMor₂ (pullback.diagonal π)))
    (transformOverMap π π (structureConeMor₃ (pullback.diagonal π)) ≫
      (spanTransformShiftIso (pullback.fst π π) (pullback.snd π π)
        (structureObj (pullback π π)) 1).hom)
    (diagTrans π) hτ
    (fun A _ => spanTransform_distinguished (pullback.fst π π) (pullback.snd π π)
      (structureConeTriangle (pullback.diagonal π))
      (structureConeTriangle_distinguished (pullback.diagonal π)) A)
    (pullPushDbAdj π hpull hpush) (structureLiftDb π hpull hpush hG lam)
    (fun A => by
      apply (DbCoh C).ι.map_injective
      rw [map_pullPushDbAdj_counit_app]
      exact NatTrans.congr_app hlam A.obj)
    (pullStructureShiftIso π hpull) hvan
    (exists_indHom_structureShiftDb π hpull hs.end_surjective) hdec
    (isSphericalFamily_structureShiftDb hs.isIso_of_ne_zero θ₀ hθ₀ hθr
      (exists_eq_comp_shift_of_exists_eq_comp θ₀ hθr) hs.eq_zero
      (finite_of_adjunction (pullPushDbAdj π hpull hpush) (pullStructureShiftIso π hpull) hvan hdec)
      (bounded_of_adjunction (pullPushDbAdj π hpull hpush) (pullStructureShiftIso π hpull) hvan
        hdec)
      hs.orth)

end RelativeFM.Spaces.Elliptic
