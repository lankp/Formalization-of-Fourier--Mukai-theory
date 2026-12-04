/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Basic.Finite.Sum

/-!
# Splitting bounded complexes whose cohomology is a sum of copies of one object

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), proof of
**Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`): on the fibre `π : C ⟶ Spec k`, the
twist argument uses that every object of `D^b_coh(Spec k)` is a finite sum of shifts of `𝒪`.  This
file proves the categorical half of that statement, in the derived category `D(𝒜)` of any abelian
category `𝒜` (Mathlib only):

* `isSumOfShifts_of_isGE_of_isLE`: let `O ∈ 𝒜` with `Hom_{D(𝒜)}(O[0], O[0][k]) = 0` for `k ≥ 2`.
  If `V ∈ D(𝒜)` is bounded and every cohomology object `Hⁿ(V)` is a finite coproduct of copies of
  `O`, then `V` is a finite coproduct, in `D(𝒜)`, of shifts `O[0]⟦n⟧`
  (`exists_isColimit_cofan_shift`, in the form of the twist interface).

## Proof

Induction on the amplitude.  For `V ∈ D^{[a, b]}`, the truncation triangle
`τ^{<b} V ⟶ V ⟶ τ^{≥b} V ⟶ (τ^{<b} V)[1]` has `τ^{<b} V ∈ D^{[a, b-1]}` with the same cohomology as
`V` in degrees `< b`, and `τ^{≥b} V ≅ Hᵇ(V)[-b]` (homology long exact sequence).  By induction
`τ^{<b} V` is a sum of `O[0]⟦n⟧` with `-n ≤ b - 1`, and `Hᵇ(V)[-b]` is a sum of `O[0]⟦-b⟧`; so the
connecting morphism is a matrix of elements of `Hom(O[0], O[0][k])` with `k ≥ 2`, hence zero, and
the triangle splits (`Pretriangulated.exists_iso_binaryBiproduct_of_distTriang`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace RelativeFM.Spaces.Elliptic.DerivedSplitting

universe w v u v' u'

section Cofan

variable {𝒞 : Type u'} [Category.{v'} 𝒞]

/-- **`M` is a finite coproduct of copies of `O`**: a colimit cofan `(c i : O ⟶ M)` indexed by a
finite type. -/
def IsFiniteSumOf (O M : 𝒞) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (c : ι → (O ⟶ M)), Nonempty (IsColimit (Cofan.mk M c))

/-- A zero object is the coproduct of the empty family. -/
def isColimitCofanOfIsZero (F : Empty → 𝒞) {V : 𝒞} (hV : IsZero V) :
    IsColimit (Cofan.mk V (fun i => i.elim : ∀ i, F i ⟶ V)) :=
  Cofan.IsColimit.mk _ (fun s => hV.to_ s.pt) (fun _ i => i.elim)
    (fun _ _ _ => hV.eq_of_src _ _)

/-- A colimit cofan may be moved along an isomorphism of its cocone point. -/
def isColimitCofanOfIso {ι : Type*} {F : ι → 𝒞} {V W : 𝒞} {c : ∀ i, F i ⟶ V}
    (hc : IsColimit (Cofan.mk V c)) (e : V ≅ W) :
    IsColimit (Cofan.mk W (fun i => c i ≫ e.hom)) :=
  IsColimit.ofIsoColimit hc (Cocone.ext e (fun ⟨_⟩ => rfl))

/-- A colimit cofan may be moved along isomorphisms `F' i ≅ F i` of its summands. -/
def isColimitCofanOfIsos {ι : Type*} {F F' : ι → 𝒞} {V : 𝒞} {c : ∀ i, F i ⟶ V}
    (hc : IsColimit (Cofan.mk V c)) (e : ∀ i, F' i ≅ F i) :
    IsColimit (Cofan.mk V (fun i => (e i).hom ≫ c i)) :=
  Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hc (fun i => (e i).inv ≫ s.inj i))
    (fun s i => by
      simp only [cofan_mk_inj, Category.assoc]
      erw [Cofan.IsColimit.fac hc]
      exact Iso.hom_inv_id_assoc _ _)
    (fun s m hm => Cofan.IsColimit.hom_ext hc _ _ (fun i => by
      rw [Cofan.IsColimit.fac, ← hm]
      simp only [cofan_mk_inj, Category.assoc, Iso.inv_hom_id_assoc]))

theorem IsFiniteSumOf.of_iso {O M M' : 𝒞} (h : IsFiniteSumOf O M) (e : M ≅ M') :
    IsFiniteSumOf O M' := by
  obtain ⟨ι, hι, c, ⟨hc⟩⟩ := h
  exact ⟨ι, hι, _, ⟨isColimitCofanOfIso hc e⟩⟩

theorem IsFiniteSumOf.of_isZero (O : 𝒞) {M : 𝒞} (hM : IsZero M) : IsFiniteSumOf O M :=
  ⟨Empty, inferInstance, _, ⟨isColimitCofanOfIsZero (fun _ => O) hM⟩⟩

/-- In a preadditive category with finite biproducts, a morphism into a finite coproduct is zero
if every morphism from its source to a summand is zero. -/
theorem eq_zero_of_isColimit_cofan [Preadditive 𝒞] [HasFiniteBiproducts 𝒞] {ι : Type*}
    [Finite ι] {F : ι → 𝒞} {Y : 𝒞} {c : ∀ i, F i ⟶ Y} (hc : IsColimit (Cofan.mk Y c)) {X : 𝒞}
    (h : ∀ i (g : X ⟶ F i), g = 0) (g : X ⟶ Y) : g = 0 := by
  let e := hc.coconePointUniqueUpToIso (biproduct.isColimit F)
  have : g ≫ e.hom = 0 := biproduct.hom_ext _ _ (fun i => by simp [h i (g ≫ e.hom ≫ _)])
  simpa using this =≫ e.inv

end Cofan

section Shifts

variable {𝒟 : Type u'} [Category.{v'} 𝒟] [HasShift 𝒟 ℤ]

/-- **`V` is a finite sum of shifts of `S`, in the degrees allowed by `P`**: a colimit cofan on
`V`, indexed by a finite type, whose summands are isomorphic to `S⟦n⟧` with `P n`. -/
def IsSumOfShifts (S : 𝒟) (P : ℤ → Prop) (V : 𝒟) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (F : ι → 𝒟) (_ : ∀ i, ∃ n, P n ∧ Nonempty (F i ≅ S⟦n⟧))
    (c : ∀ i, F i ⟶ V), Nonempty (IsColimit (Cofan.mk V c))

variable {S : 𝒟}

theorem IsSumOfShifts.mono {P Q : ℤ → Prop} (hPQ : ∀ n, P n → Q n) {V : 𝒟}
    (h : IsSumOfShifts S P V) : IsSumOfShifts S Q V := by
  obtain ⟨ι, hι, F, hF, c, hc⟩ := h
  exact ⟨ι, hι, F, fun i => (hF i).imp fun n hn => ⟨hPQ n hn.1, hn.2⟩, c, hc⟩

theorem IsSumOfShifts.of_iso {P : ℤ → Prop} {V W : 𝒟} (h : IsSumOfShifts S P V) (e : V ≅ W) :
    IsSumOfShifts S P W := by
  obtain ⟨ι, hι, F, hF, c, ⟨hc⟩⟩ := h
  exact ⟨ι, hι, F, hF, _, ⟨isColimitCofanOfIso hc e⟩⟩

theorem IsSumOfShifts.of_isZero (P : ℤ → Prop) {V : 𝒟} (hV : IsZero V) :
    IsSumOfShifts S P V :=
  ⟨Empty, inferInstance, fun _ => S, fun i => i.elim, _, ⟨isColimitCofanOfIsZero _ hV⟩⟩

/-- The sum of two finite sums of shifts of `S`, given as a colimit binary cofan. -/
theorem IsSumOfShifts.of_binaryCofan {P : ℤ → Prop} {A B : 𝒟} (hA : IsSumOfShifts S P A)
    (hB : IsSumOfShifts S P B) {bc : BinaryCofan A B} (hbc : IsColimit bc) :
    IsSumOfShifts S P bc.pt := by
  obtain ⟨ι₁, hι₁, F₁, hF₁, c₁, ⟨hc₁⟩⟩ := hA
  obtain ⟨ι₂, hι₂, F₂, hF₂, c₂, ⟨hc₂⟩⟩ := hB
  have := hι₁
  have := hι₂
  exact ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim F₁ F₂, fun | .inl i => hF₁ i | .inr i => hF₂ i, _,
    ⟨Cofan.combPairIsColimit (c₁ := Cofan.mk A c₁) (c₂ := Cofan.mk B c₂) hc₁ hc₂ hbc⟩⟩

/-- **Shifting a finite sum of shifts**: if `V` is a sum of `S⟦n⟧` with `P n`, then `V⟦k⟧` is a
sum of `S⟦m⟧` with `P (m - k)`. -/
theorem IsSumOfShifts.shift {P : ℤ → Prop} {V : 𝒟} (h : IsSumOfShifts S P V) (k : ℤ) :
    IsSumOfShifts S (fun m => P (m - k)) (V⟦k⟧) := by
  obtain ⟨ι, hι, F, hF, c, ⟨hc⟩⟩ := h
  refine ⟨ι, hι, fun i => (F i)⟦k⟧, fun i => ?_, _,
    ⟨isColimitCofanMkObjOfIsColimit (shiftFunctor 𝒟 k) F c hc⟩⟩
  obtain ⟨n, hn, ⟨e⟩⟩ := hF i
  exact ⟨n + k, by simpa using hn,
    ⟨(shiftFunctor 𝒟 k).mapIso e ≪≫ (shiftFunctorAdd' 𝒟 n k (n + k) rfl).symm.app S⟩⟩

/-- **Morphisms between shifts of `S` vanish in a range of degrees**: if
`Hom(S, S⟦k⟧) = 0` for `k ≥ 2`, then `Hom(S⟦p⟧, S⟦q⟧) = 0` for `q - p ≥ 2`. -/
theorem shift_hom_eq_zero [Preadditive 𝒟] (hS : ∀ k : ℤ, 2 ≤ k → ∀ g : S ⟶ S⟦k⟧, g = 0)
    (p q : ℤ) (hpq : 2 ≤ q - p) (g : S⟦p⟧ ⟶ S⟦q⟧) : g = 0 := by
  have h := hS (q - p) hpq (((shiftFunctorCompIsoId 𝒟 p (-p) (add_neg_cancel p)).app S).inv ≫
    (shiftFunctor 𝒟 (-p)).map g ≫ (shiftFunctorAdd' 𝒟 q (-p) (q - p) (by lia)).inv.app S)
  have h' : (shiftFunctor 𝒟 (-p)).map g = 0 := by
    simpa [cancel_epi, ← Category.assoc, cancel_mono] using h
  exact (shiftFunctor 𝒟 (-p)).map_injective (by simpa using h')

/-- **No maps from a sum in high degrees to a sum in low degrees, shifted by one**: if
`Hom(S, S⟦k⟧) = 0` for `k ≥ 2`, `X` is a sum of `S⟦p⟧` with `p ≤ -b` and `Y` a sum of `S⟦q⟧` with
`q ≥ 1 - b`, every morphism `X ⟶ Y⟦1⟧` is zero. -/
theorem hom_shift_one_eq_zero [Preadditive 𝒟] [HasFiniteBiproducts 𝒟]
    [∀ k : ℤ, (shiftFunctor 𝒟 k).Additive]
    (hS : ∀ k : ℤ, 2 ≤ k → ∀ g : S ⟶ S⟦k⟧, g = 0) (b : ℤ) {X Y : 𝒟}
    (hX : IsSumOfShifts S (fun p => p ≤ -b) X) (hY : IsSumOfShifts S (fun q => 1 - b ≤ q) Y)
    (f : X ⟶ Y⟦(1 : ℤ)⟧) : f = 0 := by
  obtain ⟨ι, hι, F, hF, c, ⟨hc⟩⟩ := hX
  obtain ⟨κ, hκ, G, hG, d, ⟨hd⟩⟩ := hY.shift 1
  refine Cofan.IsColimit.hom_ext hc _ _ (fun i => ?_)
  rw [comp_zero]
  obtain ⟨p, hp, ⟨eF⟩⟩ := hF i
  refine eq_zero_of_isColimit_cofan hd (fun j g => ?_) _
  obtain ⟨q, hq, ⟨eG⟩⟩ := hG j
  have hp' : p ≤ -b := hp
  have hq' : 1 - b ≤ q - 1 := hq
  have := congrArg (fun x => eF.hom ≫ x ≫ eG.inv)
    (shift_hom_eq_zero hS p q (by lia) (eF.inv ≫ g ≫ eG.hom))
  simpa using this

end Shifts

section Derived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open DerivedCategory

/-- An object of `𝒜` that is a finite sum of copies of `O` gives, in degree `b`, a finite sum of
copies of `O[0]⟦-b⟧`. -/
theorem isSumOfShifts_singleFunctor {O M : C} (hM : IsFiniteSumOf O M) (b : ℤ) :
    IsSumOfShifts ((singleFunctor C 0).obj O) (fun p => p = -b) ((singleFunctor C b).obj M) := by
  obtain ⟨ι, hι, c, ⟨hc⟩⟩ := hM
  have := preservesCoproductsOfShape_of_preservesBiproductsOfShape (J := ι) (singleFunctor C b)
  exact ⟨ι, hι, fun _ => (singleFunctor C b).obj O,
    fun _ => ⟨-b, rfl, ⟨((singleFunctors C).shiftIso (-b) b 0 (by lia)).symm.app O⟩⟩, _,
    ⟨isColimitCofanMkObjOfIsColimit (singleFunctor C b) (fun _ => O) c hc⟩⟩

variable (V : DerivedCategory C) (b : ℤ)

/-- The truncation triangle `τ^{<b} V ⟶ V ⟶ τ^{≥b} V ⟶ (τ^{<b} V)[1]`. -/
abbrev truncTriangle : Triangle (DerivedCategory C) :=
  ((TStructure.t (C := C)).triangleLTGE b).obj V

theorem truncTriangle_distinguished : truncTriangle V b ∈ distTriang _ :=
  (TStructure.t (C := C)).triangleLTGE_distinguished b V

/-- Below `b`, `τ^{<b} V ⟶ V` is an isomorphism on cohomology. -/
theorem isIso_homologyMap_truncTriangle_mor₁ (n : ℤ) (hn : n < b) :
    IsIso ((homologyFunctor C n).map (truncTriangle V b).mor₁) := by
  have hT := truncTriangle_distinguished V b
  have hm : Mono ((homologyFunctor C n).map (truncTriangle V b).mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ hT (n - 1) n (by lia)).2
      ((isZero_of_isGE ((truncTriangle V b).obj₃) b (n - 1) (by lia)).eq_of_src _ _)
  have he : Epi ((homologyFunctor C n).map (truncTriangle V b).mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ hT n).2
      ((isZero_of_isGE ((truncTriangle V b).obj₃) b n hn).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- In degree `b`, `V ⟶ τ^{≥b} V` is an isomorphism on cohomology. -/
theorem isIso_homologyMap_truncTriangle_mor₂ :
    IsIso ((homologyFunctor C b).map (truncTriangle V b).mor₂) := by
  have hT := truncTriangle_distinguished V b
  have : ((truncTriangle V b).obj₁).IsLE (b - 1) :=
    inferInstanceAs ((TStructure.t (C := C)).IsLE _ (b - 1))
  have hm : Mono ((homologyFunctor C b).map (truncTriangle V b).mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff _ hT b).2
      ((isZero_of_isLE ((truncTriangle V b).obj₁) (b - 1) b (by lia)).eq_of_src _ _)
  have he : Epi ((homologyFunctor C b).map (truncTriangle V b).mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ hT b (b + 1) (by lia)).2
      ((isZero_of_isLE ((truncTriangle V b).obj₁) (b - 1) (b + 1) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable {V b}

theorem isGE_truncTriangle_obj₁ (a : ℤ) (hab : a ≤ b + 1) [V.IsGE a] :
    ((truncTriangle V b).obj₁).IsGE a := by
  have hT := inv_rot_of_distTriang _ (truncTriangle_distinguished V b)
  have : ((truncTriangle V b).obj₃).IsGE b := inferInstanceAs ((TStructure.t (C := C)).IsGE _ b)
  have h₁ : ((truncTriangle V b).obj₃⟦(-1 : ℤ)⟧).IsGE a := by
    have := (TStructure.t (C := C)).isGE_shift ((truncTriangle V b).obj₃) b (-1) (b + 1) (by lia)
    exact (TStructure.t (C := C)).isGE_of_ge _ a (b + 1) hab
  exact (TStructure.t (C := C)).isGE₂ _ hT a h₁ (inferInstanceAs (V.IsGE a))

theorem isLE_truncTriangle_obj₃ [V.IsLE b] : ((truncTriangle V b).obj₃).IsLE b := by
  have hT := rot_of_distTriang _ (truncTriangle_distinguished V b)
  have : ((truncTriangle V b).obj₁).IsLE (b - 1) :=
    inferInstanceAs ((TStructure.t (C := C)).IsLE _ (b - 1))
  have h₃ : ((truncTriangle V b).obj₁⟦(1 : ℤ)⟧).IsLE b := by
    have := (TStructure.t (C := C)).isLE_shift ((truncTriangle V b).obj₁) (b - 1) 1 (b - 2) (by lia)
    exact (TStructure.t (C := C)).isLE_of_le _ (b - 2) b (by lia)
  exact (TStructure.t (C := C)).isLE₂ _ hT b (inferInstanceAs (V.IsLE b)) h₃

variable {O : C}

/-- **Induction on the amplitude** (see the module docstring). -/
theorem isSumOfShifts_of_isGE_of_isLE_aux
    (hS : ∀ k : ℤ, 2 ≤ k → ∀ g : (singleFunctor C 0).obj O ⟶ ((singleFunctor C 0).obj O)⟦k⟧,
      g = 0) (a : ℤ) (d : ℕ) :
    ∀ (b : ℤ) (_ : b < a + d) (V : DerivedCategory C) [V.IsGE a] [V.IsLE b],
      (∀ n, IsFiniteSumOf O ((homologyFunctor C n).obj V)) →
        IsSumOfShifts ((singleFunctor C 0).obj O) (fun p => -b ≤ p) V := by
  induction d with
  | zero =>
    intro b hb V _ _ _
    exact .of_isZero _ ((TStructure.t (C := C)).isZero V b a (by simpa using hb))
  | succ d ih =>
    intro b hb V _ _ hV
    by_cases hab : b < a
    · exact .of_isZero _ ((TStructure.t (C := C)).isZero V b a hab)
    let T := truncTriangle V b
    have hT : T ∈ distTriang _ := truncTriangle_distinguished V b
    -- `τ^{<b} V`, by induction
    have : T.obj₁.IsGE a := isGE_truncTriangle_obj₁ a (by lia)
    have : T.obj₁.IsLE (b - 1) := inferInstanceAs ((TStructure.t (C := C)).IsLE _ (b - 1))
    have h₁ : IsSumOfShifts ((singleFunctor C 0).obj O) (fun q => 1 - b ≤ q) T.obj₁ := by
      refine (ih (b - 1) (by push_cast at hb; lia) T.obj₁ fun n => ?_).mono fun q hq => by lia
      by_cases hn : n < b
      · have := isIso_homologyMap_truncTriangle_mor₁ V b n hn
        exact (hV n).of_iso (asIso ((homologyFunctor C n).map T.mor₁)).symm
      · exact .of_isZero O (isZero_of_isLE T.obj₁ (b - 1) n (by lia))
    -- `τ^{≥b} V ≅ Hᵇ(V)[-b]`
    have : T.obj₃.IsGE b := inferInstanceAs ((TStructure.t (C := C)).IsGE _ b)
    have : T.obj₃.IsLE b := isLE_truncTriangle_obj₃
    obtain ⟨A, ⟨eA⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₃ b
    have hA : IsFiniteSumOf O A := by
      have := isIso_homologyMap_truncTriangle_mor₂ V b
      exact (hV b).of_iso (@asIso _ _ _ _ ((homologyFunctor C b).map T.mor₂) this ≪≫
        (homologyFunctor C b).mapIso eA ≪≫ (singleFunctorCompHomologyFunctorIso C b).app A)
    have h₃ : IsSumOfShifts ((singleFunctor C 0).obj O) (fun p => p = -b) T.obj₃ :=
      (isSumOfShifts_singleFunctor hA b).of_iso eA.symm
    -- the connecting morphism vanishes and the triangle splits
    obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang T hT
      (hom_shift_one_eq_zero hS b (h₃.mono fun p hp => hp.le) h₁ T.mor₃)
    exact (IsSumOfShifts.of_binaryCofan (h₁.mono fun q hq => by lia)
      (h₃.mono fun p hp => hp.symm.le) (BinaryBiproduct.isColimit _ _)).of_iso e.symm

/-- **A bounded object of `D(𝒜)` whose cohomology objects are finite sums of `O` is a finite sum
of shifts of `O[0]`**, provided `Hom(O[0], O[0][k]) = 0` for `k ≥ 2`. -/
theorem isSumOfShifts_of_isGE_of_isLE
    (hS : ∀ k : ℤ, 2 ≤ k → ∀ g : (singleFunctor C 0).obj O ⟶ ((singleFunctor C 0).obj O)⟦k⟧,
      g = 0) (V : DerivedCategory C) (a b : ℤ) (ha : V.IsGE a) (hb : V.IsLE b)
    (hV : ∀ n, IsFiniteSumOf O ((homologyFunctor C n).obj V)) :
    IsSumOfShifts ((singleFunctor C 0).obj O) (fun _ => True) V :=
  (isSumOfShifts_of_isGE_of_isLE_aux hS a (b - a + 1).toNat b (by lia) V hV).mono
    fun _ _ => trivial

/-- **The twist-interface form**: under the hypotheses of `isSumOfShifts_of_isGE_of_isLE`, there
are a finite type `ι`, integers `n i` and morphisms `a i : O[0]⟦n i⟧ ⟶ V` exhibiting `V` as the
coproduct of the `O[0]⟦n i⟧`. -/
theorem exists_isColimit_cofan_shift
    (hS : ∀ k : ℤ, 2 ≤ k → ∀ g : (singleFunctor C 0).obj O ⟶ ((singleFunctor C 0).obj O)⟦k⟧,
      g = 0) (V : DerivedCategory C) (a b : ℤ) (ha : V.IsGE a) (hb : V.IsLE b)
    (hV : ∀ n, IsFiniteSumOf O ((homologyFunctor C n).obj V)) :
    ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ)
      (c : ∀ i, ((singleFunctor C 0).obj O)⟦n i⟧ ⟶ V), Nonempty (IsColimit (Cofan.mk V c)) := by
  obtain ⟨ι, hι, F, hF, c, ⟨hc⟩⟩ := isSumOfShifts_of_isGE_of_isLE hS V a b ha hb hV
  choose n _ e using hF
  exact ⟨ι, hι, n, _, ⟨isColimitCofanOfIsos hc (fun i => (e i).some.symm)⟩⟩

end Derived

end RelativeFM.Spaces.Elliptic.DerivedSplitting
