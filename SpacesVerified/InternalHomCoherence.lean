/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftFiniteColimits
import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartCohomologyVanishing
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentDerivedInternalHomCoherentCohomology
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.CoherentCohomologyEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.CoherentCohomologyVanishing
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHomSmallComparison
import StacksFrontier.AlgebraicGeometry.Topologies.CoherentInternalHomOnSite
import StacksFrontier.AlgebraicGeometry.Topologies.GlobalPresentationComparison

/-!
# Stacks 0D0S for `R𝓗om` on an algebraic space

AxiomMath proves Stacks 0D0S (`R𝓗om(D^-_coh, D^+_coh) ⊆ D^+_coh` on a locally Noetherian
algebraic space) for the internal Hom *complex* `SheafHom(A, J)` of a model `A` of the source and
a K-injective model `J` of the target, whose sections live one universe up
(`AlgebraicGeometry.Space.isCoherentOnSite_homology_sheafHomComplex`).  This file carries it to
the derived internal Hom `smallEtaleDerivedSheafHom` (the `R𝓗om` of `Spaces`):

* `smallEtaleDerivedSheafHom` is the derived internal Hom of the small étale site at the module
  universe (`smallEtaleDerivedSheafHomIsoSmall`), which at a K-injective target is the class of
  the internal Hom complex at the module universe, `sheafHomComplexSmall`
  (`RingedSite.derivedSheafHomSmallComparison`);
* the universe lift of `sheafHomComplexSmall` is `SheafHom(A, J)` (`sheafHomComplexSmallIso`); the
  lift is exact (`preservesFiniteLimits_moduleULift`, `preservesFiniteColimits_moduleULift`), so it
  commutes with cohomology, and coherence descends along it (`isCoherentOnSite_of_moduleULift`).

## Main results

* `isCoherentOnSite_homology_smallEtaleDerivedSheafHom`: **Stacks 0D0S** for `R𝓗om`, the
  coherence clause: for `K ∈ D^-_coh` and `L ∈ D^+_coh` on a locally Noetherian algebraic space,
  every cohomology sheaf of `R𝓗om(K, L)` is coherent.
* `isPseudoCoherent_smallEtaleDerivedSheafHom`: on a Noetherian algebraic space, for `K`
  pseudo-coherent and `L` bounded below with coherent cohomology, `R𝓗om(K, L)` is pseudo-coherent
  as soon as it is bounded above (Stacks 08IK).

Every step is an AxiomMath theorem (commit `f56a316`); no input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace RelativeFM.SpacesVerified

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Stacks 0D0S for `R𝓗om`, the coherence clause.**  On a locally Noetherian algebraic space
`X`, for `K ∈ D^{≤ d}` and `L ∈ D^{≥ b}` with coherent cohomology sheaves, every cohomology sheaf
of `R𝓗om(K, L)` (`smallEtaleDerivedSheafHom`) is coherent. -/
theorem isCoherentOnSite_homology_smallEtaleDerivedSheafHom (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (K L : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) (d b : ℤ) (hK : K.IsLE d)
    (hL : L.IsGE b)
    (hKc : ∀ i, SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj K))
    (hLc : ∀ i, SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj L))
    (n : ℤ) :
    SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj
        (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L)) := by
  have := enoughInjectives_modules B S hS X.1 X.2
  obtain ⟨A, hA, ⟨eA⟩⟩ := K.exists_iso_Q_obj_of_isLE d
  obtain ⟨C, hC, ⟨eC⟩⟩ := L.exists_iso_Q_obj_of_isGE b
  obtain ⟨R, -, hR⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE b C
  have hJ : CochainComplex.IsKInjective R.cocomplex :=
    CochainComplex.isKInjective_of_injective R.cocomplex b
  let eJ : DerivedCategory.Q.obj R.cocomplex ≅ L :=
    (asIso (DerivedCategory.Q.map R.ι)).symm ≪≫ eC.symm
  have hAc : ∀ i, SheafOfModules.IsCoherentOnSite (A.homology i) := fun i =>
    Stacks.SheafOfModules.isCoherentOnSite_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso eA ≪≫
        (DerivedCategory.homologyFunctorFactors _ i).app A) (hKc i)
  have hJc : ∀ i, SheafOfModules.IsCoherentOnSite (R.cocomplex.homology i) := fun i =>
    Stacks.SheafOfModules.isCoherentOnSite_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso eJ.symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ i).app R.cocomplex) (hLc i)
  -- Stacks 0D0S on the models, one module universe up.
  have h1 := isCoherentOnSite_homology_sheafHomComplex B S hS X hN d b A R.cocomplex hAc hJc n
  -- Down to the module universe.
  let Xs := smallEtaleRingedSite B S hS X.1 X.2
  have : EssentiallySmall.{u} Xs.C := smallEtaleRingedSite_essentiallySmall B S hS X.1 X.2
  let Hs := RingedSite.sheafHomComplexSmall Xs A R.cocomplex
  let F := Stacks.SheafOfModules.moduleULift.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf Xs.O)
  have : PreservesFiniteLimits F := Stacks.SheafOfModules.preservesFiniteLimits_moduleULift
  have : PreservesFiniteColimits F := Stacks.SheafOfModules.preservesFiniteColimits_moduleULift _
  have h2 : SheafOfModules.IsCoherentOnSite (Hs.homology n) := by
    refine Stacks.SheafOfModules.isCoherentOnSite_of_moduleULift ?_
    exact Stacks.SheafOfModules.isCoherentOnSite_of_iso
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso
          (RingedSite.sheafHomComplexSmallIso Xs A R.cocomplex).symm ≪≫
        (Stacks.Homology.exactHomologyIso F n).app Hs) h1
  -- Back to `R𝓗om(K, L)`.
  let G := RingedSite.derivedSheafHomSmallBifunctor Xs
  let e : ((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L ≅ DerivedCategory.Q.obj Hs :=
    smallEtaleDerivedSheafHomIsoSmall B S hS X K L ≪≫ (G.mapIso eA.op).symm.app L ≪≫
      (G.obj (op (DerivedCategory.Q.obj A))).mapIso eJ.symm ≪≫
      RingedSite.derivedSheafHomSmallComparison Xs A R.cocomplex
  exact Stacks.SheafOfModules.isCoherentOnSite_of_iso
    (((DerivedCategory.homologyFunctorFactors _ n).app Hs).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso e.symm) h2

/-- **`R𝓗om(K, L)` is pseudo-coherent** on a Noetherian algebraic space `X`, for `K`
pseudo-coherent and `L` bounded below with coherent cohomology sheaves, as soon as `R𝓗om(K, L)` is
bounded above: its cohomology sheaves are coherent (Stacks 0D0S,
`isCoherentOnSite_homology_smallEtaleDerivedSheafHom`, with `K ∈ D^-_coh` by Stacks 08IK), and a
bounded above object with coherent cohomology is pseudo-coherent on a Noetherian space
(Stacks 08IK, `isPseudoCoherentFrom_of_isCoherentOnSite_homology_of_isBoundedAbove`). -/
theorem isPseudoCoherent_smallEtaleDerivedSheafHom (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) (hXN : IsNoetherian B S hS hZ X.1)
    (K L : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (hK : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent K) (b : ℤ) (hL : L.IsGE b)
    (hLc : ∀ i, SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj L))
    (hb : DerivedCategoryB.IsBoundedAbove
      (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L)) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent
      (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L) := by
  obtain ⟨⟨d, hd⟩, hKc⟩ :=
    isCoherentOnSite_homology_and_isBoundedAbove_of_isPseudoCoherent_of_isNoetherian B S hS X.1 X.2
      hZ hXN K hK
  have hKd : K.IsLE d := (DerivedCategory.isLE_iff K d).2 hd
  have hcoh := isCoherentOnSite_homology_smallEtaleDerivedSheafHom X hXN.2.2 K L d b hKd hL hKc hLc
  have hfrom : ∀ m, (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom
      (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L) m := fun m =>
    isPseudoCoherentFrom_of_isCoherentOnSite_homology_of_isBoundedAbove B S hS X.1 X.2 hXN.2.2 _ m
      (fun i _ => hcoh i) hb
  obtain ⟨P, -, ⟨e⟩⟩ := hfrom 0
  exact ⟨P, fun n => RingedSite.isPseudoCoherentComplexFrom_of_iso_general _ _ n (hfrom n) P e,
    ⟨e⟩⟩

end RelativeFM.SpacesVerified
