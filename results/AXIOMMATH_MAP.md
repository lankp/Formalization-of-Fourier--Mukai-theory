# GL26 and LP26 notions in AxiomMath/Stacks

For each geometric notion of GL26 §2.2–§2.4 (`sec:preliminaries_stacks`, `sec:prelim_fm_setup`,
`sec:duality`) and of LP26 over algebraic spaces: the AxiomMath/Stacks declaration that the
`Spaces` library builds on, its file and Stacks tag, whether it means what the paper means, and
the repository declaration that renders the notion (parts A.0–A.8).  Part C lists what the
papers need beyond AxiomMath's definitions and where the repository builds it; part D gives the
build cost of the two libraries that import AxiomMath.

The per-tag table is [`AXIOMMATH_TAGS.md`](AXIOMMATH_TAGS.md); the map from numbered results to
declarations is [`COVERAGE.md`](COVERAGE.md); the policy is
[`STACKS_POLICY.md`](STACKS_POLICY.md).

## Conventions

* **AxiomMath commit** `f56a316ddf7a930906d88b78d6f9a2668cffd0cf` (`lakefile.toml`,
  `lake-manifest.json`), Lean/Mathlib `v4.35.0`; Lake's checkout is `.lake/packages/Stacks`.
* Every AxiomMath declaration named here is in **StacksFrontier**.  Paths are relative to
  `StacksFrontier/AlgebraicGeometry/Spaces/` unless they start with `StacksFrontier/`.
* **Namespaces.**  AxiomMath: `AlgebraicGeometry` (base, `IsAlgebraicSpace`, `AlgebraicSpaces`)
  and `AlgebraicGeometry.Space` (everything on spaces).  The base triple
  `(B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)` is written `B S hS`.
  `X : AlgebraicSpaces B S hS` is a pair `⟨X.1, X.2⟩` of a presheaf and its `IsAlgebraicSpace`
  proof; a morphism `f : X ⟶ Y` is a morphism of the full subcategory, and `f.hom` is the
  underlying natural transformation, to which all morphism properties are applied.  Repository
  declarations are in `RelativeFM.Spaces` unless qualified.
* **Verdicts.**  *faithful*: means what GL26 means; *faithful (variant)*: equivalent to GL26's
  notion by a theorem (the entry says where it is proved); *special case*: narrower than GL26's
  notion; *different*: not GL26's notion; *absent*: no AxiomMath declaration.
* An AxiomMath theorem outside the import closure of `Spaces`
  (`scripts/axiommath/spaces-imports.txt`) enters `Spaces` as a tagged input and is proved in
  `SpacesVerified` ([`STACKS_POLICY.md`](STACKS_POLICY.md)).  Where this file names such a
  theorem, it also names the input.

## A.0 The model of `D(𝒪_X)`, and universes

| model | declaration | file | what it is |
|---|---|---|---|
| **canonical** | `DerivedCategory (Modules.{u, u} B S hS X.1 X.2)` at `HasDerivedCategory.standard` | `RingedSite.lean` (`Modules`) | `Modules.{u, m} B S hS F hF := SheafOfModules.{m} (ringSheaf (smallEtaleRingedSite B S hS F hF).O)`.  Every AxiomMath theorem on spaces used here is at `m = u` in this model. |
| same, second spelling | `DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))` | `SmallEtaleDerivedModulePullback.lean` | The same category up to `rfl`; `Lf^*`, `Rf_*`, `⊗^L` and `Lf^* ⊣ Rf_*` are stated in this spelling.  The repository's `D B S hS X` (`Spaces/Categories.lean`) is this spelling, and `D_eq_derivedModules` checks by `rfl` that it is the canonical one. |
| `DerivedModules B S hS F hF` | `abbrev` of the canonical model with the standard instance written explicitly | `DerivedDuality/Basic.lean` | Definitionally the canonical model. |
| `ModelDerivedModules B S hS F hF` | derived category of sheaves on the equi-universe model `smallEtaleModelRingedSite` | `DerivedDuality/Basic.lean` | Auxiliary, inside AxiomMath's duality proofs; comparison `modelDerivedEquivalence : DerivedModules ≌ ModelDerivedModules`.  Not used for statements here. |
| `SchemeStdDerived T` | `abbrev` | `DerivedDuality/LocalCharts.lean` | Auxiliary (charts by schemes inside AxiomMath's duality proofs). |
| `D(QCoh(𝒪_X))` | `DerivedCategory (QuasicoherentSheaves.{u, u} B S hS X.1 X.2)` | `RingedSite.lean` | A different category, with a comparison functor `quasicoherentDerivedComparison : D(QCoh) ⥤ D_QCoh` (`QuasicoherentDerivedComparison.lean`), an equivalence for affine `X` (`AffineSpaceDerivedComparison.lean`) and for Noetherian `X` (`Perfect/NoetherianDerivedCoheratorEquivalence.lean`).  GL26 does not use `D(QCoh)`. |

**Universes.**

* Schemes, the base and all algebraic spaces live in universe `u`; `points B S hS X.1` is
  `Type (u + 1)`.
* The small étale site is `smallEtaleRingedSite : RingedSite.{u + 1, u, u}` (objects in
  `Type (u + 1)`), so the objects and the morphisms of `D(𝒪_X)` live in `Type (u + 1)`.
* Coproducts in `D_QCoh(𝒪_X)` exist for `Type u`-indexed families
  (`hasCoproducts_quasicoherentDerivedCategory_ringUniverse`), and AxiomMath's compactness
  results on spaces are stated for `IsCompactObject.{u}` (indices in `Type u`).  A.5 says how
  this meets the repository's notion of compactness.

## A.1 Base: sites, spaces, morphisms, fibre products, points

| GL26 notion | AxiomMath | file, tag | verdict |
|---|---|---|---|
| big fppf site `(Sch/S)_fppf` (§2.4, `sec:duality_2cats`) | `AlgebraicGeometry.BigFppfSite` (structure: initial schemes, cutoff, bounded fppf coverings) | `StacksFrontier/AlgebraicGeometry/Topologies/Fppf.lean`, `@[stacks 021R]` | **faithful**.  It records the choices of Stacks 021R explicitly; GL26 fixes a base scheme without naming them, and every `B` is a legitimate reading. |
| `S ∈ (Sch/S)_fppf` | `B.Contains S` | same | **faithful** |
| `(Sch/S)_fppf` | `BigFppfOver B S hS := Over (B.obj hS)` | same, `@[stacks 021S]` | **faithful** |
| algebraic space over `S` | `IsAlgebraicSpace B S hS F`: fppf sheaf, representable diagonal, a scheme atlas that is surjective and étale after every representable base change | `Basic.lean`, `@[stacks 025Y]` | **faithful** (Stacks 025Y, as GL26 adopts) |
| category `Sp/S` | `AlgebraicSpaces B S hS := ObjectProperty.FullSubcategory (IsAlgebraicSpace B S hS)`; morphisms are natural transformations | `Category.lean`, `@[stacks 02X2]` | **faithful** as a 1-category.  GL26 §2.4 uses the (2,1)-category `Sp/S`; for spaces its 2-morphisms are identities (Stacks 003S), so the 1-category is the same datum (`Spaces/Duality/Basic.lean`). |
| scheme ↪ space | `isAlgebraicSpace_yoneda` (`@[stacks 025Z]`); `yonedaSpace B S hS T` | `Category.lean` | **faithful**; full faithfulness is Yoneda. |
| fibre products `Y₁ ×_S Y₂`, `×_X` | `AlgebraicSpaces.hasPullbacks`; `isAlgebraicSpace_pullback`; products `AlgebraicSpaces.product`, `AlgebraicSpaces.isLimitBinaryFanProduct` (`@[stacks 02X0]`) | `Category.lean`, `Limits.lean` | **faithful**.  The repository's `Y₁ ×_S Y₂` is `fibreProduct` (`Spaces/IntegralTransform.lean`), AxiomMath's `AlgebraicSpaces.product`. |
| `\|X\|`, points (03BT) | `points B S hS F`, a quotient of `FieldValuedPoint`s; topology `pointTopology`; map `pointsMap` | `Points.lean` (`@[stacks 03BU]`), `PointsTopology.lean` | **faithful** |
| representative `t : Spec k → X` of `p ∈ \|X\|` | `structure FieldValuedPoint` (fields `carrier`, `field`, `contained`, `toBase`, `value`) | `Points.lean` | **faithful**, with one caveat: `k` satisfies `B.Contains (Spec k)` (field `contained`).  Every residue field does, but an arbitrary field extension need not, so GL26's quantification over all representatives (`lem:support_is_cohomological_for_finite_type_cohomology`) is rendered over the representatives in `B` (`Spaces/Points/Support.lean`). |
| decent (`lem:factor_residual_gerbes`) | `IsDecentSpace` (`@[stacks 03I8]`) | `Decent.lean` | **faithful** |
| étale presentation (`sec:prelim_stacks_notions`) | the atlas of `IsAlgebraicSpace`, a surjective étale `yoneda.obj U ⟶ F` | `Basic.lean` | **faithful**.  GL26's "finitely presented" is automatic (étale implies locally of finite presentation). |

## A.2 Properties of spaces and morphisms

All take `(f : F ⟶ G)` between presheaves on `BigFppfOver B S hS`, so they are applied to
`f.hom`.

| GL26 | AxiomMath | file, tag | verdict |
|---|---|---|---|
| quasi-compact space | `IsQuasiCompactSpace B S hS F` | `Morphisms.lean`, `@[stacks 03E3]` | **faithful** |
| quasi-compact morphism | `IsQuasiCompact B S hS f` | `Morphisms.lean`, `@[stacks 03HE]` | **faithful** |
| quasi-separated **space** | `IsAbsolutelyQuasiSeparated B S hS hZ F`, `hZ : B.Contains (⊤_ Scheme)` (quasi-separated over `Spec ℤ`) | `Separated.lean`, `@[stacks 03BS]` | **faithful**: GL26 follows Stacks, where a quasi-separated space is the absolute notion.  `hZ` is always available (`B.contains_terminal`). |
| quasi-separated / separated / locally separated morphism | `IsQuasiSeparated`, `IsSeparated`, `IsLocallySeparated` | `Morphisms.lean`, `@[stacks 03HL]` | **faithful** |
| separated space | `IsAbsolutelySeparated` | `Separated.lean`, `@[stacks 03BS]` | **faithful** |
| Noetherian space | `IsNoetherian B S hS hZ F` (quasi-compact, absolutely quasi-separated, étale-locally locally Noetherian) | `NoetherianSpaces.lean`, `@[stacks 03EA]` | **faithful** |
| proper | `IsProper := IsSeparated ∧ IsFiniteType ∧ UniversallyClosed` | `UniversallyClosed.lean`, `@[stacks 03ZM]` | **faithful** |
| flat | `IsFlat B S hS f` (flat on every étale chart square) | `Flat.lean`, `@[stacks 03MK]` | **faithful** |
| surjective | `IsSurjective B S hS f` (surjective on `points`) | `Flat.lean`, `@[stacks 03ME]` | **faithful** |
| locally of finite type / finite type | `IsLocallyOfFiniteType`, `IsFiniteType` | `FiniteType.lean`, `@[stacks 03XF]` | **faithful** |
| locally of finite presentation / finite presentation | `IsLocallyOfFinitePresentation` (`@[stacks 03XP]`), `IsFinitePresentation` | `FinitePresentation.lean` | **faithful** |
| étale | `IsEtale B S hS f` | `Morphisms.lean`, `@[stacks 03FR]` | **faithful** |
| smooth | `IsSmooth` | `Smooth.lean`, `@[stacks 03ZC]` | **faithful** |
| affine morphism | `IsAffineHom B S hS f` | `Morphisms/Affine.lean`, `@[stacks 03WF]` | **faithful** |
| quasi-affine morphism (`lem:quasi-affine_via_diagonal`) | `IsQuasiAffineHom` | `Morphisms/QuasiAffine.lean`, `@[stacks 03WL]` | **faithful** |
| open / closed immersion, immersion | `IsOpenImmersion`, `IsClosedImmersion`, `IsImmersion` | `Morphisms.lean`, `@[stacks 02YU]` | **faithful** |
| perfect morphism | `IsPerfect B S hS f` (a **morphism** property, not `RingedSite.IsPerfect` for objects) | `Morphisms/PseudoCoherent/Perfect.lean`, `@[stacks 06BZ]` | **faithful** |
| finite Tor dimension (`rmk:relative_perfects4`) | `HasFiniteTorDimension (g : Y' ⟶ Y)` (ring maps of affine étale chart squares of finite Tor dimension) | `HasFiniteTorDimension.lean`, untagged | **faithful (variant)**.  GL26 defines it by boundedness of `E ⊗^L Lf^*M` for `M ∈ Qcoh(X)`. |
| Tor independence (08IP) | `TorIndependent` | `TorIndependence.lean`, `@[stacks 08IP]` | **faithful**.  Flat implies Tor independent: `torIndependent_of_isFlat_left`. |

## A.3 Categories: `Mod`, `Qcoh`, `D`, `D_qc`, `Perf`, pseudo-coherent, `D^b_coh`, support

The repository's renderings are in `Spaces/Categories.lean`.

| GL26 | here | AxiomMath | file, tag | verdict |
|---|---|---|---|---|
| `X_étale` | — | `Space.SmallEtale B S hS F` (étale charts), `SmallEtale.topology` | `SmallEtaleSite.lean`, `@[stacks 03ED]` | **faithful** |
| `Mod(X)` | — | `Space.Modules.{u, m} B S hS F hF` on `smallEtaleRingedSite : RingedSite.{u+1, u, u}` | `RingedSite.lean` | **faithful** (Stacks 03LT) |
| `Qcoh(X)` | `qcoh X` | `QuasicoherentSheaves`; predicate `SheafOfModules.IsQuasicoherentOnSite` (every object has a covering on whose members `M` has a global presentation) | `RingedSite.lean`, `@[stacks 03G9]`; `StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentOnSite.lean` | **faithful** (Stacks 03DL(6)) |
| `D(X)` | `D B S hS X` | the canonical model (A.0) | Mathlib | **faithful** (unbounded) |
| `D_qc(X)` | `Dqc X` | `DerivedCategoryB.derivedCategoryB (qcoh X)`, i.e. all `H^n` quasi-coherent; AxiomMath's `QcohDerived`, category `QuasicoherentDerivedCategory` (`Dqc_fullSubcategory_eq`) | `QuasicoherentDerivedPushforward.lean`; `QuasicoherentDerivedCategory.lean`, `@[stacks 071X]`; `StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean` | **faithful** |
| `D_qc` triangulated | `Dqc_isTriangulated` | `isTriangulated_quasicoherentDerivedCategory` | `QuasicoherentWeakSerre.lean` (Stacks 06UQ) | **faithful**; outside the `Spaces` closure, so the input `Tag06UQInput` |
| `D^b_qc`, `D^-_qc`, `D^+_qc` | `Dbqc X`, `DminusQc X`, `DplusQc X` | `derivedCategoryBBounded`, `derivedCategoryBMinus`, `derivedCategoryBPlus` at `qcoh X` | `SerreSubcategory.lean` | **faithful** |
| coherent module | `coh X` | `IsQuasicoherentOnSite ∧ IsCoherentOnSite`, the body of the class `Space.IsCoherent` | `CoherentModules.lean` (Stacks 07UA) | **faithful** |
| `D^-_coh(X)` | `DminusCoh X` | `derivedCategoryBMinus (coh X)` | `SerreSubcategory.lean` | **faithful** |
| pseudo-coherent | `IsPseudoCoherent X` | `RingedSite.IsPseudoCoherent` on the small étale ringed site | `StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/PseudoCoherentObjects.lean`, `@[stacks 08FT]` | **faithful** |
| `D^b_coh(X)` | `DbCoh X` | `Dbqc X ∧ IsPseudoCoherent X`, GL26's definition (bounded pseudo-coherent, for Noetherian `X`) | — | **faithful**.  On a Noetherian space it is also `D^b_qc ∩ D^-_coh` (Stacks 08IK, `PseudoCoherent/PseudoCoherentIffCoherentHomology.lean`). |
| `Perf(X)` | `Perf X` | `perfectProperty B S hS X`: `RingedSite.IsPerfect`, `E ≅ Q(K)` with `K` locally strictly perfect on a covering of every object | `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/PerfectObjects.lean`, `@[stacks 08G5]`; `Perfect/LimitPerfectObjects.lean` | **faithful** (GL26 cites the section 08G4).  AxiomMath's `Perf` is a subcategory of `D(𝒪_X)`, GL26's of `D_qc`; they agree because perfect objects lie in `D_QCoh` (`qcohDerived_of_isPerfect_derivedCategoryB`, `Perfect/PerfectRetract.lean`). |
| `Supp(M)`, `M ∈ Qcoh` (`sec:preliminaries_stacks_support`) | — | `supportOfSheaf B S hS X F`: the points over which some geometric point has a nonzero stalk | `SheafSupport.lean` | **faithful (variant)**: the support of abelian sheaves (Stacks 04K7), which GL26 identifies with its `p(Supp p^*M)` (Stacks 07TY). |
| `Supp(E)`, `E ∈ D_qc` | `supp X E` | `⋃ⱼ supportOfSheaf (Hʲ E)`; "supported on `T`" is AxiomMath's `CohomologySupportedOn` (`cohomologySupportedOn_iff_supp_subset`) | `DerivedSupport.lean` | **faithful** |
| `D_{qc,Z}(X)` | `DqcSupported X T` | `Dqc X ∧ CohomologySupportedOn … T`; AxiomMath's category `quasicoherentDerivedSupportedOn X T` | `Perfect/SupportedQuasicoherentDerived.lean` | **faithful** |

## A.4 Functors

The repository's names for the four basic functors are in `Spaces/Functors.lean`; their
restrictions to `D_qc` are in `Spaces/AxiomMathInputs.lean`.

| GL26 | here | AxiomMath | file, tag | verdict |
|---|---|---|---|---|
| `Lf^*: D(Y) → D(X)` | `pull f` | `smallEtaleDerivedModulePullback B S hS f`, the left derived functor (06YY) for the morphism of small étale ringed topoi (03G8) | `SmallEtaleDerivedModulePullback.lean` | **faithful**; the `HasLeftDerivedFunctor` argument is found by instance. |
| `Rf_*: D(X) → D(Y)` | `push f` | `smallEtaleDerivedModulePushforward B S hS f`, the same body as `derivedModulePushforward`; identified with the total right derived functor of the direct image by `smallEtaleDerivedModulePushforwardIso` | `SmallEtaleDerivedBaseChange.lean`, `DerivedPushforwardHigherDirectImages.lean` | **faithful** |
| `Lf^* ⊣ Rf_*` on `D` | `pullPushAdj f` | `smallEtaleDerivedAdjunction B S hS f` (07A6) | `SmallEtaleDerivedBaseChange.lean` | **faithful** |
| `⊗^L` | `tensor X`, `tensorObj` | `smallEtaleDerivedTensor B S hS X` (06YU) | `SmallEtaleDerivedTensor.lean` | **faithful** |
| `Lf^*`, `Rf_*`, `⊗^L` preserve `D_qc` | `pullQc`, `pushQc`, `tensorQc` | `derivedQuasicoherent_smallEtaleDerivedModulePullback` (08F4, any `f`); `qcohDerived_derivedModulePushforward_obj` (08FA (1), `f` qcqs); `qcohDerived_smallEtaleDerivedTensor` (08F5) | `QuasicoherentDerivedPullback.lean`, `QuasicoherentDerivedDirectImage.lean`, `QuasicoherentDerivedTensorClosed.lean` | **faithful**; inputs `Tag08F4Input`, `Tag08FAInput`, `Tag08F5Input` |
| `L(gf)^* ≅ Lf^* Lg^*`, `R(gf)_* ≅ Rg_* Rf_*` | `dqcPullPushData` (`Spaces/Mates/Qcqs.lean`) | `smallEtaleDerivedPullbackCompIso`, `smallEtaleDerivedModulePullbackCompIso` (0D6D), `smallEtaleDerivedPushforwardCompIso` (0D6E) | `SmallEtaleDerivedBaseChange.lean`, `SmallEtaleDerivedModuleAdjunction.lean`, `DerivedPushforwardHigherDirectImages.lean` | **faithful**, as natural isomorphisms; the pseudofunctor is assembled here (C.6). |
| `Lf^*(E ⊗ G) ≅ Lf^*E ⊗ Lf^*G` | — | `smallEtaleDerivedPullbackTensorIso f` (07A4) | `SmallEtaleDerivedTensor.lean` | **faithful** |
| `D(X)`, `D_qc(X)` symmetric monoidal | `monoidalD`, `symmetricD`, `monoidalDqc`, `symmetricDqc` (`Spaces/Mates/Monoidal.lean`) | `Stacks.SheafOfModules.DerivedTensorProduct.monoidal` (0FPT), braiding `DerivedTensorProduct.braiding` | `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/AssociativityGeneral.lean`, `…/DerivedTensor/Braiding.lean` | **faithful**; definitions, not global instances (as in AxiomMath) |
| `Lf^*` monoidal (`sec:prelim_stacks_functors`) | `pullMonoidal`, `pullQcMonoidal`, `pullBraided`, `pullQcBraided` (`Spaces/Mates/`) | `smallEtaleDerivedPullbackMonoidal` (`SmallEtaleDerivedPullbackMonoidal.lean`); `quasicoherentDerivedPullbackMonoidal` takes the hypothesis `PullbackTensorAssociativity f`, which `smallEtaleDerivedPullbackTensorIso_associativity` proves | `SmallEtaleDerivedPullbackTensorCoherence.lean`, `QuasicoherentDerivedPullbackMonoidal.lean` | **faithful**; the coherence of 07A4 enters `Spaces` as `Mates.PullTensorAssocInput` and `Mates.PullTensorBraidingInput` (C.4) |
| `ℝ𝓗om` on `D(X)`; `- ⊗^L P ⊣ ℝ𝓗om(P, -)` | `sheafHom X`, `tensorSheafHomAdj` (`Spaces/InternalHom/Basic.lean`) | `smallEtaleDerivedSheafHom`, `smallEtaleDerivedTensorSheafHomAdjunction` (08J8) | `SmallEtaleDerivedSheafHom.lean` | **faithful** |
| coherator `Q: D(X) → D_qc(X)`, right adjoint of the inclusion (`lem:internal_hom`) | `coherator`, `coheratorAdj` | `isLeftAdjoint_ι_qcohDerived` (0CR4, `X` qcqs) | `CompactGeneration/QcqsDerivedCoherator.lean` | **faithful**; input `Tag0CR4Input` |
| bold `𝐑𝓗om = Q ∘ ℝ𝓗om` on `D_qc` | `qcHom`, `monoidalClosedDqc` | — | — | built here (C.5) |
| `f^×` | `upperTimes f hf`, `upperTimesAdj` (`Spaces/Duality/Basic.lean`) | `quasicoherentDerivedRightAdjoint`, `twistedInverseImage` (0E55) | `DualityRightAdjointBaseChange.lean`, `CompactGeneration/QcqsCompactGeneration.lean` | **faithful**; `upperTimes` is Mathlib's `Functor.rightAdjoint` of `pushQc` under the instance given by the input `Tag0E55Input`, isomorphic to AxiomMath's by uniqueness of adjoints |
| projection formula | — | `smallEtaleProjectionFormulaMap`, `isIso_smallEtaleProjectionFormulaMap` (08IN) | `SmallEtaleDerivedProjectionFormula.lean`, `SmallEtaleProjectionFormulaIso.lean` | **faithful** (`f` qcqs, `E, K ∈ D_QCoh`) |
| Tor-independent and flat base change | — | `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent` (08IR), `isIso_smallEtaleDerivedBaseChangeMap_of_isFlat` | `SmallEtaleDerivedTorIndependentBaseChange.lean` | **faithful** |
| `Rf_*` preserves `Perf` | — | `isPerfect_derivedModulePushforward_of_isProper` (0E4U: proper perfect morphism, Noetherian target); `isPerfect_derivedModulePushforward_and_isIso_baseChange_of_isFlat` (0CTM: proper, flat, finite presentation) | `Perfect/PerfectProperPushforward.lean`, `Perfect/CohomologyBaseChangeProper.lean` | **faithful** for these hypotheses; GL26's proper flat case is 0CTM. |
| `Rf_*` preserves `D^b_coh` | — | `derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport` (08GK) | `Perfect/DerivedPushforwardCoherentProperSupport.lean` | **faithful** |
| `Lf^*` preserves `Perf` and pseudo-coherence | — | `isPerfect_smallEtaleDerivedModulePullback` (08H4), `isPseudoCoherent_smallEtaleDerivedModulePullback` (08H6) | `Perfect/DerivedPullbackPerfect.lean`, `PseudoCoherent/DerivedPullback.lean` | **faithful** |
| `Lt^*` for a point `t: Spec k → X` | `pull` of the morphism of a `FieldValuedPoint` | — | — | **faithful**, with the caveat on `B.Contains (Spec k)` (A.1) |

The core functors and the base change, projection formula and composition maps are natural
transformations; 08IN, 08IR and 0E5I assert invertibility objectwise under hypotheses on the
object, as the papers do.

## A.5 Compactness and generation

| GL26 | AxiomMath | file, tag | verdict |
|---|---|---|---|
| compact object | `CategoryTheory.IsCompactObject.{w} K`: for every `I : Type w` and `E : I → C` with a coproduct, `⨁ i, (K ⟶ E i) → (K ⟶ ∐ E)` is bijective | `StacksFrontier/CategoryTheory/Triangulated/CompactObjects/ThickSubcategory.lean`, `@[stacks 07LS]` | AxiomMath's own notion, used on spaces at `w = u` |
| compact = perfect in `D_qc` | `isCompactObject_iff_isPerfect` (`X` qcqs) | `Perfect/PerfectCompactQcqs.lean`, `@[stacks 09M8]` | **faithful** |
| a single perfect generator | `exists_isPerfect_generator` (09IY); classical generator `Perfect/PerfectClassicalGenerator.lean` (0GFC); approximation by perfect complexes `Perfect/ApproximationQcqs.lean` (08HP) | `Perfect/PerfectCompactQcqs.lean` | **faithful** |
| `D_{qc,Z}` compactly generated, compacts = perfect | `isCompactObject_iff_isPerfect_of_supported` (0AED); `exists_isPerfect_generator_of_supported` (0AEC) | `Perfect/SupportedCompactPerfect.lean`, `Perfect/SupportedPerfectGenerator.lean` | **faithful** to `sec:prelim_stacks_perfects` (`\|X\| \ Z` quasi-compact is `IsCompact Tᶜ`) |
| Brown representability | `exists_isTriangulated_rightAdjoint_of_compact_generator` | `StacksFrontier/CategoryTheory/Triangulated/LocallySmallTransport.lean` | generic tool |

**The repository's compactness.**  `RelativeWeakApprox.IsCompactAb` (`WeakApprox/Basic.lean`)
asks that `Hom(K, -)` preserve coproducts indexed by the Hom universe `v` of the category;
`RelativeWeakApprox.SumUniverse.IsCompactAb.{w}` (`WeakApprox/SumUniverse.lean`) fixes the
index universe `w` separately.  `Spaces/Stacks/Bridges.lean` proves
`isCompactObject_iff_sumUniverse_isCompactAb`
(`IsCompactObject.{w} ↔ SumUniverse.IsCompactAb.{w}`, any `w`) and
`isCompactObject_iff_isCompactAb` (the case `w = v`).  On `D(𝒪_X)` the Hom universe is `u + 1`
and coproducts are indexed by `Type u`, so AxiomMath's 09M8, 09IY, 0AED speak of
`SumUniverse.IsCompactAb.{u}`.  The LP26 notions at a separate coproduct universe are in the
namespace `RelativeWeakApprox.SumUniverse`, which is how the categorical results apply to
`D_qc(X)`.

## A.6 Relative perfectness

| | definition | where |
|---|---|---|
| **GL26 `def:relative_perf_stacks`** | `f: Y → X`; `E ∈ D_qc(Y)` is `f`-perfect if `E ⊗^L Lf^*A ∈ D^b_qc(Y)` for all `A ∈ D^b_qc(X)`.  No flatness, finite presentation or pseudo-coherence. | `IsRelativelyPerfect` (`Spaces/RelativePerfect.lean`) |
| **GL26 `def:quasi_perf`** | `E ∈ D_qc(Y)` is `f`-quasi-perfect if `Rf_*(E ⊗^L P) ∈ Perf(X)` for all `P ∈ Perf(Y)` | `IsQuasiPerfect` (`Spaces/RelativePerfect.lean`) |
| **AxiomMath 0DKN** | `IsPerfectRelativeTo B S hS f _hflat _hlfp T E := IsPseudoCoherent E ∧ LocallyHasFiniteTorDimension T (…)`, with `f` flat and locally of finite presentation (unused arguments) and `T` a free family of derived tensor products; `IsPerfectRelativeToCanonical` takes the canonical one, and `isPerfectRelativeToCanonical` is a triangulated, saturated property (0DKR) | `Perfect/Relative.lean`, `Perfect/RelativeSubcategory.lean`, `@[stacks 0DKN]` |

**Verdict: different notion.**  GL26's `rem:comparison_stacks_project` relates them: for `f` flat
and locally of finite presentation between qcqs spaces, a pseudo-coherent `E` is 0DKN-perfect if
and only if it is `f`-perfect.  AxiomMath does not prove this comparison, and the repository
does not use 0DKN: GL26's two notions are defined directly from `tensorObj`, `pull`, `push`,
`Dbqc` and `Perf`.

## A.7 Nagata compactification and duality

| GL26 | AxiomMath | file, tag | verdict |
|---|---|---|---|
| Nagata compactification (`sec:duality_2cats`) | `hasCompactification_of_isSeparated_of_isFiniteType` (qcqs target, `f` separated of finite type); `HasCompactification f`: `f = j ≫ p` with `j` a quasi-compact open immersion and `p` proper | `NagataCompactification/Nagata.lean` (`@[stacks 0F4D]`), `NagataCompactification/HasCompactification.lean` | **faithful**, slightly stronger than GL26 needs.  The repository's compactifications are `Compactification` (`Spaces/Duality/Basic.lean`). |
| dualizing complex; `D = R𝓗om(-, K)` | `IsDualizingComplexOnSpace` (0E4Z); `dualizingComplex_duality` (0E51) | `DualizingComplexEtaleCharts.lean`, `DerivedDuality/SpaceDuality.lean` | **faithful** |
| `f^×` trace; `Rf_* 𝐑𝓗om(L, f^×K) ≅ 𝐑𝓗om(Rf_*L, K)` | 0E57, 0E58 | `DualityPushforwardTrace.lean` | **faithful** |
| `f^×` base change map | `quasicoherentDerivedRightAdjointBaseChange` (0E5B), `quasicoherentDerivedRightAdjointBaseChangeMap` (0E5D), pasting (0E5E, 0E5F), trace compatibility (0E5L) | `DualityBaseChange.lean`, `DualityRightAdjointBaseChange.lean`, `DualityBaseChangeMap.lean` | **faithful**, for Tor-independent squares of qcqs spaces.  The repository's map is `upperTimesBaseChange` (`SpacesVerified/Duality/BaseChange.lean`). |
| `f^×` base change **isomorphism** (`lem:neeman188`) | 0E5I (1)–(3): `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat` and its perfect and finite-Tor-dimension variants | `DualityRightAdjointBaseChangeAffineIso.lean`, `DualityRightAdjointBaseChangeAffinePerfect.lean`, `DualityRightAdjointBaseChangeAffineTorDimension.lean` | **special case**: affine bases only (C.8) |
| `f^!` (Neeman 2023, Construction 9.4), `ρ`, `σ`, `χ` (`lem:neeman186`–`lem:neeman189`) | no `f^!` functor for spaces; the comparison map of 0E5P and its invertibility for perfect objects (0E5Q) are present | `DualityPullbackComparison.lean`, `DualityPullbackComparisonPerfectDual.lean` | **absent** as a functor (C.3) |
| Grothendieck existence | `GrothendieckExistence/` | — | GL26 does not cite it. |

## A.8 Further notions of GL26 §3, §6, §8–§12 and LP26

* **Tor amplitude and finite Tor dimension of objects.**  AxiomMath's
  `LocallyHasFiniteTorDimension` (site level) and, for spaces, `HasTorAmplitudeOnQuasicoherent`
  (`TorAmplitudeQuasiCoherentTests.lean`): **faithful (variant)**, GL26 measures boundedness
  against `Qcoh` (`rmk:relative_perfects3`).
* **Derived fibres `Lt^*K` and fibrewise criteria.**  There is no packaged derived fibre; it is
  `pull` along a field-valued point (A.4).  AxiomMath's fibrewise bounded-below and bounded-above
  criteria are 0GFH, 0GFI, 0GFK, 0GFL (`Perfect/BoundedAboveCriterion.lean`,
  `Perfect/BoundedBelowCriterion.lean`), which `rem:comparison_stacks_project` calls alternative
  proofs.
* **Openness of loci (§11, §12).**  Proved in `Spaces/Openness/` and `Spaces/Locus/`; the Stacks
  tags these sections cite are in `AXIOMMATH_TAGS.md`.
* **Weak approximability** (`sec:loci__weak_approx`, LP26): not a Stacks notion (C.2).

## C. What the repository builds beyond AxiomMath's definitions

The rows keep their numbers, which docstrings cite.  Each construction takes the AxiomMath
theorems it needs as tagged inputs, proved in `SpacesVerified`; the numbered results built on
them are in [`COVERAGE.md`](COVERAGE.md).

| # | notion | needed by | where |
|---|---|---|---|
| C.1 | **integral transform** `Φ_K = Rp_{2*}(Lp_1^*(-) ⊗^L K)` and its relative form over `Z` | `sec:prelim_fm_setup` onwards | `transform`, `transformOver` (`Spaces/IntegralTransform.lean`); the base-change cube in `Spaces/BaseChange/`, kernels in `Spaces/Kernels/` |
| C.2 | **weak approximability** (Neeman) of `D_qc(X)` and `D_{qc,Z}(X)` | `sec:loci__weak_approx`, LP26 | categorical part `WeakApprox/`; over algebraic spaces `Spaces/LP26/` and `SpacesVerified/StandardWA.lean` |
| C.3 | **Neeman's `f^!`** `= Lj^* ∘ p^×` for a Nagata compactification, its independence of the compactification, `ρ`, `σ`, `χ` | §2.4 (`lem:neeman186`–`lem:neeman189`), §7, §11 | `upperTimes`, `upperShriek` (`Spaces/Duality/Basic.lean`); `nonempty_upperShriek_iso` (`SpacesVerified/Duality/Domination.lean`); `rho`, `sigma`, `chi` (`SpacesVerified/Duality/`) |
| C.4 | **`Lf^*` symmetric monoidal** on `D` and `D_qc` | `lem:spacey_Lipman_Hashimoto` | `pullMonoidal`, `pullQcMonoidal`, `pullBraided`, `pullQcBraided` (`Spaces/Mates/MonoidalPull.lean`, `Spaces/Mates/BraidedPull.lean`), from AxiomMath's 07A4 and its coherence (inputs `Mates.PullTensorAssocInput`, `Mates.PullTensorBraidingInput`) |
| C.5 | **closed symmetric monoidal `D_qc(X)`**: bold `𝐑𝓗om = Q ∘ ℝ𝓗om` and `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` on `D_qc` | `sec:prelim_stacks_internal_homs`, `lem:internal_hom`, `lem:spacey_Lipman_Hashimoto` | `qcHom`, `tensorQcRightQcHomAdj` (`Spaces/InternalHom/Basic.lean`); `monoidalClosedDqc`, `monoidalClosedDqcOfQcqs` (`Spaces/Mates/MonoidalClosed.lean`); `closedDeltaCategory_dqc` (`Spaces/Mates/DeltaMonoidal.lean`) |
| C.6 | **adjoint pair of monoidal pseudofunctors** `(L(-)^*, R(-)_*)` on qcqs spaces (Lipman (3.6.10)) | `lem:spacey_Lipman_Hashimoto`, §7 | `dqcPullPushData` (`Spaces/Mates/Qcqs.lean`), `dqcPullPushData_isMonoidal` (`Spaces/Mates/MonoidalPseudofunctor.lean`) |
| C.7 | **`f`-perfect and `f`-quasi-perfect** | §4, §5 and all headline results | `IsRelativelyPerfect`, `IsQuasiPerfect` (`Spaces/RelativePerfect.lean`); the comparison with 0DKN is not used (A.6) |
| C.8 | **`f^×` base change over non-affine bases** (globalizing 0E5I) | `lem:neeman188`, §7 | `upperTimesBaseChange` (`SpacesVerified/Duality/BaseChange.lean`), `isIso_upperTimesBaseChange_app_of_isOpenImmersion`, `isIso_upperTimesBaseChange_app_of_isEtale` (`SpacesVerified/Duality/`) |
| C.9 | **support and derived fibres** (`lem:support_is_cohomological_for_finite_type_cohomology`), with Iyengar–Lipman–Neeman, Lemma A.1 | §2.2, §3, §11 | `Spaces/Points/Support.lean` (`isZero_pull_iff_of_point_eq`, `SuppEqDerivedFibreSupportStatement`), `isZero_extendScalars_residueField_iff` (`Spaces/Points/DerivedNakayama.lean`), `SpacesVerified/PointsSupport.lean` |
| C.10 | **compactness bridge** `IsCompactObject ↔ IsCompactAb` and the generator bridges | every categorical result applied to `D_qc(X)` | `Spaces/Stacks/Bridges.lean` (A.5) |
| C.11 | **faithfully flat `Lf^*` is conservative on `D_qc`** | `lem:faithfully_flat_is_conservative` | `isZero_of_isZero_pull_of_isFlat_of_isSurjective`, `isIso_of_isIso_pull_map_of_isFlat_of_isSurjective` (`Spaces/Conservative/Flat.lean`) |

## D. Build cost

`scripts/axiommath/closure.py <AxiomMath checkout> <Module>...` counts the AxiomMath modules
(`Stacks*`) in an import closure, Mathlib excluded; `scripts/axiommath/built.py` lists those not
yet built.  The figures below are at `f56a316`, from `.lake/packages/Stacks`.  The whole of
AxiomMath is about 64 000 modules; `StacksFrontier.lean` is never imported as a whole.

| library | AxiomMath modules in the closure | note |
|---|---:|---|
| `Spaces` (the modules of `scripts/axiommath/spaces-imports.txt`) | about 6 750 (2.1 M lines) | free of `StacksFrontier.RingTheory.MilnorPatching.Relative` |
| `SpacesVerified` (with `Spaces`) | about 19 000 (5.7 M lines) | contains `MilnorPatching.Relative`, which peaks near 13.6 GB of memory (`scripts/axiommath/build.sh`) |

Build times and the memory set-up are in `README.md`, "Building", and `CLAUDE.md`, "Building".
Before adding an AxiomMath module to `spaces-imports.txt`, its closure is checked with
`closure.py`: a module whose closure would contain `MilnorPatching.Relative` or enlarge the
closure much is used through a tagged input instead.
