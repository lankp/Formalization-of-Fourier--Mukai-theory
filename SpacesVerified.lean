/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Affine
import SpacesVerified.AppendixA
import SpacesVerified.BaseChange
import SpacesVerified.BoxGeneration
import SpacesVerified.BaseChangeAdjoints.BetaBaseChangeMap
import SpacesVerified.BaseChangeAdjoints.Corollary94
import SpacesVerified.BaseChangeAdjoints.Lemma91
import SpacesVerified.BaseChangeAdjoints.Lemma92
import SpacesVerified.BaseChangeAdjoints.Proposition93AsStated
import SpacesVerified.Coherence
import SpacesVerified.CoherenceEtaleLocal
import SpacesVerified.Conservative
import SpacesVerified.Dbcoh
import SpacesVerified.DescentAscent.Equivalences
import SpacesVerified.DescentAscent.Proposition105
import SpacesVerified.Detecting
import SpacesVerified.Discharge
import SpacesVerified.Duality
import SpacesVerified.Duality.Annihilator
import SpacesVerified.Duality.BaseChange
import SpacesVerified.Duality.Chi
import SpacesVerified.Duality.Domination
import SpacesVerified.Duality.EtaleShriek
import SpacesVerified.Duality.FlatBaseChange
import SpacesVerified.Duality.FlatBoundedBaseChange
import SpacesVerified.Duality.Independence
import SpacesVerified.Duality.Kill
import SpacesVerified.Duality.Lemma515
import SpacesVerified.Duality.Nagata
import SpacesVerified.Duality.NonVacuity
import SpacesVerified.Duality.OpenKernel
import SpacesVerified.Duality.PerfectBaseChange
import SpacesVerified.Duality.FiniteTorDimension
import SpacesVerified.Duality.FlatPerfectBaseChange
import SpacesVerified.Duality.Projective
import SpacesVerified.Duality.ProperRestriction
import SpacesVerified.Duality.RepresentedCoherent
import SpacesVerified.Duality.RepresentedCoherentNonVacuity
import SpacesVerified.Duality.Rho
import SpacesVerified.Duality.RhoComposite
import SpacesVerified.Duality.RhoProper
import SpacesVerified.Duality.ShriekBaseChange
import SpacesVerified.Duality.ShriekBounded
import SpacesVerified.Duality.Sigma
import SpacesVerified.Duality.TorLocus.Pasting
import SpacesVerified.Duality.TorLocus.ProjectiveCoproducts
import SpacesVerified.Duality.TorLocus.Closure
import SpacesVerified.Duality.TorLocus.Localizing
import SpacesVerified.Duality.TorLocus.EtaleUpperShriek
import SpacesVerified.Duality.TorLocus.EtaleCoproducts
import SpacesVerified.Duality.TorLocus.PerfectCancellation
import SpacesVerified.Duality.TorLocus.LocallyClosedEmbedding
import SpacesVerified.Duality.TorLocus.AffineEmbedding
import SpacesVerified.Duality.TorLocus.CoproductClause
import SpacesVerified.Duality.TorLocus.CoproductInduction
import SpacesVerified.Duality.TorLocus.SigmaFiniteTorDimension
import SpacesVerified.Duality.TorLocus.RhoFiniteTorDimension
import SpacesVerified.PerfectLocus.MorphismDescent
import SpacesVerified.Duality.TorLocus.ShriekFiniteTorDimension
import SpacesVerified.Duality.TorLocus.PerfectLocusBaseChange
import SpacesVerified.Dualizable
import SpacesVerified.Elliptic
import SpacesVerified.EllipticFibrationNonVacuity
import SpacesVerified.EllipticNonVacuity
import SpacesVerified.EllipticFibre
import SpacesVerified.EllipticFibreCohomology
import SpacesVerified.EllipticFibreStatements
import SpacesVerified.EllipticFieldPoint
import SpacesVerified.EllipticFibreEnd
import SpacesVerified.EllipticSerre
import SpacesVerified.EllipticFibreExtOne
import SpacesVerified.Theorem17
import SpacesVerified.Equivalences.FieldDual
import SpacesVerified.Equivalences.Remark26
import SpacesVerified.Duality.UnboundedRestriction
import SpacesVerified.FromLemma92
import SpacesVerified.InternalHom
import SpacesVerified.InternalHomCoherence
import SpacesVerified.Kernels
import SpacesVerified.LP26
import SpacesVerified.LP26Inputs
import SpacesVerified.Lemma102
import SpacesVerified.Lemma36
import SpacesVerified.Lemma36Point
import SpacesVerified.Lemma39
import SpacesVerified.Proposition312
import SpacesVerified.Lemma65
import SpacesVerified.Lemma67
import SpacesVerified.Lemma720Affine
import SpacesVerified.Lemma720Charts
import SpacesVerified.LocallySmall
import SpacesVerified.Mates
import SpacesVerified.Openness
import SpacesVerified.PerfectFibres
import SpacesVerified.PerfectLocality
import SpacesVerified.Perfectness
import SpacesVerified.PointHom
import SpacesVerified.PerfectLocus.Affine
import SpacesVerified.PerfectLocus.Ring
import SpacesVerified.PerfectLocus.Space
import SpacesVerified.PointsSupport
import SpacesVerified.Properness
import SpacesVerified.PullbackHom
import SpacesVerified.QuasiPerfect
import SpacesVerified.QuasiPerfectNonVacuity
import SpacesVerified.QuasiPerfectRest
import SpacesVerified.Reflexive.Involution
import SpacesVerified.Reflexive.Lemma83
import SpacesVerified.ReflexiveLocus
import SpacesVerified.RelPerfect
import SpacesVerified.Section6
import SpacesVerified.Section6Rest
import SpacesVerified.StandardWA
import SpacesVerified.Statements
import SpacesVerified.Supported
import SpacesVerified.Theorem13
import SpacesVerified.Theorem518

/-!
# Full verification of the algebraic-space layer

Discharges every tagged AxiomMath input of the `Spaces` library by the AxiomMath
theorem it names (`SpacesVerified/Discharge.lean`, `Statements.lean`, `Affine.lean`,
`Supported.lean`, `BaseChange.lean`, `LP26Inputs.lean`, `Detecting.lean`, `Conservative.lean`,
`Duality.lean`, `InternalHom.lean`, `QuasiPerfect.lean`, `BoxGeneration.lean`, `Perfectness.lean`, `PerfectLocality.lean`,
`RelPerfect.lean`; consequences in `PullbackHom.lean`, `LP26.lean`, `StandardWA.lean`,
`LocallySmall.lean`, `Coherence.lean`, `Kernels.lean`, `PerfectFibres.lean`,
`InternalHomCoherence.lean`, `Properness.lean`, `Dbcoh.lean`, `AppendixA.lean`,
`QuasiPerfectNonVacuity.lean`, `PointHom.lean`, `Lemma36Point.lean`, `Lemma36.lean`,
`QuasiPerfectRest.lean`, `Mates.lean`, `PointsSupport.lean`, `Lemma39.lean`, `Lemma102.lean`, `Lemma720Affine.lean`,
`Lemma720Charts.lean`, `Lemma65.lean`, `Lemma67.lean`, `Dualizable.lean`, `CoherenceEtaleLocal.lean`, `Section6.lean`, `Theorem13.lean`,
`Section6Rest.lean`, `ReflexiveLocus.lean`, `Theorem518.lean`, `Openness.lean`,
`FromLemma92.lean`, `Elliptic.lean`, `EllipticNonVacuity.lean`, `EllipticFibrationNonVacuity.lean` (an elliptic fibration with nonempty base), `EllipticFibre.lean`, `EllipticFibreCohomology.lean`,
`EllipticFibreStatements.lean`, `EllipticFieldPoint.lean`, `EllipticFibreEnd.lean`, `EllipticSerre.lean`, `EllipticFibreExtOne.lean`, `Theorem17.lean`; GL26 Remarks 2.6 and 2.7 and duality over a field in `Equivalences/`;
GL26 Lemmas
2.21, 2.23, 2.24 and 5.15 in `Duality/`, which imports the AxiomMath duality modules directly;
GL26 Lemma 8.5 in `Reflexive/Involution.lean`; GL26 Lemma 8.3 in `Reflexive/Lemma83.lean`; GL26 Proposition 9.3 ("in particular") and
Corollary 9.4 in `BaseChangeAdjoints/Corollary94.lean`; GL26 Lemma 9.1, for the base change map of
Stacks 0E5D, in `BaseChangeAdjoints/Lemma91.lean`; the identification of that map with the
`^*`-`^×` base change map of Lemma-Definition 7.15, and Lemma 9.1 for the latter, in
`BaseChangeAdjoints/BetaBaseChangeMap.lean`; GL26 Lemma 9.2 in
`BaseChangeAdjoints/Lemma92.lean`; GL26 Propositions 9.3, 9.6 and Lemma 9.5 in
`BaseChangeAdjoints/Proposition93AsStated.lean`; Neeman's Lemma 5.14 in `PerfectLocus/`; GL26
Proposition 10.5 in `DescentAscent/Proposition105.lean`; GL26 Lemma 10.9, Propositions 10.11 (1)
and 10.12, Theorem 10.13 (1) ⇔ (2) in `DescentAscent/Equivalences.lean`), so that the
results over algebraic
spaces hold unconditionally with axioms `propext`, `Classical.choice`, `Quot.sound` only.
Building it compiles AxiomMath theorem modules beyond `Spaces`' definitions; see README, "Building".
-/
