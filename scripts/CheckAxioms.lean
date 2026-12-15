module

import Lean
import all EndpointFN
import all EndpointFN.Analysis.Affine
import all EndpointFN.Analysis.Critical
import all EndpointFN.Analysis.CriticalScales
import all EndpointFN.Analysis.Dyadic
import all EndpointFN.Analysis.Excess
import all EndpointFN.Analysis.Gauge
import all EndpointFN.Analysis.GaugeEnvelope
import all EndpointFN.Analysis.Gradient
import all EndpointFN.Analysis.GradientGlobal
import all EndpointFN.Analysis.GradientOfExpansions
import all EndpointFN.Analysis.Iteration
import all EndpointFN.Analysis.Logarithmic
import all EndpointFN.Analysis.Radial
import all EndpointFN.Analysis.Reconstruction
import all EndpointFN.Analysis.ScaleGrid
import all EndpointFN.Cartan.Application
import all EndpointFN.Cartan.Basic
import all EndpointFN.Cartan.Candidate
import all EndpointFN.Cartan.Cubic
import all EndpointFN.Cartan.DirectionalBound
import all EndpointFN.Cartan.FixedDimension
import all EndpointFN.Cartan.MeanBound
import all EndpointFN.Cartan.Normalized
import all EndpointFN.Cartan.OffDiagonal
import all EndpointFN.Cartan.Operator
import all EndpointFN.Cartan.Parametrization
import all EndpointFN.Cartan.PucciExtension
import all EndpointFN.Cartan.Separation
import all EndpointFN.Cartan.Solution
import all EndpointFN.Cartan.Spectral
import all EndpointFN.Cartan.SpectralTrace
import all EndpointFN.Cartan.TraceControl
import all EndpointFN.Cartan.TraceLipschitz
import all EndpointFN.Cartan.Triple
import all EndpointFN.Endpoint.Amplitude
import all EndpointFN.Endpoint.ComparisonError
import all EndpointFN.Endpoint.ExpansionCritical
import all EndpointFN.Endpoint.ExpansionLog
import all EndpointFN.Endpoint.Family
import all EndpointFN.Endpoint.FixedScale
import all EndpointFN.Endpoint.InteriorEstimate
import all EndpointFN.Endpoint.InteriorExpansion
import all EndpointFN.Endpoint.InteriorGeometry
import all EndpointFN.Endpoint.InteriorGradient
import all EndpointFN.Endpoint.Localized
import all EndpointFN.Endpoint.Operator
import all EndpointFN.Endpoint.Pointwise
import all EndpointFN.Endpoint.Results
import all EndpointFN.Endpoint.ScaledSolution
import all EndpointFN.Endpoint.ScaledTest
import all EndpointFN.Endpoint.ScalingNorms
import all EndpointFN.Endpoint.Subclass
import all EndpointFN.Endpoint.TestSimilarity
import all EndpointFN.Endpoint.WeightedExpansion
import all EndpointFN.Foundation.ABPNorm
import all EndpointFN.Foundation.Alexandrov
import all EndpointFN.Foundation.AlexandrovFoundation
import all EndpointFN.Foundation.Ambient
import all EndpointFN.Foundation.ApertureArea
import all EndpointFN.Foundation.ApertureExtension
import all EndpointFN.Foundation.ApertureGain
import all EndpointFN.Foundation.ApertureGeometry
import all EndpointFN.Foundation.ApertureJacobian
import all EndpointFN.Foundation.ApertureLimit
import all EndpointFN.Foundation.ApertureScales
import all EndpointFN.Foundation.ApertureSet
import all EndpointFN.Foundation.ApertureStep
import all EndpointFN.Foundation.BarrierApproximation
import all EndpointFN.Foundation.BarrierReduction
import all EndpointFN.Foundation.BarrierSeries
import all EndpointFN.Foundation.BoundaryBarriers
import all EndpointFN.Foundation.ClassicalContact
import all EndpointFN.Foundation.ContactBall
import all EndpointFN.Foundation.ContactBarrier
import all EndpointFN.Foundation.ContactComparison
import all EndpointFN.Foundation.ContactDecay
import all EndpointFN.Foundation.ContactDeterminant
import all EndpointFN.Foundation.ContactMinorant
import all EndpointFN.Foundation.ContactPeano
import all EndpointFN.Foundation.ContactScale
import all EndpointFN.Foundation.ContactSet
import all EndpointFN.Foundation.ContactSubset
import all EndpointFN.Foundation.ContactTransfer
import all EndpointFN.Foundation.ContactVolume
import all EndpointFN.Foundation.ContinuousBarrierReduction
import all EndpointFN.Foundation.ContinuousBarriers
import all EndpointFN.Foundation.ContinuousComparison
import all EndpointFN.Foundation.ContinuousSourceCorrection
import all EndpointFN.Foundation.ConvexBasics
import all EndpointFN.Foundation.ConvexDerivative
import all EndpointFN.Foundation.CubeGeometry
import all EndpointFN.Foundation.Cutoff
import all EndpointFN.Foundation.CutoffProduct
import all EndpointFN.Foundation.Dirichlet
import all EndpointFN.Foundation.DirichletRhs
import all EndpointFN.Foundation.DoublingDifference
import all EndpointFN.Foundation.DyadicQuotient
import all EndpointFN.Foundation.ExceptionalCover
import all EndpointFN.Foundation.GaussianBarrier
import all EndpointFN.Foundation.GaussianHessian
import all EndpointFN.Foundation.GlobalContacts
import all EndpointFN.Foundation.GoodScale
import all EndpointFN.Foundation.GoodSet
import all EndpointFN.Foundation.Hessian
import all EndpointFN.Foundation.HolderIteration
import all EndpointFN.Foundation.HomogeneousAffine
import all EndpointFN.Foundation.HomogeneousBound
import all EndpointFN.Foundation.IncrementEstimate
import all EndpointFN.Foundation.IncrementIteration
import all EndpointFN.Foundation.InteriorGradient
import all EndpointFN.Foundation.InteriorHolder
import all EndpointFN.Foundation.LargeBallDirichlet
import all EndpointFN.Foundation.LocalContactBarrier
import all EndpointFN.Foundation.LocalPucciReplacement
import all EndpointFN.Foundation.LocalSourceTransfer
import all EndpointFN.Foundation.LocalizedLevels
import all EndpointFN.Foundation.LpDifference
import all EndpointFN.Foundation.LpSubsolution
import all EndpointFN.Foundation.MaximalCover
import all EndpointFN.Foundation.MaximalSeries
import all EndpointFN.Foundation.Maximum
import all EndpointFN.Foundation.Mollification
import all EndpointFN.Foundation.MollificationDeriv
import all EndpointFN.Foundation.MollificationLp
import all EndpointFN.Foundation.MollificationOperator
import all EndpointFN.Foundation.NullImage
import all EndpointFN.Foundation.OrdinaryABPRhs
import all EndpointFN.Foundation.OrdinaryDifference
import all EndpointFN.Foundation.PeanoBarrier
import all EndpointFN.Foundation.PeanoDifference
import all EndpointFN.Foundation.PeanoSign
import all EndpointFN.Foundation.PeanoWeak
import all EndpointFN.Foundation.Perron
import all EndpointFN.Foundation.PerronBasic
import all EndpointFN.Foundation.PerronContinuity
import all EndpointFN.Foundation.PerronRhs
import all EndpointFN.Foundation.PerronRhsBarriers
import all EndpointFN.Foundation.PerronRhsBasic
import all EndpointFN.Foundation.PerronRhsClass
import all EndpointFN.Foundation.PerronRhsContinuity
import all EndpointFN.Foundation.PerronRhsTranslation
import all EndpointFN.Foundation.PerronSup
import all EndpointFN.Foundation.PerronTest
import all EndpointFN.Foundation.PerronTranslation
import all EndpointFN.Foundation.Prox
import all EndpointFN.Foundation.Pucci
import all EndpointFN.Foundation.PucciAverage
import all EndpointFN.Foundation.PucciBounds
import all EndpointFN.Foundation.PucciDifference
import all EndpointFN.Foundation.PucciExpansion
import all EndpointFN.Foundation.PucciFamily
import all EndpointFN.Foundation.PucciHarnack
import all EndpointFN.Foundation.PucciLocalExpansion
import all EndpointFN.Foundation.PucciMean
import all EndpointFN.Foundation.PucciMollification
import all EndpointFN.Foundation.PucciScaledSublevel
import all EndpointFN.Foundation.PucciSecondBall
import all EndpointFN.Foundation.PucciSecondDifference
import all EndpointFN.Foundation.PucciSecondLower
import all EndpointFN.Foundation.PucciSecondPoint
import all EndpointFN.Foundation.PucciSemiconcave
import all EndpointFN.Foundation.PucciSimilarity
import all EndpointFN.Foundation.PucciSupport
import all EndpointFN.Foundation.PucciTrace
import all EndpointFN.Foundation.PucciTraceIntegral
import all EndpointFN.Foundation.Quadratic
import all EndpointFN.Foundation.QuadraticScale
import all EndpointFN.Foundation.RangeGain
import all EndpointFN.Foundation.ReplacementBound
import all EndpointFN.Foundation.RhsComparison
import all EndpointFN.Foundation.RhsOrder
import all EndpointFN.Foundation.RiemannTaylor
import all EndpointFN.Foundation.RoughABP
import all EndpointFN.Foundation.RoughDifference
import all EndpointFN.Foundation.ScaledReplacement
import all EndpointFN.Foundation.SecondDifferenceAffine
import all EndpointFN.Foundation.SecondDifferenceIntegral
import all EndpointFN.Foundation.SecondDifferences
import all EndpointFN.Foundation.SemiconvexABP
import all EndpointFN.Foundation.SemiconvexJet
import all EndpointFN.Foundation.SemiconvexReduction
import all EndpointFN.Foundation.SmoothABP
import all EndpointFN.Foundation.SmoothABPDual
import all EndpointFN.Foundation.SmoothContact
import all EndpointFN.Foundation.SmoothExpansion
import all EndpointFN.Foundation.SmoothTest
import all EndpointFN.Foundation.SourceAverages
import all EndpointFN.Foundation.SourceContraction
import all EndpointFN.Foundation.SourceCover
import all EndpointFN.Foundation.SourceDecay
import all EndpointFN.Foundation.SourceIteration
import all EndpointFN.Foundation.SourceLevels
import all EndpointFN.Foundation.SourceMajorant
import all EndpointFN.Foundation.SourceMean
import all EndpointFN.Foundation.SourceTransfer
import all EndpointFN.Foundation.StrictBallDrop
import all EndpointFN.Foundation.StrictComparison
import all EndpointFN.Foundation.SubboxMeasureGrowth
import all EndpointFN.Foundation.SubcriticalABP
import all EndpointFN.Foundation.SubcriticalLevels
import all EndpointFN.Foundation.Subgrad
import all EndpointFN.Foundation.SubgradApprox
import all EndpointFN.Foundation.SublevelMeasure
import all EndpointFN.Foundation.SublevelMeasureComplement
import all EndpointFN.Foundation.SubsolutionCutoff
import all EndpointFN.Foundation.SupConvolution
import all EndpointFN.Foundation.SupConvolutionRhs
import all EndpointFN.Foundation.SuperlevelDecay
import all EndpointFN.Foundation.SymmetricJet
import all EndpointFN.Foundation.TransferAverage
import all EndpointFN.Foundation.TransferCover
import all EndpointFN.Foundation.Viscosity
import all EndpointFN.Foundation.WeakDifference
import all EndpointFN.Foundation.WeakSeries
import all EndpointFN.Foundation.WeightedLevels
import all EndpointFN.Foundation.WeightedPucciMean
import all EndpointFN.Foundation.WeightedRadial
import all EndpointFN.Foundation.ZeroEquation
import all EndpointFN.Frozen.AffineError
import all EndpointFN.Frozen.C1HolderLoc
import all EndpointFN.Frozen.C1ModLoc
import all EndpointFN.Frozen.CampanatoCritical
import all EndpointFN.Frozen.CampanatoLog
import all EndpointFN.Frozen.ClassPointwiseCritical
import all EndpointFN.Frozen.ClassPointwiseLog
import all EndpointFN.Frozen.ClassicalSource
import all EndpointFN.Frozen.Elliptic
import all EndpointFN.Frozen.EndpointFamily
import all EndpointFN.Frozen.Excess
import all EndpointFN.Frozen.ExpandsAt
import all EndpointFN.Frozen.GradientOfExpansions
import all EndpointFN.Frozen.HasHessian
import all EndpointFN.Frozen.HomogeneousEstimate
import all EndpointFN.Frozen.HomogeneousReplacement
import all EndpointFN.Frozen.HomogeneousSolution
import all EndpointFN.Frozen.InFamily
import all EndpointFN.Frozen.Inside
import all EndpointFN.Frozen.InteriorGradientCritical
import all EndpointFN.Frozen.InteriorGradientLog
import all EndpointFN.Frozen.InteriorRadius
import all EndpointFN.Frozen.IsModulus
import all EndpointFN.Frozen.LocalLp
import all EndpointFN.Frozen.LocalWeakLp
import all EndpointFN.Frozen.LogWeight
import all EndpointFN.Frozen.LpSolution
import all EndpointFN.Frozen.ModulusSeminorm
import all EndpointFN.Frozen.Point
import all EndpointFN.Frozen.PointwiseCritical
import all EndpointFN.Frozen.PointwiseLog
import all EndpointFN.Frozen.Pucci
import all EndpointFN.Frozen.Recurrence
import all EndpointFN.Frozen.SingularProfileTest
import all EndpointFN.Frozen.SobolevTest
import all EndpointFN.Frozen.Sym
import all EndpointFN.Frozen.TwoScale
import all EndpointFN.Frozen.WeakPartial
import all EndpointFN.Profile.AngularCone
import all EndpointFN.Profile.AngularMaximum
import all EndpointFN.Profile.ConeFailure
import all EndpointFN.Profile.ConeLevels
import all EndpointFN.Profile.Definite
import all EndpointFN.Profile.IteratedIntegral
import all EndpointFN.Profile.LogBounds
import all EndpointFN.Profile.LogCorrection
import all EndpointFN.Profile.LogDerivatives
import all EndpointFN.Profile.LogEstimates
import all EndpointFN.Profile.LogExtension
import all EndpointFN.Profile.LogSources
import all EndpointFN.Profile.ProfileCompact
import all EndpointFN.Profile.ProfileScaling
import all EndpointFN.Profile.ProfileStrong
import all EndpointFN.Profile.ProfileTails
import all EndpointFN.Profile.ProfileWeak
import all EndpointFN.Profile.RadialBound
import all EndpointFN.Profile.RadialDeriv
import all EndpointFN.Profile.RadialHessian
import all EndpointFN.Profile.RadialProduct
import all EndpointFN.Profile.Result
import all EndpointFN.Profile.SourceCone
import all EndpointFN.Providers.CampanatoCritical
import all EndpointFN.Providers.CampanatoLog
import all EndpointFN.Providers.ClassPointwiseCritical
import all EndpointFN.Providers.ClassPointwiseLog
import all EndpointFN.Providers.EndpointFamily
import all EndpointFN.Providers.GradientOfExpansions
import all EndpointFN.Providers.HomogeneousEstimate
import all EndpointFN.Providers.HomogeneousReplacement
import all EndpointFN.Providers.InteriorGradientCritical
import all EndpointFN.Providers.InteriorGradientLog
import all EndpointFN.Providers.PointwiseCritical
import all EndpointFN.Providers.PointwiseLog
import all EndpointFN.Providers.SingularProfileTest
import all EndpointFN.Providers.TwoScale
import all Examples
import all Examples.Counterexample
import all Examples.NegativeMultiplier
import all Examples.Perturbation
import all Examples.RadialTerm

/-! # Trust boundary of the library and the examples

Import every module with its private declarations. Select constants by their
defining module, so that the check includes auxiliary proofs and definitions
outside the EndpointFN namespace. The list below additionally requires the
public statements and the examples to be present.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let expected : Array Name := #[
    `EndpointFN.Point,
    `EndpointFN.Sym,
    `EndpointFN.pucci,
    `EndpointFN.elliptic,
    `EndpointFN.in_family,
    `EndpointFN.excess,
    `EndpointFN.logWeight,
    `EndpointFN.inside,
    `EndpointFN.c1_holder_loc,
    `EndpointFN.interiorRadius,
    `EndpointFN.affineError,
    `EndpointFN.has_hessian,
    `EndpointFN.homogeneous_solution,
    `EndpointFN.local_lp,
    `EndpointFN.weak_partial,
    `EndpointFN.sobolev_test,
    `EndpointFN.lp_solution,
    `EndpointFN.classical_source,
    `EndpointFN.local_weak_lp,
    `EndpointFN.is_modulus,
    `EndpointFN.modulusSeminorm,
    `EndpointFN.c1_mod_loc,
    `EndpointFN.expands_at,
    `EndpointFN.recurrence,
    `EndpointFN.homogeneous_estimate,
    `EndpointFN.homogeneous_replacement,
    `EndpointFN.two_scale,
    `EndpointFN.pointwise_log,
    `EndpointFN.class_pointwise_log,
    `EndpointFN.gradient_of_expansions,
    `EndpointFN.interior_gradient_log,
    `EndpointFN.pointwise_critical,
    `EndpointFN.class_pointwise_critical,
    `EndpointFN.interior_gradient_critical,
    `EndpointFN.campanato_log,
    `EndpointFN.campanato_critical,
    `EndpointFN.singular_profile_test,
    `EndpointFN.endpoint_family,
    `EndpointFN.Analysis.S4_radial_criterion,
    `EndpointFN.Foundation.V3_ae_invariance,
    `EndpointFN.Foundation.V3_zero_equivalence,
    `EndpointFN.Endpoint.Intro_ball_log,
    `EndpointFN.Endpoint.Intro_ball_critical,
    `EndpointFN.Endpoint.D3_local_log,
    `EndpointFN.Endpoint.D3_local_critical,
    `EndpointFN.Cartan.singular_profile_in_eight_dimensions,
    `SignedExample.radial_form,
    `SignedExample.radial_separation,
    `SignedExample.perturbed_solution,
    `SignedExample.negative_constant_fails,
    `Counterexample.majorant_eq,
    `Counterexample.memLp_at_power_equality,
    `Counterexample.not_memLp_at_log_equality]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules := env.header.moduleNames
  let isProject := fun (m : Name) => (`EndpointFN).isPrefixOf m || (`Examples).isPrefixOf m
  let project := modules.filter isProject
  unless project.size == 299 do
    throwError "Expected 299 modules, loaded {project.size}. Check the import list."
  -- Read each module separately. Mathlib can also generate some of the same
  -- simp lemmas, so selecting by getModuleIdxFor? alone would miss names.
  let mut owned : NameSet := {}
  let mut records : Nat := 0
  for i in [:modules.size] do
    unless isProject modules[i]! do continue
    unless env.header.modules[i]!.importAll do
      throwError "Missing private declarations of {modules[i]!}"
    for ci in env.header.moduleData[i]!.constants do
      if ci.isUnsafe || ci.isPartial || ci.isAxiom then
        throwError "Unsafe, partial or axiomatic declaration {ci.name}"
      let some actual := env.find? ci.name | throwError "Missing declaration {ci.name}"
      unless actual == ci do
        throwError "Inconsistent declaration {ci.name} from {modules[i]!}"
      owned := owned.insert ci.name
      records := records + 1
  let names := owned.toList
  for n in expected do
    unless owned.contains n do
      throwError "Missing project declaration {n}"
  let mut thms : Nat := 0
  for n in names do
    let some ci := env.find? n | throwError "Missing information for {n}"
    if ci.isTheorem then thms := thms + 1
    let deps ← Lean.collectAxioms n
    for dep in deps do
      unless allowed.contains dep do
        throwError "{n} depends on the disallowed axiom {dep}"
    if expected.contains n then
      liftIO <| IO.println s!"{n}   {deps}"
  unless records == 1446 && names.length == 1442 && thms == 1362 do
    throwError "Unexpected inventory of {records} records, {names.length} constants and {thms} theorems"
  liftIO <| IO.println s!"Checked {names.length} declarations in {project.size} modules, including {thms} theorems."
  liftIO <| IO.println "All axioms are in {propext, Classical.choice, Quot.sound}."
