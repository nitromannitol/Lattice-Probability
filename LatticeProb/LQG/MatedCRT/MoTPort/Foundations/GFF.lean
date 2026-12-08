/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.MoTPort.Foundations.GFF at commit fdb5cad; only the module paths of local imports are changed, a deprecated import is replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
/- Provenance: ported from an earlier mating-of-trees formalization; only imports and namespace names were changed. -/
module

public import LatticeProb.LQG.MatedCRT.MoTPort.Foundations.Field
public import LatticeProb.LQG.Metric.Field.ZeroBoundary
public import LatticeProb.LQG.Metric.Field.ExistGFF
public import LatticeProb.LQG.Metric.Field.GFFInvariance
public import LatticeProb.LQG.Metric.Field.CircleAvgRate
public import LatticeProb.LQG.Metric.Blueprint.CONFDefs
public import LatticeProb.LQG.Metric.Blueprint.M2Defs
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoDegree
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import LatticeProb.LQG.Metric.Blueprint.LMResults
public import LatticeProb.LQG.Metric.Papers.GM.S1.Dilate
public import LatticeProb.LQG.Metric.Papers.GM.S3.DeterministicScale
public import LatticeProb.LQG.Metric.Field.ZeroBoundaryAffine
public import LatticeProb.LQG.Metric.Field.Measurable
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import LatticeProb.LQG.Metric.Field.MeasurableAvg
public import LatticeProb.LQG.Metric.Field.MarkovWeyl3
public import LatticeProb.LQG.Metric.Field.MarkovExt
public import LatticeProb.LQG.Metric.Field.MarkovNorm
public import LatticeProb.LQG.QuantumZipper.Proofs.Analysis.Pushforward
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.DualNorm
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.Polar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Algebra.QuadraticDiscriminant
public import LatticeProb.LQG.Metric.Field.ExistKolm
public import LatticeProb.LQG.Metric.Field.ExistRect
public import LatticeProb.LQG.Metric.Field.ExistKerId
public import LatticeProb.LQG.Metric.Field.ExistSFub2
public import LatticeProb.LQG.Dimension.LFPP.SegCombLaw
public import LatticeProb.LQG.Metric.Papers.GM.S2.SpatialIndepCirc
public import LatticeProb.LQG.Metric.Field.HeatMollifyVar
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import LatticeProb.LQG.QuantumZipper.Common.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LatticeProb.LQG.Metric.Papers.GM.S3.GoodAnnulusMeas
public import LatticeProb.LQG.Metric.Papers.GM.S2.ThinAnnulus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.Measurability
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Moments.Variance
public import LatticeProb.LQG.Metric.Statement.Metric
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UnitInterval
public import LatticeProb.LQG.Metric.Metric.InternalLimitC
public import LatticeProb.LQG.Metric.Metric.LengthSpace
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import LatticeProb.LQG.Metric.Papers.GM.S2.TightLaw
public import LatticeProb.LQG.Metric.Blueprint.DFGPSEstimates
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import LatticeProb.LQG.Metric.Metric.Geodesic
public import LatticeProb.LQG.Metric.Metric.InternalC
public import LatticeProb.LQG.Metric.Metric.Internal
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Tietze
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.RMTStep3
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.HoloLog
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsUnivalent
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Path
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsCayley
public import LatticeProb.LQG.Metric.Topo.RectMeet
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.Instances.AddCircle.Real
public import LatticeProb.LQG.Metric.Field.CircleAvgGaussLim
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import LatticeProb.LQG.Metric.Statement.GFF
public import LatticeProb.LQG.QuantumZipper.GFF.Kernels
public import LatticeProb.LQG.QuantumZipper.Field.Sample
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux1
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.MapComap
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux2
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import LatticeProb.LQG.Metric.Field.ZeroBoundaryLaw
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LatticeProb.LQG.Metric.Metric.CurveNatural
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMMoments
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Algebra.Order.Floor
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.OptionalStopping
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import LatticeProb.LQG.Metric.Papers.GM.S4.Regularity
public import LatticeProb.LQG.Metric.Statement.LQGMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_3Tail
public import LatticeProb.LQG.Metric.Papers.GM.S2.TightA
public import LatticeProb.LQG.Metric.Field.CircleAvgProc
public import Mathlib.Probability.Moments.Basic
public import LatticeProb.LQG.Metric.Blueprint.DFGPSScaling
public import LatticeProb.LQG.Metric.Papers.GM.S1.FieldAux
public import Mathlib.Algebra.Order.Field.GeomSum
public import LatticeProb.LQG.Metric.Metric.SetDist
public import LatticeProb.LQG.Dimension.LFPP.RecordsAux1
public import LatticeProb.LQG.Metric.Papers.GM.S2.TightBlueprint
public import LatticeProb.LQG.Metric.Statement.LFPP
public import LatticeProb.LQG.Metric.Field.GFFLaw
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import LatticeProb.LQG.Metric.Papers.DFGPS.L3_2Meas
public import LatticeProb.LQG.Metric.Metric.WeylLQG
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import LatticeProb.LQG.Metric.Papers.GM.S2.SpatialIndepZB
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Process.Filtration
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Probability.ConditionalExpectation
public import LatticeProb.LQG.Metric.Field.CircleAvgBridge
public import LatticeProb.LQG.Metric.Field.CircleAvgCont
public import Mathlib.Topology.TietzeExtension
public import LatticeProb.LQG.Metric.Papers.GM.S2.Bilip
public import LatticeProb.LQG.Metric.Papers.DDDF.S6P21
public import LatticeProb.LQG.Metric.Papers.DDDF.LenBasic
public import LatticeProb.LQG.Metric.Field.WhiteNoiseCont
public import LatticeProb.LQG.Metric.Field.WhiteNoiseKernel
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import LatticeProb.LQG.Metric.Gaussian.PittVector
public import LatticeProb.LQG.Metric.LFPP.PathPiece
public import LatticeProb.LQG.Metric.Field.WhiteNoisePsi
public import Mathlib.Analysis.Complex.ExponentialBounds
public import LatticeProb.LQG.Metric.Gaussian.FerniqueDZZ
public import LatticeProb.LQG.Metric.Papers.DDDF.RSWPath
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Algebra.Group.Pointwise
public import LatticeProb.LQG.Metric.Topo.RectCross
public import LatticeProb.LQG.Metric.Field.WhiteNoise
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.ENNReal.Real
public import LatticeProb.LQG.Metric.Papers.DZZ.S2Box
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.KolmN
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.Topology.Bases
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.GermZeroOne
public import Mathlib.Probability.HasLaw
public import LatticeProb.LQG.Metric.LFPP.PathConcat
public import LatticeProb.LQG.Dimension.LFPP.TreeInequalityAux
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.PSeries
public import LatticeProb.LQG.Metric.LFPP.DistOn
public import LatticeProb.LQG.Metric.Perc.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Complex.Isometry
public import LatticeProb.LQG.Metric.Perc.DualityMain
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import LatticeProb.LQG.Metric.Papers.DDDF.FieldMax
public import LatticeProb.LQG.Metric.Field.ZeroBoundaryExt
public import LatticeProb.LQG.Metric.Gaussian.SupTailField
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import LatticeProb.LQG.Metric.Gaussian.ConcentrationVector
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import LatticeProb.LQG.Metric.LFPP.PathOps
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence.GaussianSeries
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSampleKolmogorov
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
public import LatticeProb.LQG.Metric.Field.GreenSquare2
public import LatticeProb.LQG.Metric.Papers.DDDF.P29Second
public import LatticeProb.LQG.Metric.Field.HeatKernelSquareTheta
public import LatticeProb.LQG.Metric.Field.KilledHeatBound
public import LatticeProb.LQG.Metric.Field.HeatMollifyCont
public import Mathlib.Analysis.SpecialFunctions.Exp
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegKolm
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import LatticeProb.LQG.Metric.Field.KilledHeatLaw
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import LatticeProb.LQG.Metric.Metric.WeylBasic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import LatticeProb.LQG.Metric.Field.HeatKernelSquareGreen6
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_1RadialMain
public import Mathlib.MeasureTheory.Integral.Indicator
public import LatticeProb.LQG.Metric.Papers.DFGPS.Nodes
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Finset.Basic
public import LatticeProb.LQG.Metric.Field.CircleAvgAffine
public import LatticeProb.LQG.Metric.Metric.InternalOps
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.CondDistrib
public import LatticeProb.LQG.Metric.Papers.DFGPS.T1_5Centre
public import LatticeProb.LQG.Metric.Field.CircleAvgKolm
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Martingale.Convergence
public import LatticeProb.LQG.Metric.Field.KilledHeat
public import LatticeProb.LQG.Metric.Papers.CONF.S3L35B8
public import LatticeProb.LQG.Metric.Papers.CONF.S3D112N3

@[expose] public section

/-!
# GFF with boundary data

* `ofFunOn U f : FieldOn U`: the distribution `φ ↦ ∫ φ f` on `U` (mathlib `Distribution.ofFun`;
  junk `0` when `f` is not locally integrable on `U`), the `U`-version of LQGMetric's `ofCont`.
* `IsGFFBoundary U 𝔥 X P`: `X` is a GFF on `U` with (random) harmonic boundary data `𝔥`, i.e.
  `X|_U − 𝔥` is a zero-boundary GFF on `U` in the sense of `LQGMetric.IsZeroBoundaryGFF`
  (Sheffield, *Gaussian free fields for mathematicians*, math/0312099 §2; IG1 §1 / §3.2).
* `exists_isGFFBoundary`: existence for deterministic harmonic data `𝔥` on an open set `U`
  missing some circle, when the zero extension of `𝔥` is locally integrable on `ℂ`
  (e.g. bounded `𝔥`, `exists_isGFFBoundary_of_bounded`). Construction: LQGMetric's whole-plane
  GFF `h` (`GFFExist.exists_wholePlaneGFF`), normalized on the circle, Markov decomposition
  `LQGMetric.CONF.markov_harmPart_dec` (LM Lemma 2.1 transported) gives the zero-boundary part
  `h − G`; add the extension by zero of `𝔥`.

* `NonPolarCompl U`: planar Brownian motion started at any
  point of `U` exits `U` almost surely (the harmonically nontrivial boundary condition of IG4). `IsGFFBoundary U` is only meaningful under this hypothesis (see its
  docstring).

The expression `restrictTo U (X − ofFunOn U 𝔥)` does not typecheck (`ofFunOn U 𝔥` lives on `U`); we use `restrictTo U X − ofFunOn U 𝔥`. Since a
`Field` is a distribution on all of `ℂ`, a field with boundary data `𝔥` exists only when `𝔥` (on `U`)
is the restriction of a distribution on `ℂ`; our existence theorem assumes local integrability
of the zero extension.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace Metric
open scoped Distributions

namespace MatedCRTHarmonic.MoTPort

open LQGMetric

/-- the distribution `φ ↦ ∫ φ f` on the open set `U` (junk `0` if `f` is not locally integrable
on `U`) -/
def ofFunOn (U : Opens ℂ) (f : ℂ → ℝ) : FieldOn U := Distribution.ofFun U f volume ⊤

/-- the distribution on `ℂ` of a function (junk `0` if not locally integrable) -/
def ofFunC (f : ℂ → ℝ) : Field := Distribution.ofFun ⊤ f volume ⊤

variable {Ω : Type*} [MeasurableSpace Ω]

namespace GFFBdry
lemma ofFunOn_apply {U : Opens ℂ} {f : ℂ → ℝ} (hf : LocallyIntegrableOn f U volume)
    (φ : TestOn U) : ofFunOn U f φ = ∫ x, φ x * f x := by
  rw [ofFunOn, Distribution.ofFun_apply hf]; rfl

/-- restriction of `ofFunC g` to `U` is `ofFunOn U g` -/
lemma restrictTo_ofFunC (U : Opens ℂ) {g : ℂ → ℝ} (hg : LocallyIntegrable g volume) :
    restrictTo U (ofFunC g) = ofFunOn U g := by
  ext φ
  rw [ofFunOn_apply (hg.locallyIntegrableOn _)]
  show ofFunC g (TestFunction.monoCLM ℝ φ) = _
  rw [ofFunC, Distribution.ofFun_apply (hg.locallyIntegrableOn _)]
  simp only [TestFunction.monoCLM_apply, le_refl, le_top, and_self, ite_true, smul_eq_mul]

lemma restrictTo_add (U : Opens ℂ) (a b : Field) :
    restrictTo U (a + b) = restrictTo U a + restrictTo U b := rfl


end GFFBdry

open GFFBdry

end MatedCRTHarmonic.MoTPort
