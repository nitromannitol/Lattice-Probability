/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.MoTPort.Foundations.GFF at commit fdb5cad; only the module paths of local imports are changed, a deprecated import is replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
/- Provenance: ported from an earlier mating-of-trees formalization; only imports and namespace names were changed. -/
import LatticeProb.LQG.MatedCRT.MoTPort.Foundations.Field
import LatticeProb.LQG.Metric.Field.ZeroBoundary
import LatticeProb.LQG.Metric.Field.ExistGFF
import LatticeProb.LQG.Metric.Field.GFFInvariance
import LatticeProb.LQG.Metric.Field.CircleAvgRate
import LatticeProb.LQG.Metric.Blueprint.CONFDefs
import LatticeProb.LQG.Metric.Blueprint.M2Defs
import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoDegree
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import LatticeProb.LQG.Metric.Blueprint.LMResults
import LatticeProb.LQG.Metric.Papers.GM.S1.Dilate
import LatticeProb.LQG.Metric.Papers.GM.S3.DeterministicScale
import LatticeProb.LQG.Metric.Field.ZeroBoundaryAffine
import LatticeProb.LQG.Metric.Field.Measurable
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import LatticeProb.LQG.Metric.Field.MeasurableAvg
import LatticeProb.LQG.Metric.Field.MarkovWeyl3
import LatticeProb.LQG.Metric.Field.MarkovExt
import LatticeProb.LQG.Metric.Field.MarkovNorm
import LatticeProb.LQG.QuantumZipper.Proofs.Analysis.Pushforward
import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.DualNorm
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.Polar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Algebra.QuadraticDiscriminant
import LatticeProb.LQG.Metric.Field.ExistKolm
import LatticeProb.LQG.Metric.Field.ExistRect
import LatticeProb.LQG.Metric.Field.ExistKerId
import LatticeProb.LQG.Metric.Field.ExistSFub2
import LatticeProb.LQG.Dimension.LFPP.SegCombLaw
import LatticeProb.LQG.Metric.Papers.GM.S2.SpatialIndepCirc
import LatticeProb.LQG.Metric.Field.HeatMollifyVar
import LatticeProb.LQG.QuantumZipper.GFF.Defs
import LatticeProb.LQG.QuantumZipper.Common.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LatticeProb.LQG.Metric.Papers.GM.S3.GoodAnnulusMeas
import LatticeProb.LQG.Metric.Papers.GM.S2.ThinAnnulus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Measurability
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Independence.Conditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.CondVar
import Mathlib.Probability.Moments.Variance
import LatticeProb.LQG.Metric.Statement.Metric
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UnitInterval
import LatticeProb.LQG.Metric.Metric.InternalLimitC
import LatticeProb.LQG.Metric.Metric.LengthSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import LatticeProb.LQG.Metric.Papers.GM.S2.TightLaw
import LatticeProb.LQG.Metric.Blueprint.DFGPSEstimates
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import LatticeProb.LQG.Metric.Metric.Geodesic
import LatticeProb.LQG.Metric.Metric.InternalC
import LatticeProb.LQG.Metric.Metric.Internal
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Tietze
import LatticeProb.LQG.QuantumZipper.Proofs.Complex.RMTStep3
import LatticeProb.LQG.QuantumZipper.Proofs.Complex.HoloLog
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Path
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Compactification.OnePoint.Basic
import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsCayley
import LatticeProb.LQG.Metric.Topo.RectMeet
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Instances.AddCircle.Real
import LatticeProb.LQG.Metric.Field.CircleAvgGaussLim
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import LatticeProb.LQG.Metric.Statement.GFF
import LatticeProb.LQG.QuantumZipper.GFF.Kernels
import LatticeProb.LQG.QuantumZipper.Field.Sample
import LatticeProb.LQG.Dimension.LFPP.CouplingAux1
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.MapComap
import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
import LatticeProb.LQG.Dimension.LFPP.CouplingAux2
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import LatticeProb.LQG.Metric.Field.ZeroBoundaryLaw
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import LatticeProb.LQG.Metric.Metric.CurveNatural
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMMoments
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.Floor
import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.OptionalStopping
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import LatticeProb.LQG.Metric.Papers.GM.S4.Regularity
import LatticeProb.LQG.Metric.Statement.LQGMetric
import Mathlib.Analysis.SpecialFunctions.Log.Base
import LatticeProb.LQG.Metric.Papers.DFGPS.L2_3Tail
import LatticeProb.LQG.Metric.Papers.GM.S2.TightA
import LatticeProb.LQG.Metric.Field.CircleAvgProc
import Mathlib.Probability.Moments.Basic
import LatticeProb.LQG.Metric.Blueprint.DFGPSScaling
import LatticeProb.LQG.Metric.Papers.GM.S1.FieldAux
import Mathlib.Algebra.Order.Field.GeomSum
import LatticeProb.LQG.Metric.Metric.SetDist
import LatticeProb.LQG.Dimension.LFPP.RecordsAux1
import LatticeProb.LQG.Metric.Papers.GM.S2.TightBlueprint
import LatticeProb.LQG.Metric.Statement.LFPP
import LatticeProb.LQG.Metric.Field.GFFLaw
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import LatticeProb.LQG.Metric.Papers.DFGPS.L3_2Meas
import LatticeProb.LQG.Metric.Metric.WeylLQG
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import LatticeProb.LQG.Metric.Papers.GM.S2.SpatialIndepZB
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Process.Filtration
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Probability.ConditionalExpectation
import LatticeProb.LQG.Metric.Field.CircleAvgBridge
import LatticeProb.LQG.Metric.Field.CircleAvgCont
import Mathlib.Topology.TietzeExtension
import LatticeProb.LQG.Metric.Papers.GM.S2.Bilip
import LatticeProb.LQG.Metric.Papers.DDDF.S6P21
import LatticeProb.LQG.Metric.Papers.DDDF.LenBasic
import LatticeProb.LQG.Metric.Field.WhiteNoiseCont
import LatticeProb.LQG.Metric.Field.WhiteNoiseKernel
import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.SpecialFunctions.Sqrt
import LatticeProb.LQG.Metric.Gaussian.PittVector
import LatticeProb.LQG.Metric.LFPP.PathPiece
import LatticeProb.LQG.Metric.Field.WhiteNoisePsi
import Mathlib.Analysis.Complex.ExponentialBounds
import LatticeProb.LQG.Metric.Gaussian.FerniqueDZZ
import LatticeProb.LQG.Metric.Papers.DDDF.RSWPath
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Algebra.Group.Pointwise
import LatticeProb.LQG.Metric.Topo.RectCross
import LatticeProb.LQG.Metric.Field.WhiteNoise
import Mathlib.Data.Nat.Log
import Mathlib.Basic.ENNReal.Real
import LatticeProb.LQG.Metric.Papers.DZZ.S2Box
import LatticeProb.LQG.QuantumZipper.Proofs.Probability.KolmN
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Topology.Bases
import LatticeProb.LQG.QuantumZipper.Proofs.Probability.GermZeroOne
import Mathlib.Probability.HasLaw
import LatticeProb.LQG.Metric.LFPP.PathConcat
import LatticeProb.LQG.Dimension.LFPP.TreeInequalityAux
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.PSeries
import LatticeProb.LQG.Metric.LFPP.DistOn
import LatticeProb.LQG.Metric.Perc.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Complex.Isometry
import LatticeProb.LQG.Metric.Perc.DualityMain
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import LatticeProb.LQG.Metric.Papers.DDDF.FieldMax
import LatticeProb.LQG.Metric.Field.ZeroBoundaryExt
import LatticeProb.LQG.Metric.Gaussian.SupTailField
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import LatticeProb.LQG.Metric.Gaussian.ConcentrationVector
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.MeasureTheory.Integral.ExpDecay
import LatticeProb.LQG.Metric.LFPP.PathOps
import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence.GaussianSeries
import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSampleKolmogorov
import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
import LatticeProb.LQG.Metric.Field.GreenSquare2
import LatticeProb.LQG.Metric.Papers.DDDF.P29Second
import LatticeProb.LQG.Metric.Field.HeatKernelSquareTheta
import LatticeProb.LQG.Metric.Field.KilledHeatBound
import LatticeProb.LQG.Metric.Field.HeatMollifyCont
import Mathlib.Analysis.SpecialFunctions.Exp
import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegKolm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import LatticeProb.LQG.Metric.Field.KilledHeatLaw
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import LatticeProb.LQG.Metric.Metric.WeylBasic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import LatticeProb.LQG.Metric.Field.HeatKernelSquareGreen6
import LatticeProb.LQG.Metric.Papers.DFGPS.L2_1RadialMain
import Mathlib.MeasureTheory.Integral.Indicator
import LatticeProb.LQG.Metric.Papers.DFGPS.Nodes
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Basic
import LatticeProb.LQG.Metric.Field.CircleAvgAffine
import LatticeProb.LQG.Metric.Metric.InternalOps
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.CondDistrib
import LatticeProb.LQG.Metric.Papers.DFGPS.T1_5Centre
import LatticeProb.LQG.Metric.Field.CircleAvgKolm
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import LatticeProb.LQG.Metric.Field.KilledHeat
import LatticeProb.LQG.Metric.Papers.CONF.S3L35B8
import LatticeProb.LQG.Metric.Papers.CONF.S3D112N3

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
