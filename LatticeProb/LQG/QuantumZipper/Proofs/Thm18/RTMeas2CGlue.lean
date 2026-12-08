/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module QuantumZipper.Proofs.Thm18.RTMeas2CGlue at commit fdb5cad; only the module paths of local imports are changed, deprecated names are replaced and a deprecated import is replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.R18T6Defs
public import LatticeProb.LQG.QuantumZipper.Common.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Path
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import Mathlib.Basic.ENNReal.Basic
public import LatticeProb.LQG.QuantumZipper.Field.CoordsFull
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import LatticeProb.LQG.QuantumZipper.SLE.Defs
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import LatticeProb.LQG.QuantumZipper.LQG.Local
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodSample
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LocalRule
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import LatticeProb.LQG.QuantumZipper.Field.Sample
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.CauchyIntegral
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.UnzipInvariance
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm12.CharFun
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import LatticeProb.LQG.QuantumZipper.GFF.Kernels
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMMoments
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSampleKolmogorov
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleMeanValue
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.SmoothingConvergence
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.BoundaryExistence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.Measurability
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceAS
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Complex.RealDeriv
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegSwap
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegKolm
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Instances.Real.Lemmas
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.VagueUniqueOn
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LogSingularity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.Topology.PartitionOfUnity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasND
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeCanonical4
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeTranslation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodMeasurableReg
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceVague
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasurable
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence
public import LatticeProb.LQG.QuantumZipper.LQG.WedgeProcess
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsets
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Basic.Real.Pointwise
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMLLN
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FractionalMoments
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaOffsets
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsetsModulus
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Connected.LocallyPathConnected
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsCayley
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import LatticeProb.LQG.QuantumZipper.Proofs.Analysis.Pushforward
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.HoloLog
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.RMTStep3
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoDegree
public import Mathlib.Analysis.Complex.Tietze
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsUnivalent
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm14.FromThm13
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Floor
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.OptionalStopping
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Increments
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Normed
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Oscillation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.Williams.PathLaw
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegHarm
public import Mathlib.Logic.Equiv.List
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.Polar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.DualNorm
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux1
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.MapComap
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux2
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AtomlessUncond
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.GermZeroOne
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.ZoomRadialFinal
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Complex.Exponential
public import LatticeProb.LQG.QuantumZipper.Statements.Thm11
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.ZeroRegularization
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaLogSing
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.StrongMarkov
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.KolmN
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeShiftHit
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeAddConstLat
public import LatticeProb.LQG.QuantumZipper.Proofs.Wire5
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceTRL
public import Mathlib.Analysis.Complex.Order
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsMontel
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsHurwitz
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeRC3All2Basic
public import LatticeProb.LQG.Dimension.Gaussian.Basic
public import LatticeProb.LQG.Dimension.Gaussian.ChainingBox
public import LatticeProb.LQG.Dimension.Gaussian.Concentration
public import LatticeProb.LQG.Dimension.Gaussian.SudakovFernique
public import LatticeProb.LQG.Dimension.Blueprint.Draft.LFPPPlan
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence.GaussianSeries
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Convex.Topology
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.GreenLower1
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.KernelForm
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.DualExistence
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeLawRef
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence.AdmissibleAux
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ConditionalExpectation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.TwoRadiusTilt
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Topology.Sequences
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.Williams.MarkovHit
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.UnitInterval
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.NNRat.Encodable
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSample
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WeldingUniqueness
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.CameronMartin
public import LatticeProb.LQG.QuantumZipper.Proofs.NonVacuity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FiniteArea
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoSep
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CarLengthArea
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraExt
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdryFold
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdrySurj
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeDistortion
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.FrozenLocalDynkin
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Dynkin
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeCovering
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoJaniszewski
public import LatticeProb.LQG.QuantumZipper.Blueprint.ComplexAnalysis
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.MixedLocal
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscMarkov
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscTV
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdry
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.G3Core
public import LatticeProb.LQG.QuantumZipper.Proofs.Section5.Prop16MeasArea
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.G1FMKolm5
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.F2WedgeCoupleFree
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HarmonicPart
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KernelBasic
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.UnifSWGaussRatio
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.MixedM7D2
public import LatticeProb.LQG.QuantumZipper.Proofs.Section5.Prop16DomCoupleKolm
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.D3PlusN2FirstModeKolm
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.G3SchemeCI
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.G4CMeasLusin
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.SWCoreN2Main
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.RTHmpBC
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWBeurlingMain
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWFarDefs
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.FieldLawlerSubExcGeo
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.FieldLawlerSubSepWind
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWFarSideCross
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsReflection
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWExc2Poisson
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoEilenberg
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.JordanChord
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.FibreGaussMaxMain

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RT-MEAS2, part 5: local vague limits on open subsets of `ℍ` from countable window certificates

The planar analogue of `E1.exists_isVagueLimitOnR_of_winW` (E1Glue.lean): rational balls
`B(c_n, r_n)` with `B̄(c_n, 2r_n) ⊆ U` exhaust the open set `U`; vague limits on all of them glue
to a vague limit on `U` (disjointified sum, consistency by uniqueness, partition of unity for test
functions), with finiteness of the approximations only required eventually on compacts. On a
window the limit comes from the Riesz–Markov theorem on `ℍ` (`VagueH.exists_isVagueLimitOn_of_family`)
applied to the approximations weighted by a cut-off `wt n` equal to `1` on the window, with the
countable dense family `GoodMeas.denseFam` (`WinCertC`).

Own elementary bookkeeping, copied from E1Glue.lean.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace QuantumZipper
namespace R18
namespace RTMeas

/-- The `n`-th rational ball: centre and radius. -/
def winPQC (n : ℕ) : (ℚ × ℚ) × ℚ := (Encodable.decode n).getD ((0, 0), 0)
def cC (n : ℕ) : ℂ := ⟨((winPQC n).1.1 : ℝ), ((winPQC n).1.2 : ℝ)⟩
def rC (n : ℕ) : ℝ := ((winPQC n).2 : ℝ)

/-- The window condition: `B̄(c_n, 2r_n) ⊆ U`. -/
def WinOKC (U : Set ℂ) (n : ℕ) : Prop := 0 < rC n ∧ closedBall (cC n) (2 * rC n) ⊆ U

open Classical in
/-- The `n`-th window of `U`. -/
def winC (U : Set ℂ) (n : ℕ) : Set ℂ := if WinOKC U n then ball (cC n) (rC n) else ∅

theorem isOpen_winC (U : Set ℂ) (n : ℕ) : IsOpen (winC U n) := by
  unfold winC; split_ifs
  · exact isOpen_ball
  · exact isOpen_empty

theorem winC_subset (U : Set ℂ) (n : ℕ) : winC U n ⊆ U := by
  unfold winC; split_ifs with h
  · exact ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith [h.1])).trans h.2)
  · exact empty_subset _

theorem iUnion_winC {U : Set ℂ} (hU : IsOpen U) : ⋃ n, winC U n = U := by
  refine subset_antisymm (iUnion_subset (winC_subset U)) fun x hx => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 8 by positivity)
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x.re - r / 2 < x.re by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x.im - r / 2 < x.im by linarith)
  set c : ℂ := ⟨(a : ℝ), (b : ℝ)⟩ with hc
  have hdist : dist x c < r := by
    rw [Complex.dist_eq]
    calc ‖x - c‖ ≤ |(x - c).re| + |(x - c).im| := Complex.norm_le_abs_re_add_abs_im _
      _ < r / 2 + r / 2 := by
          simp only [Complex.sub_re, Complex.sub_im, hc]
          have h1 : |x.re - a| < r / 2 := by rw [abs_lt]; constructor <;> linarith
          have h2 : |x.im - b| < r / 2 := by rw [abs_lt]; constructor <;> linarith
          linarith
      _ = r := by ring
  have hsub : closedBall c (2 * r) ⊆ U := fun y hy => hball (by
    rw [mem_ball]
    calc dist y x ≤ dist y c + dist c x := dist_triangle _ _ _
      _ < 2 * r + r := by rw [dist_comm c x]; linarith [mem_closedBall.1 hy]
      _ < ε := by linarith)
  refine mem_iUnion.2 ⟨Encodable.encode (((a, b), r) : (ℚ × ℚ) × ℚ), ?_⟩
  have e : winPQC (Encodable.encode (((a, b), r) : (ℚ × ℚ) × ℚ)) = ((a, b), r) := by
    simp [winPQC, Encodable.encodek]
  have hok : WinOKC U (Encodable.encode (((a, b), r) : (ℚ × ℚ) × ℚ)) := by
    unfold WinOKC cC rC; rw [e]; exact ⟨hr0', hsub⟩
  unfold winC
  rw [ite_eq_left hok]
  unfold cC rC; rw [e]
  rw [mem_ball]; exact hdist

theorem exists_closedBall_subset_winC {U : Set ℂ} {n : ℕ} {x : ℂ} (hx : x ∈ winC U n) :
    ∃ ε > 0, closedBall x ε ⊆ winC U n := by
  have hO := isOpen_winC U n
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x hx
  exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hb⟩

/-- Disjointified windows. -/
def winDC (U : Set ℂ) (n : ℕ) : Set ℂ := winC U n \ ⋃ m < n, winC U m

theorem measurableSet_winDC (U : Set ℂ) (n : ℕ) : MeasurableSet (winDC U n) :=
  (isOpen_winC U n).measurableSet.diff
    (MeasurableSet.biUnion (to_countable _) fun m _ => (isOpen_winC U m).measurableSet)

theorem pairwise_disjoint_winDC (U : Set ℂ) : Pairwise (Function.onFun Disjoint (winDC U)) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨hxn, hxn'⟩ ⟨hxm, hxm'⟩
  rcases lt_or_gt_of_ne hnm with h | h
  · exact hxm' (mem_biUnion h hxn)
  · exact hxn' (mem_biUnion h hxm)

theorem iUnion_winDC (U : Set ℂ) : ⋃ n, winDC U n = ⋃ n, winC U n := by
  refine subset_antisymm (iUnion_mono fun n => Set.sdiff_subset) fun x hx => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  classical
  let m := Nat.find (⟨n, hn⟩ : ∃ n, x ∈ winC U n)
  refine mem_iUnion.2 ⟨m, Nat.find_spec (⟨n, hn⟩ : ∃ n, x ∈ winC U n), ?_⟩
  simp only [mem_iUnion, not_exists]
  intro k hk hxk
  exact Nat.find_min (⟨n, hn⟩ : ∃ n, x ∈ winC U n) hk hxk

/-- The glued measure. -/
def glueC (U : Set ℂ) (ν : ℕ → Measure ℂ) : Measure ℂ :=
  Measure.sum fun n => (ν n).restrict (winDC U n)

theorem restrict_glueC {U : Set ℂ} (hU : IsOpen U) {μs : ℕ → Measure ℂ} {ν : ℕ → Measure ℂ}
    (hν : ∀ n, IsVagueLimitOn (winC U n) μs (ν n)) (m : ℕ) :
    (glueC U ν).restrict (winC U m) = ν m := by
  have hcons : ∀ n, (ν n).restrict (winC U n ∩ winC U m) =
      (ν m).restrict (winC U n ∩ winC U m) := fun n =>
    isVagueLimitOn_unique ((isOpen_winC U n).inter (isOpen_winC U m))
      (isVagueLimitOn_restrict_R18 ((isOpen_winC U n).inter (isOpen_winC U m))
        inter_subset_left (hν n))
      (isVagueLimitOn_restrict_R18 ((isOpen_winC U n).inter (isOpen_winC U m))
        inter_subset_right (hν m))
  ext A hA
  have hWm := (isOpen_winC U m).measurableSet
  rw [Measure.restrict_apply hA, glueC, Measure.sum_apply _ (hA.inter hWm)]
  have hterm : ∀ n, (ν n).restrict (winDC U n) (A ∩ winC U m) =
      ν m (A ∩ winC U m ∩ winDC U n) := fun n => by
    rw [Measure.restrict_apply (hA.inter hWm)]
    have hsub : A ∩ winC U m ∩ winDC U n ⊆ winC U n ∩ winC U m := fun x hx =>
      ⟨hx.2.1, hx.1.2⟩
    rw [← Measure.restrict_eq_self (ν n) hsub, hcons n, Measure.restrict_eq_self (ν m) hsub]
  simp_rw [hterm]
  rw [← measure_iUnion (fun i j hij => (pairwise_disjoint_winDC U hij).mono inter_subset_right
    inter_subset_right) (fun n => (hA.inter hWm).inter (measurableSet_winDC U n)),
    ← inter_iUnion, iUnion_winDC, iUnion_winC hU,
    inter_eq_left.2 (inter_subset_right.trans (winC_subset U m))]
  have h0 : ν m (winC U m)ᶜ = 0 := (hν m).1
  have hae : ∀ᵐ x ∂ν m, x ∈ winC U m :=
    (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => by simpa using hx
  rw [← Measure.restrict_apply hA, Measure.restrict_eq_self_of_ae_mem hae]

/-- **Gluing** (eventual finiteness on compacts suffices). -/
theorem exists_isVagueLimitOn_of_winC {U : Set ℂ} (hU : IsOpen U) {μs : ℕ → Measure ℂ}
    (hfin : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ k in atTop, μs k K < ⊤)
    (hW : ∀ n, ∃ ν, IsVagueLimitOn (winC U n) μs ν) :
    ∃ ν, IsVagueLimitOn U μs ν := by
  classical
  choose ν hν using hW
  set μ := glueC U ν with hμ
  have hres := restrict_glueC hU hν
  have h0 : μ Uᶜ = 0 := by
    rw [hμ, glueC, Measure.sum_apply _ hU.measurableSet.compl]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    rw [Measure.restrict_apply hU.measurableSet.compl]
    convert measure_empty (μ := ν n)
    exact eq_empty_of_forall_notMem fun x hx =>
      hx.1 (winC_subset U n (Set.sdiff_subset hx.2))
  have hK : ∀ K, IsCompact K → K ⊆ U → μ K < ⊤ := fun K hKc hKU => by
    refine hKc.measure_lt_top_of_nhdsWithin fun x hx => ?_
    rw [← iUnion_winC hU] at hKU
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hKU hx)
    obtain ⟨ε, hε, hsub⟩ := exists_closedBall_subset_winC hn
    refine ⟨ball x ε, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε), ?_⟩
    calc μ (ball x ε) ≤ μ (closedBall x ε) := measure_mono ball_subset_closedBall
      _ = (μ.restrict (winC U n)) (closedBall x ε) := by
          rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_left.2 hsub]
      _ < ⊤ := by rw [hres]; exact (hν n).2.1 _ (isCompact_closedBall x ε) hsub
  refine ⟨μ, h0, hK, fun f hf hfc hfU => ?_⟩
  set K := tsupport f with hKdef
  have hKc : IsCompact K := hfc
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (winC U) (isOpen_winC U)
    (by rw [iUnion_winC hU]; exact hfU)
  set e := s.equivFin
  set S : Fin s.card → Set ℂ := fun i => winC U (e.symm i) with hS
  obtain ⟨g, hgS, hg1, -, hgc⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i => isOpen_winC U (e.symm i)) hKc (t := K) (s := S) (by
      intro x hx
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨e ⟨n, hn⟩, by simp only [hS, Equiv.symm_apply_apply]; exact hxn⟩)
  have hsplit : ∀ t, f t = ∑ i, f t * g i t := fun t => by
    rw [← Finset.mul_sum]
    by_cases ht : t ∈ K
    · have := hg1 ht
      simp only [Finset.sum_apply, Pi.one_apply] at this
      rw [this, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have hfg : ∀ i, Continuous fun t => f t * g i t := fun i => hf.mul (g i).continuous
  have hfgc : ∀ i, HasCompactSupport fun t => f t * g i t := fun i => hfc.mul_right
  have hfgS : ∀ i, tsupport (fun t => f t * g i t) ⊆ S i := fun i =>
    (tsupport_mul_subset_right).trans (hgS i)
  have hzero : ∀ i t, t ∉ K → f t * g i t = 0 := fun i t ht => by
    rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have hint : ∀ᶠ k in atTop, ∫ t, f t ∂μs k = ∑ i, ∫ t, f t * g i t ∂μs k := by
    filter_upwards [hfin K hKc hfU] with k hk
    have hfinK : IsFiniteMeasure ((μs k).restrict K) := isFiniteMeasure_restrict.2 hk.ne
    have hsK : ∀ φ : ℂ → ℝ, (∀ t, t ∉ K → φ t = 0) →
        ∫ t, φ t ∂μs k = ∫ t, φ t ∂(μs k).restrict K :=
      fun φ hφ => (setIntegral_eq_integral_of_forall_compl_eq_zero hφ).symm
    rw [hsK f fun t ht => image_eq_zero_of_notMem_tsupport ht]
    simp_rw [fun i => hsK _ (hzero i)]
    rw [← MeasureTheory.integral_finsetSum _ fun i _ => (hfg i).integrable_of_hasCompactSupport (hfgc i)]
    exact integral_congr_ae (ae_of_all _ fun t => hsplit t)
  have hμK : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 (hK K hKc hfU).ne
  have hlim : ∫ t, f t ∂μ = ∑ i, ∫ t, f t * g i t ∂μ := by
    have hsK : ∀ φ : ℂ → ℝ, (∀ t, t ∉ K → φ t = 0) → ∫ t, φ t ∂μ = ∫ t, φ t ∂μ.restrict K :=
      fun φ hφ => (setIntegral_eq_integral_of_forall_compl_eq_zero hφ).symm
    rw [hsK f fun t ht => image_eq_zero_of_notMem_tsupport ht]
    simp_rw [fun i => hsK _ (hzero i)]
    rw [← MeasureTheory.integral_finsetSum _ fun i _ => (hfg i).integrable_of_hasCompactSupport (hfgc i)]
    exact integral_congr_ae (ae_of_all _ fun t => hsplit t)
  rw [hlim]
  refine (tendsto_congr' hint).2 (tendsto_finsetSum _ fun i _ => ?_)
  have hi := (hν (e.symm i)).2.2 _ (hfg i) (hfgc i) (hfgS i)
  have e1 : ∫ t, f t * g i t ∂μ = ∫ t, f t * g i t ∂ν (e.symm i) := by
    rw [← hres (e.symm i), setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (hfgS i h))]
  rw [e1]; exact hi

end RTMeas
end R18
end QuantumZipper
