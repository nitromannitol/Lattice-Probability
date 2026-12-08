/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module QuantumZipper.Proofs.Thm18.R18T6Defs at commit fdb5cad; only the module paths of local imports are changed, a deprecated import is replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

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
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSample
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
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WeldingUniqueness
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.CameronMartin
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
public import Mathlib.Probability.Distributions.Gaussian.Real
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
public import LatticeProb.LQG.QuantumZipper.Proofs.NonVacuity
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsets
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Basic.Real.Pointwise
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMLLN
public import LatticeProb.LQG.QuantumZipper.LQG.WedgeProcess
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FiniteArea
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaOffsets
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsetsModulus
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Connected.LocallyPathConnected
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsCayley
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoSep
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CarLengthArea
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.HoloLog
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.RMTStep3
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraExt
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdryFold
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdrySurj
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm14.FromThm13
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeDistortion
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.FrozenLocalDynkin
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Dynkin
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.OptionalStopping
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Increments
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Normed
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Oscillation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeCovering
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.Williams.PathLaw
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoJaniszewski
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Topology.Semicontinuity.Basic
public import LatticeProb.LQG.QuantumZipper.Blueprint.ComplexAnalysis
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegHarm
public import Mathlib.Logic.Equiv.List
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.MixedLocal
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscMarkov
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AtomlessUncond
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.GermZeroOne
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.ZoomRadialFinal
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.StrongMarkov
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Prime.Int
public import LatticeProb.LQG.QuantumZipper.Proofs.Analysis.Pushforward
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Complex.Exponential
public import LatticeProb.LQG.QuantumZipper.Statements.Thm11
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.ZeroRegularization
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdry
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscTV
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.StrongLaw
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSampleKolmogorov
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsUnivalent
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeBasic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaLogSing
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.KolmN
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.G3Core
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.SetAlgebra
public import LatticeProb.LQG.QuantumZipper.Proofs.Section5.Prop16MeasArea
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux1
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeShiftHit
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeAddConstLat
public import LatticeProb.LQG.QuantumZipper.Proofs.Wire5
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceTRL
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.G1FMKolm5
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.F2WedgeCoupleFree
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HarmonicPart
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KernelBasic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsMontel
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsHurwitz
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FractionalMoments
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeRC3All2Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.UnifSWGaussRatio
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence.GaussianSeries
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.DualNorm
public import Mathlib.Analysis.Convex.Topology
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.GreenLower1
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.MixedM7D2
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.KernelForm
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.DualExistence
public import Mathlib.Probability.Moments.Covariance
public import LatticeProb.LQG.QuantumZipper.Proofs.Section5.Prop16DomCoupleKolm
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeLawRef
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence.AdmissibleAux
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.D3PlusN2FirstModeKolm
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.G3SchemeCI
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.TwoRadiusTilt
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Independence.Integration
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.G4CMeasLusin
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.Williams.MarkovHit
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.SWCoreN2Main
public import Mathlib.Order.Filter.AtTopBot.Finset
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.FibreGaussMaxMain
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.UnitInterval
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWFarDefs
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWFarSideCross
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWBeurlingMain
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.JordanChord
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoDegree
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Floor
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.Polar
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux2
public import Mathlib.Analysis.Complex.Order
public import LatticeProb.LQG.Dimension.Gaussian.Basic
public import LatticeProb.LQG.Dimension.Gaussian.ChainingBox
public import LatticeProb.LQG.Dimension.Gaussian.Concentration
public import LatticeProb.LQG.Dimension.Gaussian.SudakovFernique
public import LatticeProb.LQG.Dimension.Blueprint.Draft.LFPPPlan
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Harmonic.Analytic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# R18 T6 (R18-AREAREAD), part 1: the area read from the masked data

Sheffield, arXiv:1012.4797, p. 17: "both `h` and `η` are determined by the pair" of surfaces cut
out by `η`; in particular the quantum area of the pieces is a function of the field **off the
curve** (the curve carries no area, p. 48). Here:

* `readOffField d`: the field sample read from masked data `d` (`E6.FullData`), using only the
  circle coordinates that stay off the curve `curveSel d.2` (a measurable function of `d`,
  `measurable_readOffField`);
* `areaOfData γ d`: the local quantum area of `readOffField d` on `ℍ ∖ curve` (`qAreaMeasureOn`,
  A17: a vague limit tested only on functions supported in `ℍ ∖ curve`; it is concentrated on
  `ℍ ∖ curve`, i.e. extended by `0` on the curve);
* `areaOfData_offData`: for a configuration whose field has a global area limit `μ` on `ℍ`,
  `areaOfData γ (offData x) = μ|_{ℍ ∖ curve}`; with zero area of the curve it is `μ`
  (`areaOfData_offData_eq`).

The locality step is the circle-agreement rule of the local area measure
(`Prop16Asm.qAreaMeasureOn_eq_of_circAgree`) plus uniqueness of local vague limits. Own elementary
bookkeeping (no published proof is needed: this is the measurability/locality content of
"determined by the pair").
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace QuantumZipper
namespace R18

open Thm18Asm CoordsFull

/-! ## Measurability of the read field -/

/-! ## The read field agrees with the field off the curve -/

/-! ## Identification with the true area -/

theorem isVagueLimitOn_restrict_R18 {U U' : Set ℂ} (hU' : IsOpen U') (hUU : U' ⊆ U)
    {νs : ℕ → Measure ℂ} {μ : Measure ℂ} (h : IsVagueLimitOn U νs μ) :
    IsVagueLimitOn U' νs (μ.restrict U') := by
  obtain ⟨h0, hK, ht⟩ := h
  refine ⟨by rw [Measure.restrict_apply' hU'.measurableSet]; simp, fun K hKc hKU =>
    (Measure.restrict_apply_le _ _).trans_lt (hK K hKc (hKU.trans hUU)), fun f hf hfc hfU => ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h' => ht (hfU h')]
  exact ht f hf hfc (hfU.trans hUU)

end R18
end QuantumZipper
