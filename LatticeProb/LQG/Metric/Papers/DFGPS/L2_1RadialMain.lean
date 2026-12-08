/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module LQGMetric.Papers.DFGPS.L2_1RadialMain at commit fdb5cad; only the module paths of local imports are changed, deprecated names are replaced, and a Mathlib import is replaced or added. -/
module

public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_1RadialMeas
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_1PolarPt
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_1PolarJoint
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_1Polar
public import LatticeProb.LQG.Metric.Field.HeatMollifyVar
public import LatticeProb.LQG.Metric.Field.HeatMollifyCont
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Exp
public import LatticeProb.LQG.Metric.Field.Measurable
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegKolm
public import LatticeProb.LQG.Metric.LFPP.DistOn
public import LatticeProb.LQG.Metric.Field.MeasurableAvg
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.KolmN
public import LatticeProb.LQG.Metric.Statement.Metric
public import LatticeProb.LQG.Metric.Metric.WeylBasic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import LatticeProb.LQG.Metric.Metric.InternalC
public import LatticeProb.LQG.Metric.Statement.GFF
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_3Tail
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.MetricSpace.Thickening
public import LatticeProb.LQG.QuantumZipper.Common.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleMeanValue
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.SmoothingConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSampleKolmogorov
public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.BoundaryExistence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodSample
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.Measurability
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceAS
public import Mathlib.Logic.Equiv.List
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaOffsets
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LocalRule
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm12.CharFun
public import LatticeProb.LQG.QuantumZipper.Field.CoordsFull
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.LinearAlgebra.Complex.Determinant
public import LatticeProb.LQG.QuantumZipper.Field.Sample
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsets
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Basic.Real.Pointwise
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FractionalMoments
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaLogSing
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasurable
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeCanonical4
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeTranslation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodMeasurableReg
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceVague
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence
public import LatticeProb.LQG.QuantumZipper.LQG.WedgeProcess
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LogSingularity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsetsModulus
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMLLN
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegSwap
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LatticeProb.LQG.QuantumZipper.SLE.Defs
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Path
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.UnzipInvariance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import LatticeProb.LQG.QuantumZipper.GFF.Kernels
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMMoments
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Instances.Real.Lemmas
public import LatticeProb.LQG.QuantumZipper.LQG.Local
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.VagueUniqueOn
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.Topology.PartitionOfUnity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasND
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
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import LatticeProb.LQG.QuantumZipper.Statements.Thm11
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.ZeroRegularization
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.PSeries
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegHarm
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Data.Rat.Cast.Order
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.GermZeroOne
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.ZoomRadialFinal
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.StrongMarkov
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Pi.Bounds
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AtomlessUncond
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.Polar
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.DualNorm
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux1
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Probability.Kernel.WithDensity
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux2
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.SetAlgebra
public import LatticeProb.LQG.Dimension.Gaussian.Basic
public import LatticeProb.LQG.Dimension.Gaussian.ChainingBox
public import LatticeProb.LQG.Dimension.Gaussian.Concentration
public import LatticeProb.LQG.Dimension.Gaussian.SudakovFernique
public import LatticeProb.LQG.Dimension.Blueprint.Draft.LFPPPlan

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# DFGPS Lemma 2.1: the radial pairing formula, and Lemma 2.1 unconditionally

DFGPS (arXiv:1905.00380, `lqg-metric-estimates-final.tex`) T:715–717: for a test function `φ`
radial about `z`, a.s. `⟨g, φ⟩ = ∫_0^∞ 2π r φ(z + r) g_r(z) dr` ("using the circle average
process we may therefore write in polar coordinates").

Proof (`lem2_1RadialPairing`): for every `ω`,
`∫_0^∞ 2π r φ(z + r) ⟨g, σ_{z,r} * ψ_n⟩ dr → ⟨g, φ⟩` (`tendsto_polar_circBump`, deterministic);
and `E ∫_0^∞ 2π r |φ(z + r)| |⟨g, σ_{z,r} * ψ_n⟩ − H(r, z)| dr ≤ K t^n (1 − t)⁻¹`
(Tonelli, `lintegral_enorm_circBump_sub_circleAvg_le`), summable in `n`, so a.s. the polar
integrals of the mollified circle averages converge to `∫_0^∞ 2π r φ(z + r) H(r, z) dr`.

Consequences: `lem2_1PolarPoint`, `lem2_1GffApprox`, and `lem2_1_uncond` (DFGPS Lemma 2.1 for
`IsGFFPlusBddCont h P` and bounded `U`, without open hypotheses).
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace LQGMetric.DFGPS

open CircleAvg LFPP

lemma continuous_pair_circBump (T : DistC) (n : ℕ) (z : ℂ) :
    Continuous fun r : ℝ => T (circBump n z r) := by
  have : (fun r => T (circBump n z r)) = Real.circleAverage (fun x => T (bumpTest n x)) z :=
    funext fun r => (circleAverage_pairing _ n z r).symm
  rw [this]
  exact Real.Continuous.circleAverage (T.continuous.comp (continuous_bumpTest n))

/-- **The radial pairing formula** (DFGPS T:715–717). -/
theorem lem2_1RadialPairing.{u} : Lem2_1RadialPairing.{u} := by
  intro Ω _ P g H hg hH z φ hrad
  have := hg.gaussian.isProbabilityMeasure
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hν
  set w : ℝ → ℝ := fun r => 2 * π * r * φ (z + (r : ℂ)) with hwdef
  have hwc : Continuous w := by
    simp only [hwdef]
    exact (continuous_const.mul continuous_id).mul
      (φ.continuous.comp (continuous_const.add Complex.continuous_ofReal))
  obtain ⟨R, hR0⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall z
  have hwR : ∀ r : ℝ, R < |r| → w r = 0 := by
    intro r hr
    simp only [hwdef]
    have h0 : φ (z + (r : ℂ)) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have := hR0 h
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs] at this
      linarith
    rw [h0, mul_zero]
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set t : ℝ≥0∞ := ENNReal.ofReal (√(2⁻¹ : ℝ))
  have ht1 : t < 1 := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
    rw [Real.sqrt_lt' one_pos]; norm_num
  have hinv : (1 - t)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt ht1).ne'
  set X : ℕ → ℝ → Ω → ℝ := fun n r ω => g ω (circBump n z r)
  set F : ℕ → Ω × ℝ → ℝ≥0∞ := fun n p => ‖w p.2 * (X n p.2 p.1 - H p.2 z p.1)‖ₑ
  have hHm := aemeasurable_circleAvgVersion hg.measurable hH z
  have hFm : ∀ n, AEMeasurable (F n) (P.prod ν) := fun n =>
    (((hwc.measurable.comp measurable_snd).aemeasurable.mul
      ((measurable_pair_circBump hg.measurable n z).aemeasurable.sub hHm))).enorm
  set Δ : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ r, F n (ω, r) ∂ν
  have hΔm : ∀ n, AEMeasurable (Δ n) P := fun n => (hFm n).lintegral_prod_right'
  -- the constant `K`
  set K : ℝ≥0∞ := ∫⁻ r, ‖w r‖ₑ * ENNReal.ofReal (2 / √r) ∂ν
  have hK : K ≠ ⊤ := by
    set C : ℝ≥0∞ := ENNReal.ofReal (4 * π * √R * M)
    have hle : K ≤ ∫⁻ r, (Iic R).indicator (fun _ => C) r ∂ν := by
      refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
      have hr0 : (0 : ℝ) < r := hr
      by_cases hrR : r ≤ R
      · rw [indicator_of_mem (show r ∈ Iic R from hrR), ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : 0 < √r := Real.sqrt_pos.2 hr0
        have e : ‖w r‖ * (2 / √r) = 4 * π * √r * ‖φ (z + (r : ℂ))‖ := by
          simp only [hwdef, norm_mul, Real.norm_eq_abs, abs_of_pos hr0,
            abs_of_pos Real.pi_pos, abs_two]
          field_simp
          rw [Real.sq_sqrt hr0.le]
          ring
        rw [e]
        have h1 : √r ≤ √R := Real.sqrt_le_sqrt hrR
        have h2 := hM (z + (r : ℂ))
        have hM0 : 0 ≤ M := (norm_nonneg _).trans h2
        gcongr
      · rw [hwR r (by rw [abs_of_pos hr0]; linarith), enorm_zero, zero_mul]
        exact zero_le
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_indicator_const measurableSet_Iic, hν, Measure.restrict_apply measurableSet_Iic]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (measure_Icc_lt_top
      (a := (0 : ℝ)) (b := R)).ne (measure_mono fun r hr => ⟨le_of_lt hr.2, hr.1⟩))
  -- the `L¹` bound
  have hEΔ : ∀ n, ∫⁻ ω, Δ n ω ∂P ≤ K * (t ^ n * (1 - t)⁻¹) := by
    intro n
    calc ∫⁻ ω, Δ n ω ∂P = ∫⁻ r, ∫⁻ ω, F n (ω, r) ∂P ∂ν :=
          lintegral_lintegral_swap (f := fun ω r => F n (ω, r)) (hFm n)
      _ ≤ ∫⁻ r, ‖w r‖ₑ * ENNReal.ofReal (2 / √r) * (t ^ n * (1 - t)⁻¹) ∂ν := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
          have hr0 : (0 : ℝ) < r := hr
          simp only [F, enorm_mul]
          rw [lintegral_const_mul' _ _ enorm_ne_top, mul_assoc, ← mul_assoc (ENNReal.ofReal _)]
          gcongr
          calc ∫⁻ ω, ‖X n r ω - H r z ω‖ₑ ∂P
              = ∫⁻ ω, ‖g ω (circBump n z r) - circleAvg (g ω) r z‖ₑ ∂P := by
                refine lintegral_congr_ae ?_
                filter_upwards [hH.ae_eq r hr0 z] with ω hω
                simp only [X, hω]
            _ ≤ _ := lintegral_enorm_circBump_sub_circleAvg_le hg z hr0 n
      _ = K * (t ^ n * (1 - t)⁻¹) :=
          lintegral_mul_const' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top
            (ne_top_of_lt ht1)) hinv)
  have hsum : ∫⁻ ω, ∑' n, Δ n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum hΔm]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hEΔ)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hK (ENNReal.mul_ne_top hinv hinv)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hΔm) hsum] with ω hω
  have hΔ0 : Tendsto (fun n => Δ n ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hΔf : ∀ n, Δ n ω < ⊤ := fun n => (ENNReal.le_tsum n).trans_lt hω
  have hHc : ContinuousOn (fun r => H r z ω) (Ioi 0) :=
    (hH.cont ω).comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hr, mem_univ _⟩
  -- the polar integrals converge to the right-hand side
  have hconv : Tendsto (fun n => ∫ r, w r * X n r ω ∂ν) atTop
      (𝓝 (∫ r, w r * H r z ω ∂ν)) := by
    have hI1 : ∀ n, Integrable (fun r => w r * X n r ω) ν := by
      intro n
      have hc : Continuous fun r => w r * X n r ω := hwc.mul (continuous_pair_circBump (g ω) n z)
      refine (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := R))).of_forall_sdiff_eq_zero
        measurableSet_Ioi fun r ⟨hr, hn⟩ => ?_
      have hr0 : (0 : ℝ) < r := hr
      have : R < r := by
        by_contra hle; exact hn ⟨hr0.le, not_lt.1 hle⟩
      simp only [hwR r (by rw [abs_of_pos hr0]; exact this), zero_mul]
    have hI2 : ∀ n, Integrable (fun r => w r * (X n r ω - H r z ω)) ν := by
      intro n
      refine ⟨ContinuousOn.aestronglyMeasurable (hwc.continuousOn.mul
        ((continuous_pair_circBump (g ω) n z).continuousOn.sub hHc)) measurableSet_Ioi, ?_⟩
      exact hΔf n
    have hdiff : ∀ n, (∫ r, w r * X n r ω ∂ν) - ∫ r, w r * H r z ω ∂ν =
        ∫ r, w r * (X n r ω - H r z ω) ∂ν := by
      intro n
      have e : (fun r => w r * H r z ω) =
          fun r => w r * X n r ω - w r * (X n r ω - H r z ω) := funext fun r => by ring
      rw [e, integral_sub (hI1 n) (hI2 n)]
      ring
    refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hΔ0 (fun n => zero_le) fun n => ?_)
    rw [edist_eq_enorm_sub, hdiff n]
    exact enorm_integral_le_lintegral_enorm _
  exact tendsto_nhds_unique (tendsto_polar_circBump (g ω) φ z hrad) hconv

/-- The polar formula at a fixed `(ε, z)`, unconditionally. -/
theorem lem2_1PolarPoint.{u} : Lem2_1PolarPoint.{u} := lem2_1PolarPoint_of lem2_1RadialPairing

/-- **The GFF case of DFGPS Lemma 2.1** (T:711–734), unconditionally. -/
theorem lem2_1GffApprox.{u} : Lem2_1GffApprox.{u} :=
  lem2_1GffApprox_of_polarDiff (lem2_1PolarDiff_of lem2_1PolarPoint lem2_1HeatJoint)

/-- **DFGPS Lemma 2.1** (`lem-localized-approx`, T:688–699), without open hypotheses. -/
theorem lem2_1_uncond.{u} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistC} (hh : IsGFFPlusBddCont h P) {U : Set ℂ}
    (hU : Bornology.IsBounded U) (ξ : ℝ) :
    ∀ᵐ ω ∂P,
      ContinuousOn (fun p : ℝ × ℂ => if hp : 0 < p.1 then locMollify p.1 hp (h ω) p.2 else 0)
        (Ioi 0 ×ˢ univ) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hε : 0 < ε, ∀ z ∈ closure U,
        |heatMollify ε (h ω) z - locMollify ε hε (h ω) z| ≤ δ) ∧
      ∀ c : ℝ, 1 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hε : 0 < ε, ∀ z w : ℂ,
        lfppLocOn ξ ε hε (h ω) U z w ≤ ENNReal.ofReal c * lfppDOn ξ (heatMollify ε (h ω)) U z w ∧
        lfppDOn ξ (heatMollify ε (h ω)) U z w ≤ ENNReal.ofReal c * lfppLocOn ξ ε hε (h ω) U z w :=
  lem2_1 lem2_1GffApprox hh hU ξ

end LQGMetric.DFGPS
