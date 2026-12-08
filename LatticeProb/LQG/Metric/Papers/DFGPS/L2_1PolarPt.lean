/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module LQGMetric.Papers.DFGPS.L2_1PolarPt at commit fdb5cad; only the module paths of local imports are changed, a Mathlib import is replaced or added. -/
module

public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_1PolarSwap
public import LatticeProb.LQG.Metric.LFPP.DistOn
public import LatticeProb.LQG.Metric.Field.MeasurableAvg
public import LatticeProb.LQG.Metric.Field.HeatMollifyVar
public import LatticeProb.LQG.Metric.Field.HeatMollifyCont
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Exp
public import LatticeProb.LQG.Metric.Field.Measurable
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegKolm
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
# DFGPS Lemma 2.1: the polar formula at a fixed `(ε, z)`

DFGPS (arXiv:1905.00380, `lqg-metric-estimates-final.tex`) T:715–722: "The functions
`w ↦ ψ_ε(z−w)` and `w ↦ p_{ε²/2}(z,w)` are each radially symmetric about `z` … Using the circle
average process we may therefore write in polar coordinates
`g*_ε(z) = (2/ε²) ∫_0^∞ r g_r(z) e^{−r²/ε²} dr`, `ĝ*_ε(z) = (2/ε²) ∫_0^{ε^{1/2}} r g_r(z) ψ_ε(r) e^{−r²/ε²} dr`."

* `Lem2_1RadialPairing` (open node): for a test function `φ` radial about `z`, a.s.
  `⟨g, φ⟩ = ∫_0^∞ 2π r φ(z + r) g_r(z) dr` (polar coordinates with the circle averages).
* `lem2_1PolarPoint_of : Lem2_1RadialPairing → Lem2_1PolarPoint`: apply it to the radial test
  functions `p_s(z,·)ρ_n(· − z) − ψ_ε(z − ·)p_s(z,·)`, swap the cutoffs
  (`ae_tendsto_heatTrunc_sub_radTrunc`) and let `n → ∞` by dominated convergence (Lemma 2.2 bound).
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace LQGMetric.DFGPS

open LFPP

/-- **Pairing with a radial test function** (DFGPS T:715–717): for a whole-plane GFF `g`, a jointly
continuous version `H` of its circle-average process, and a test function `φ` radial about `z`,
a.s. `⟨g, φ⟩ = ∫_0^∞ 2π r φ(z + r) H(r, z) dr`. Open node. -/
def Lem2_1RadialPairing.{u} : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → DistC) (H : ℝ → ℂ → Ω → ℝ),
    IsWholePlaneGFF g P → IsCircleAvgVersion g P H →
    ∀ (z : ℂ) (φ : TestC), (∀ w : ℂ, φ w = φ (z + ((‖w - z‖ : ℝ) : ℂ))) →
    ∀ᵐ ω ∂P, g ω φ = ∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * φ (z + (r : ℂ)) * H r z ω

lemma heatKernel_radial (s : ℝ) (z w : ℂ) :
    heatKernel s z w = heatKernel s z (z + ((‖w - z‖ : ℝ) : ℂ)) := by
  unfold heatKernel
  rw [show z - (z + ((‖w - z‖ : ℝ) : ℂ)) = -((‖w - z‖ : ℝ) : ℂ) by ring, norm_neg,
    Complex.norm_real, norm_norm, norm_sub_rev]

lemma heatKernel_add_real (s : ℝ) (z : ℂ) (r : ℝ) :
    heatKernel s z (z + r) = (2 * Real.pi * s)⁻¹ * Real.exp (-r ^ 2 / (2 * s)) := by
  unfold heatKernel
  rw [show z - (z + (r : ℂ)) = -(r : ℂ) by ring, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

lemma locBump_neg_real {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    locBump ε hε (-(r : ℂ)) = locBump ε hε (r : ℂ) := by
  rw [locBump_radial ε hε (-(r : ℂ)), locBump_radial ε hε (r : ℂ), norm_neg]

/-- the radial test function `p_s(z,·)ρ_n(· − z) − ψ_ε(z − ·)p_s(z,·)` -/
def polarTest (ε : ℝ) (hε : 0 < ε) (z : ℂ) (n : ℕ) : TestC :=
  radTrunc (ε ^ 2 / 2) z n - locTest ε hε z

lemma polarTest_apply (ε : ℝ) (hε : 0 < ε) (z : ℂ) (n : ℕ) (w : ℂ) :
    polarTest ε hε z n w = heatKernel (ε ^ 2 / 2) z w * radCut n (w - z) -
      locBump ε hε (z - w) * heatKernel (ε ^ 2 / 2) z w := rfl

lemma polarTest_radial (ε : ℝ) (hε : 0 < ε) (z : ℂ) (n : ℕ) (w : ℂ) :
    polarTest ε hε z n w = polarTest ε hε z n (z + ((‖w - z‖ : ℝ) : ℂ)) := by
  rw [polarTest_apply, polarTest_apply, ← heatKernel_radial, add_sub_cancel_left,
    show z - (z + ((‖w - z‖ : ℝ) : ℂ)) = -((‖w - z‖ : ℝ) : ℂ) by ring, locBump_neg_real,
    radCut_radial n (w - z), locBump_radial ε hε (z - w), norm_sub_rev]

lemma polarTest_add_real (ε : ℝ) (hε : 0 < ε) (z : ℂ) (n : ℕ) (r : ℝ) :
    2 * Real.pi * r * polarTest ε hε z n (z + r) =
      2 / ε ^ 2 * (r * (radCut n (r : ℂ) - locBump ε hε (r : ℂ)) *
        Real.exp (-r ^ 2 / ε ^ 2)) := by
  rw [polarTest_apply, add_sub_cancel_left, show z - (z + (r : ℂ)) = -(r : ℂ) by ring,
    locBump_neg_real, heatKernel_add_real]
  have hε0 : ε ≠ 0 := by
    intro h0; simp [h0] at hε
  have hpi := Real.pi_pos.ne'
  rw [show 2 * (ε ^ 2 / 2) = ε ^ 2 by ring]
  field_simp

/-- **The polar formula at a fixed `(ε, z)`** from the radial pairing formula. -/
theorem lem2_1PolarPoint_of.{u} (HR : Lem2_1RadialPairing.{u}) : Lem2_1PolarPoint.{u} := by
  intro Ω _ P g H hg hH ε hε z
  set s := ε ^ 2 / 2
  have hs : 0 < s := by positivity
  obtain ⟨A, hA, hAb⟩ := lem2_2 hg hH (‖z‖ + 1)
  have hz : z ∈ ball (0 : ℂ) (‖z‖ + 1) := by rw [mem_ball_zero_iff]; linarith
  have hPt : ∀ᵐ ω ∂P, ∀ n : ℕ, g ω (polarTest ε hε z n) =
      ∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * polarTest ε hε z n (z + (r : ℂ)) * H r z ω :=
    ae_all_iff.2 fun n => HR P g H hg hH z _ (polarTest_radial ε hε z n)
  filter_upwards [hg.ae_tendsto_heatMollify ε hε.ne' z, ae_tendsto_heatTrunc_sub_radTrunc hg hs z,
    hPt, hAb (1 / 2) (by norm_num)] with ω h1 h2 h3 h4
  obtain ⟨C, hC⟩ := h4
  set f : ℝ → ℝ := fun r => 2 / ε ^ 2 * (r * H r z ω * (1 - locBump ε hε (r : ℂ)) *
    Real.exp (-r ^ 2 / ε ^ 2))
  -- dominated convergence for the polar integrals
  have hDCT : Tendsto (fun n : ℕ => g ω (polarTest ε hε z n)) atTop
      (𝓝 (∫ r in Ioi 0, f r)) := by
    simp only [h3]
    have hHc : ContinuousOn (fun r => H r z ω) (Ioi 0) :=
      (hH.cont ω).comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨hr, mem_univ _⟩
    refine tendsto_integral_of_dominated_convergence (fun r => 2 / ε ^ 2 * (|C| *
      ((A + r ^ 2 + r) * Real.exp (-(1 / ε ^ 2) * r ^ 2)))) (fun n => ?_)
      (((integrableOn_gaussW A (by positivity)).const_mul _).const_mul _) (fun n => ?_) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((continuousOn_const.mul continuousOn_id).mul
        ((polarTest ε hε z n).continuous.comp (continuous_const.add
          Complex.continuous_ofReal)).continuousOn).mul hHc
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
      have hr : 0 < r := hr
      rw [polarTest_add_real]
      have hI := radCut_mem_Icc n (r : ℂ)
      have hd : |radCut n (r : ℂ) - locBump ε hε (r : ℂ)| ≤ 1 := by
        have := locBump_nonneg ε hε (r : ℂ); have := locBump_le_one ε hε (r : ℂ)
        rw [abs_le]; constructor <;> linarith [hI.1, hI.2]
      have hFb : |H r z ω| ≤ |C| * (A / r + r + 1) := by
        have hm := max_log_le hA.le hr
        have hm1 : (1 : ℝ) ≤ max (max (A * Real.log (1 / r))
            (Real.log r ^ (1 / 2 + 1 / 2 : ℝ))) 1 := le_max_right _ _
        calc |H r z ω| ≤ C * max (max (A * Real.log (1 / r))
              (Real.log r ^ (1 / 2 + 1 / 2 : ℝ))) 1 := hC r hr z hz
          _ ≤ |C| * max (max (A * Real.log (1 / r))
              (Real.log r ^ (1 / 2 + 1 / 2 : ℝ))) 1 :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
          _ ≤ |C| * (A / r + r + 1) := mul_le_mul_of_nonneg_left hm (abs_nonneg C)
      have he : Real.exp (-r ^ 2 / ε ^ 2) = Real.exp (-(1 / ε ^ 2) * r ^ 2) := by
        congr 1; ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 / ε ^ 2), abs_of_pos hr,
        abs_of_pos (Real.exp_pos _), he]
      set E := Real.exp (-(1 / ε ^ 2) * r ^ 2)
      calc 2 / ε ^ 2 * (r * |radCut n (r : ℂ) - locBump ε hε (r : ℂ)| * E) * |H r z ω|
          = 2 / ε ^ 2 * (r * |radCut n (r : ℂ) - locBump ε hε (r : ℂ)| * E * |H r z ω|) := by
            ring
        _ ≤ 2 / ε ^ 2 * (r * 1 * E * (|C| * (A / r + r + 1))) := by gcongr
        _ = 2 / ε ^ 2 * (|C| * ((A + r ^ 2 + r) * E)) := by
            field_simp
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
      have hrn : r ≤ (n : ℝ) + 1 := by
        have := (Nat.le_ceil r).trans (Nat.cast_le.2 hn); linarith
      have hr0 : (0 : ℝ) < r := hr
      rw [polarTest_add_real, radCut_eq_one n (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hrn)]
      simp only [f]; ring
  -- assemble
  have hsum : Tendsto (fun n : ℕ => (g ω (heatTrunc s z n) - g ω (radTrunc s z n)) +
      g ω (polarTest ε hε z n)) atTop (𝓝 (0 + ∫ r in Ioi 0, f r)) := h2.add hDCT
  have hlim : Tendsto (fun n : ℕ => g ω (heatTrunc s z n) - locMollify ε hε (g ω) z) atTop
      (𝓝 (heatMollify ε (g ω) z - locMollify ε hε (g ω) z)) := h1.sub_const _
  have e : (fun n : ℕ => (g ω (heatTrunc s z n) - g ω (radTrunc s z n)) +
      g ω (polarTest ε hε z n)) = fun n : ℕ => g ω (heatTrunc s z n) -
        locMollify ε hε (g ω) z := by
    funext n
    simp only [polarTest, map_sub, locMollify]
    ring
  rw [e, zero_add] at hsum
  rw [tendsto_nhds_unique hlim hsum, integral_const_mul]

end LQGMetric.DFGPS
