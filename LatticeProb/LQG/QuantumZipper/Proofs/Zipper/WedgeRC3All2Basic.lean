/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module QuantumZipper.Proofs.Zipper.WedgeRC3All2Basic at commit fdb5cad; only the module paths of local imports are changed, a deprecated import is replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeShiftHit
public import LatticeProb.LQG.QuantumZipper.Common.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import LatticeProb.LQG.QuantumZipper.SLE.Defs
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
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.SmoothingConvergence
public import LatticeProb.LQG.QuantumZipper.Field.CoordsFull
public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Path
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodSample
public import Mathlib.Basic.ENNReal.Basic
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
public import LatticeProb.LQG.QuantumZipper.LQG.Local
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.VagueUniqueOn
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LocalRule
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LogSingularity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.Calculus.MeanValue
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsets
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.GermZeroOne
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeCanonical4
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasurable
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.ZoomRadialFinal
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodMeasurableReg
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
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
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasND
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeTranslation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceVague
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence
public import LatticeProb.LQG.QuantumZipper.LQG.WedgeProcess
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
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
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm14.FromThm13
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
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
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Pi.Bounds
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AtomlessUncond
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegHarm
public import Mathlib.Logic.Equiv.List
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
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
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeAddConstLat
public import LatticeProb.LQG.QuantumZipper.Proofs.Wire5
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSample
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WeldingUniqueness
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.CameronMartin
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.FrozenLocalDynkin
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Dynkin
public import LatticeProb.LQG.QuantumZipper.Proofs.NonVacuity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FiniteArea
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoSep
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CarLengthArea
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraExt
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdryFold
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdrySurj
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeDistortion
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeCovering
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoJaniszewski
public import LatticeProb.LQG.QuantumZipper.Blueprint.ComplexAnalysis
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.MixedLocal
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscMarkov

@[expose] public section

/-!
# WEDGE-RC3ALL2 (1): circle smoothing of radial profiles with a logarithmic singularity

Deterministic input for `F1.WedgeRC3AllStmt` on folded circles through `0`.

Let `g : ℝ → ℝ` be measurable, continuous on `(0, ∞)`, with `|g t| ≤ C (1 − log t)` on `(0, 1]`,
and `p = g ∘ ‖·‖` (`rp g`). Then

* `continuous_smoothFun_rp`: the circle average `c ↦ ∫ p d fc(c, r)` is continuous on all of `ℂ`
  (also at centres `c` with `‖c‖ = r`, where the circle passes through the singularity);
* `tendsto_integral_smoothFun_rp`: for every folded circle `fc(w, ρ)` (also through `0`),
  `∫∫ p d fc(u, 2^{-k}) d fc(w, ρ)(u) → ∫ p d fc(w, ρ)`.

Route (**own elementary argument**, AGENT_GUIDE cost rule; no source was searched for beyond the
repository, the statement being a routine truncation estimate). Truncate `p` at modulus `δ = s²`
(`rpT g δ = g (max ‖·‖ δ)`, continuous on `ℂ`); the error is bounded pointwise by
`8C (log max(s, ‖v‖) − log ‖v‖)` (`abs_rp_sub_rpT_le`). The only external input is the classical
circle mean of the logarithm `∫ log ‖v‖ d fc(c, r) = log max(r, ‖c‖)`
(`CoordReg.integral_log_norm_foldedCircle`, the mean value property of `log |·|`), which makes the
smoothed error bound `smoothFun (Ls s) c r − log max(r, ‖c‖)` continuous in `(c, r)` and gives,
by dominated convergence, that it tends to `0` as `s → 0` (`tendsto_integral_Ls_sub`). An
abstract ε/3 argument (`tendsto_of_approx`) concludes.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace QuantumZipper
namespace F1
namespace RC3Two

/-! ## 0. An abstract approximation lemma -/

/-! ## 1. Radial profiles, truncations and the logarithmic error bound -/

/-- The radial profile `g ∘ ‖·‖`. -/
def rp (g : ℝ → ℝ) : ℂ → ℝ := fun z => g ‖z‖

variable {g : ℝ → ℝ} {C : ℝ}

theorem nonneg_of_bd (hbd : ∀ t, 0 < t → t ≤ 1 → |g t| ≤ C * (1 - Real.log t)) : 0 ≤ C := by
  have := hbd 1 one_pos le_rfl
  rw [Real.log_one, sub_zero, mul_one] at this
  exact (abs_nonneg _).trans this

/-! ## 2. Continuity of the circle average of the profile -/

/-! ## 3. Vanishing circle smoothing on a folded circle -/

end RC3Two
end F1
end QuantumZipper
