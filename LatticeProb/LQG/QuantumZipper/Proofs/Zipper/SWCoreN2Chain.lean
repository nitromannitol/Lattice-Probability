/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module QuantumZipper.Proofs.Zipper.SWCoreN2Chain at commit fdb5cad; only the module paths of local imports are changed; deprecated names are replaced.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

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
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSample
public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.CameronMartin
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
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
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
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FiniteArea
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaLogSing
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasurable
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeCanonical4
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeTranslation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodMeasurableReg
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceVague
public import LatticeProb.LQG.QuantumZipper.Proofs.NonVacuity
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LogSingularity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsetsModulus
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMLLN
public import LatticeProb.LQG.QuantumZipper.LQG.WedgeProcess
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
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WeldingUniqueness
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegKolm
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.UnzipInvariance
public import Mathlib.Topology.Path
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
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
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Probability.Distributions.Gaussian.Real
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
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsUnivalent
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeBasic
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
public import LatticeProb.LQG.QuantumZipper.Proofs.Analysis.Pushforward
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Prime.Int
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
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Pi.Bounds
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AtomlessUncond
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.MixedLocal
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscMarkov
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Probability.Kernel.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscTV
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.G3Core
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
public import LatticeProb.LQG.QuantumZipper.Proofs.Section5.Prop16MeasArea
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux1
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Probability.Kernel.WithDensity
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.UnifSWGaussRatio

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# SWC-N2 (1): small Gaussian families with a scale-relative modulus are uniformly small a.s.

Task SWC-N (`handoff/SW-CORE.md` §5), the chaining + Borel–Cantelli step of the distortion core,
for families indexed by a bounded countable set `D ⊂ ℝ^d` (sup norm). For each scale
`k` let `Z k θ` (`θ ∈ D`) be a centred Gaussian process with

* `Var (Z k θ) ≤ V · r_k^{β₀}`                              (SW (3.20): pushed vs round),
* `Var (Z k θ − Z k θ') ≤ L² (‖θ − θ'‖ / r_k)^β` for `‖θ − θ'‖ ≤ r_k²`  (the modulus),

`r_k = 2^{-k}`. Then almost surely, for every `η > 0`, eventually in `k`, `|Z k θ| ≤ η` for all
`θ ∈ D` (`swcn2_ae_eventually_small`).

Proof (Sheffield–Wang, arXiv:1605.06171, Lemma 3.5 and the Borel–Cantelli step after (3.23),
p. 16): cover `D` by `≲ 4^{kd}` sup-norm boxes of side `r_k²`; in each box the supremum of
`Z − Z(i₀)` has exponential moments `≤ exp(t m + π²/8 t² σ²)` by Dudley chaining + Borell–TIS
(`RegUnif.swg_exp_sup_le`) with `m ≲ L r_k^{β/2}`, `σ² ≤ L² r_k^β`; the value at the box
representative has Gaussian exponential moments (`RegUnif.swg_lintegral_exp_gauss`). With
`t = r_k^{-β/2}` (resp. `r_k^{-β₀/2}`) and Markov's inequality each box contributes
`≲ exp(−(η/3) 2^{kβ/2})`, which beats the box count `4^{kd}` (`swcn2_summable`); Borel–Cantelli.
Own assembly of cited tools.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Real

namespace QuantumZipper
namespace SWCore

open RegUnif

/-- `A^k e^{−c B^k}` is summable for `B > 1`, `c > 0`. -/
theorem swcn2_summable {A c B : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hB : 1 < B) :
    Summable fun k : ℕ => A ^ k * Real.exp (-(c * B ^ k)) := by
  have hB0 : 0 < B := by linarith
  -- choose `j` with `B^j ≥ 2 (A + 1)`
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * (A + 1)) hB
  have hBj : 0 < B ^ j := pow_pos hB0 j
  set q : ℝ := A / B ^ j with hq
  have hq0 : 0 ≤ q := div_nonneg hA hBj.le
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hBj]; linarith
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left ((j.factorial : ℝ) / c ^ j))
  have hx : 0 ≤ c * B ^ k := by positivity
  have hexp := Real.pow_div_factorial_le_exp (c * B ^ k) hx j
  have hpos : 0 < (c * B ^ k) ^ j := by positivity
  have h1 : Real.exp (-(c * B ^ k)) ≤ (j.factorial : ℝ) / (c * B ^ k) ^ j := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact hexp
  calc A ^ k * Real.exp (-(c * B ^ k)) ≤ A ^ k * ((j.factorial : ℝ) / (c * B ^ k) ^ j) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hA k)
    _ = (j.factorial : ℝ) / c ^ j * q ^ k := by
        rw [hq, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k j]
        field_simp
    _ ≤ _ := le_rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Markov's inequality for an exponential moment bound. -/
theorem swcn2_markov_exp {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {c s : ℝ}
    (hb : ∫⁻ ω, f ω ∂P ≤ ENNReal.ofReal (Real.exp c)) :
    P {ω | ENNReal.ofReal (Real.exp s) ≤ f ω} ≤ ENNReal.ofReal (Real.exp (c - s)) := by
  have hs0 : ENNReal.ofReal (Real.exp s) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos s
  refine (meas_ge_le_lintegral_div hf hs0 ENNReal.ofReal_ne_top).trans ?_
  calc (∫⁻ ω, f ω ∂P) / ENNReal.ofReal (Real.exp s)
      ≤ ENNReal.ofReal (Real.exp c) / ENNReal.ofReal (Real.exp s) := by gcongr
    _ = ENNReal.ofReal (Real.exp (c - s)) := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos s), Real.exp_sub]

/-- **One box**: the supremum over a countable set of a centred Gaussian process relative to a
reference point exceeds `η` with probability `≤ exp(t m + π²/8 t² σ² − t η)`. -/
theorem swcn2_box_tail [IsProbabilityMeasure P] {ι : Type} [Countable ι] {Z : ι → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (hc : ∀ i, ∫ ω, Z i ω ∂P = 0) (hZm : ∀ i, Measurable (Z i)) {d : ℕ} (p : ι → Fin d → ℝ)
    {L a β σ t η : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hσ0 : 0 ≤ σ) (ht : 0 ≤ t)
    (i₀ : ι) (A : Set ι) (hp : ∀ i ∈ A, ∀ j ∈ A, ‖p i - p j‖ ≤ a)
    (hv : ∀ i ∈ A, ∀ j ∈ A, Var[fun ω => Z i ω - Z j ω; P] ≤ L ^ 2 * ‖p i - p j‖ ^ β)
    (hσ : ∀ i ∈ A, Var[fun ω => Z i ω - Z i₀ ω; P] ≤ σ ^ 2) :
    P {ω | ∃ i ∈ A, η ≤ Z i ω - Z i₀ ω} ≤
      ENNReal.ofReal (Real.exp (t * (fgmChainConst d β * L * a ^ (β / 2)) +
        π ^ 2 / 8 * t ^ 2 * σ ^ 2 - t * η)) := by
  have hmeas : AEMeasurable (fun ω => ⨆ i ∈ A, ENNReal.ofReal (Real.exp (t * (Z i ω - Z i₀ ω))))
      P := by
    refine (Measurable.biSup _ (Set.to_countable A) fun i _ => ?_).aemeasurable
    exact (Real.measurable_exp.comp (((hZm i).sub (hZm i₀)).const_mul t)).ennreal_ofReal
  refine (measure_mono fun ω hω => ?_).trans
    (swcn2_markov_exp hmeas (swg_exp_sup_le hZ hc p hβ hβ1 hL hσ0 ht i₀ A hp hv hσ))
  obtain ⟨i, hi, hle⟩ := hω
  show ENNReal.ofReal (Real.exp (t * η)) ≤ _
  refine le_trans ?_ (le_iSup₂_of_le i hi le_rfl)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle ht))

/-- **One point**: a centred Gaussian exceeds `η` with probability `≤ exp(Var t²/2 − t η)`. -/
theorem swcn2_point_tail {U : Ω → ℝ} (hU : HasGaussianLaw U P) (hc : ∫ ω, U ω ∂P = 0)
    (hUm : Measurable U) {t η : ℝ} (ht : 0 ≤ t) :
    P {ω | η ≤ U ω} ≤ ENNReal.ofReal (Real.exp (Var[U; P] * t ^ 2 / 2 - t * η)) := by
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (t * U ω))) P :=
    (Real.measurable_exp.comp (hUm.const_mul t)).ennreal_ofReal.aemeasurable
  refine (measure_mono fun ω hω => ?_).trans
    (swcn2_markov_exp hmeas (swg_lintegral_exp_gauss hU hc t).le)
  show ENNReal.ofReal (Real.exp (t * η)) ≤ _
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω ht))

end SWCore
end QuantumZipper
