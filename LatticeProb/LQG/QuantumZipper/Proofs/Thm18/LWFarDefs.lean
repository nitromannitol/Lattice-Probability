/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module QuantumZipper.Proofs.Thm18.LWFarDefs at commit fdb5cad; only the module paths of local imports are changed; deprecated names are replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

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
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WeldingUniqueness
public import LatticeProb.LQG.QuantumZipper.GFF.Kernels
public import Mathlib.MeasureTheory.Integral.Prod
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.FrozenLocalDynkin
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Dynkin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.OptionalStopping
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Increments
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Oscillation
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
public import LatticeProb.LQG.QuantumZipper.Statements.Thm11
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm12.CharFun
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.ZeroRegularization
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleMeanValue
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import LatticeProb.LQG.QuantumZipper.Proofs.Analysis.Pushforward
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Path
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeDistortion
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMMoments
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Normed
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CarLengthArea
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.SmoothingConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodSample
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.TietzeExtension
public import LatticeProb.LQG.QuantumZipper.Blueprint.ComplexAnalysis
public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import LatticeProb.LQG.QuantumZipper.Field.CoordsFull
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSample
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.CameronMartin
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.BoundaryExistence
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
public import LatticeProb.LQG.QuantumZipper.LQG.Local
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.VagueUniqueOn
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LocalRule
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LogSingularity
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
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.HoloLog
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.RMTStep3
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraExt
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdryFold
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdrySurj
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm14.FromThm13
public import Mathlib.Analysis.Complex.PhragmenLindelof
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
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegHarm
public import Mathlib.Logic.Equiv.List
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.MixedLocal
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscMarkov
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Probability.Kernel.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AtomlessUncond
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.GermZeroOne
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.ZoomRadialFinal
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
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.StrongMarkov

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 1.8, node LW-FAR: the statement plan for a far-apart two-point estimate

Task LW-FAR-PLAN (plan: `handoff/LW-FAR.md`). The consumer `g4UpTraceNullStmt_of_twoPointFar_q`
(`LWFarQChain.lean`) needs `SLETwoPointFarUnit κ q` for SOME `q > 1` (`0 < κ < 4`). This file fixes
the exact statements of the intermediate nodes of the route chosen in the plan (target exponent
`q = 3/2 − κ/8`); it contains definitions only (no proofs, no hypotheses are assumed anywhere).

Notation (`W` a driver, `t ≥ 0`, `x ∈ H_t = H \ K_t`), following G. Lawler, B. Werness,
*Multi-point Green's functions for SLE and an estimate of Beffara*, Ann. Probab. 41 (2013),
§2.1–2.2 (`literature/1011.3551.pdf`, pp. 4–10):
* `cMap W t x = g_t(x) − W_t = fwdMap W t x` (LW's `Z_t`), `upsilon W t x = Im g_t(x)/|g_t'(x)|` (LW's `Υ_t`,
  `= exp (fwdLogCR W t x)`), `sinArg W t x = Im Z_t/|Z_t|` (LW's `S_t`);
* `Pocket W t w z ρ`: the closed disk `B̄(w, ρ)` disconnects `z` from `∞` in `H_t` (V. Beffara,
  *The dimension of the SLE curves*, Ann. Probab. 36 (2008), §3.1, the quantity `ρ_t`, p. 12).

Sources of the nodes: Beurling estimate (LW Prop 2.1, p. 5; Lawler, *Conformally Invariant
Processes in the Plane*, Thm 3.69, p. 77; Garnett–Marshall, *Harmonic Measure*, Thm III.9.2);
side bound (LW eq. (2), p. 6; Beffara Lemma 6, p. 13); boundary hitting (LW Prop 2.6, p. 10);
fjord/pocket entry (LW Lemmas 4.3–4.5, pp. 23–25, used as in LW Lemmas 4.11–4.12, pp. 29–30;
Beffara Lemma 8, p. 15); conditional one-point estimate (LW Lemma 2.10, p. 12; Beffara Cor 5,
p. 9). The assembly (pocket-product bound and the dyadic sums) is an own simplification of LW
§4.4 that loses a logarithm, which the consumer can afford (see the plan).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology NNReal ENNReal

namespace QuantumZipper
namespace Thm18Asm
namespace LWFar

/-- **LWF-2. Boundary hitting estimate** (LW Prop 2.6, p. 10, for a disk about a real point;
exponent `8/κ − 1`). -/
def BdryHitStmt (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ x r : ℝ, 0 < r → 2 * r ≤ |x| →
      P {ω | ∃ t : ℝ, 0 ≤ t ∧ ‖sleTrace κ B ω t - x‖ < r} ≤
        ENNReal.ofReal (C * (r / |x|) ^ (8 / κ - 1))

/-- **LWF-4. Beurling estimate for harmonic majorants** (LW Prop 2.1, p. 5; Lawler, CIP,
Thm 3.69; Garnett–Marshall Thm III.9.2 and its corollary), analytic form: a harmonic `h` with
`0 ≤ h ≤ 1` on the component `V` of `D ∩ B(w, ρ)` containing `w`, tending to `0` at the points of
`∂D` inside the disk, where `ℂ \ D` contains a continuum crossing `{d ≤ |x − w| ≤ ρ}`, satisfies
`h(w) ≤ C (d/ρ)^{1/2}`. -/
def BeurlingHarmStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (D K : Set ℂ) (w : ℂ) (d ρ : ℝ) (h : ℂ → ℝ),
    IsOpen D → w ∈ D → 0 < d → d ≤ ρ → IsConnected K → Disjoint K D →
    (K ∩ closedBall w d).Nonempty → (K \ ball w ρ).Nonempty →
    InnerProductSpace.HarmonicOnNhd h (connectedComponentIn (D ∩ ball w ρ) w) →
    (∀ x ∈ connectedComponentIn (D ∩ ball w ρ) w, 0 ≤ h x ∧ h x ≤ 1) →
    (∀ x₀ ∈ frontier D ∩ ball w ρ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ connectedComponentIn (D ∩ ball w ρ) w, dist x x₀ < δ → h x ≤ ε) →
    h w ≤ C * (d / ρ) ^ (1 / 2 : ℝ)

end LWFar
end Thm18Asm
end QuantumZipper
