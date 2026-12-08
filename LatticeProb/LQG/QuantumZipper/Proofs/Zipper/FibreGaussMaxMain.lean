/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module QuantumZipper.Proofs.Zipper.FibreGaussMaxMain at commit fdb5cad; only the module paths of local imports are changed; deprecated names are replaced.
   Imports of copied modules that this file does not need are replaced by their own imports.
   Opens of namespaces with no copied declaration are removed (RegCont). -/
module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import LatticeProb.LQG.QuantumZipper.Common.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm14.FromThm13
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LatticeProb.LQG.QuantumZipper.SLE.Defs
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Convex
public import LatticeProb.LQG.QuantumZipper.GFF.Kernels
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdrySurj
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoJaniszewski
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsCayley
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.Path
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraExt
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LatticeProb.LQG.QuantumZipper.Blueprint.ComplexAnalysis
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm12.CharFun
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LatticeProb.LQG.QuantumZipper.Field.Sample
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.UnzipInvariance
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMMoments
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
public import Mathlib.MeasureTheory.Integral.Prod
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSample
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleMeanValue
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.SmoothingConvergence
public import LatticeProb.LQG.QuantumZipper.Field.CoordsFull
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WeldingUniqueness
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodSample
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Probability.Kernel.MeasurableIntegral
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
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.Measurability
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceAS
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Complex.RealDeriv
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegSwap
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegKolm
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Instances.Real.Lemmas
public import LatticeProb.LQG.QuantumZipper.LQG.Local
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.VagueUniqueOn
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LocalRule
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodMeasurableReg
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.FrozenLocalDynkin
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Dynkin
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.OptionalStopping
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Increments
public import Mathlib.Logic.Equiv.List
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegHarm
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LogSingularity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.Topology.PartitionOfUnity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AtomlessUncond
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CarLengthArea
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeDistortion
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Normed
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Oscillation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoSep
public import Mathlib.Topology.MetricSpace.Sequences
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeCovering
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.Williams.PathLaw
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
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
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Pi.Bounds
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.StrongMarkov
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.GermZeroOne
public import Mathlib.MeasureTheory.Function.Floor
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
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSampleKolmogorov
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsets
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Basic.Real.Pointwise
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceVague
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasND
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeCanonical4
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeTranslation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasurable
public import LatticeProb.LQG.QuantumZipper.Proofs.NonVacuity
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMLLN
public import LatticeProb.LQG.QuantumZipper.LQG.WedgeProcess
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FiniteArea
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaOffsets
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsetsModulus
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.HoloLog
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.RMTStep3
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdryFold
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsUnivalent
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeBasic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscTV
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.FibreGaussMaxLaw
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.FibreGaussMaxChain
public import LatticeProb.LQG.Dimension.Gaussian.Concentration

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# FIBRE-GAUSSMAX (3): the finite Gaussian maxima, `FibreGaussMaxStmt κ p` for `p > 0`

For a finite set `F` of tip parameters, add the reference parameter `(0,0)` (whose circle is
`fc(0,1)`, so its coordinate vanishes) and the intermediate parameters `(h.1, g.2)`. The tip
coordinates `X(ν i) - X(fc(0,1))` form a finite centred Gaussian vector, realised as `⟪v i, x⟫`
under a standard Gaussian (`fgmLaw_gram`). Then

* increments: `‖v g - v h‖² ≤ 4 A ‖P g - P h‖^{1/36}` with `A = fgmA κ C` (`fgm_hv`);
* expected maximum (Dudley chaining, Hölder form, `fgmChain_bound`; Adler–Taylor, *Random Fields
  and Geometry*, Thm 1.3.3; Talagrand, *Upper and Lower Bounds for Stochastic Processes*, §2.2):
  `E max ≤ K_ch · 2√A · 2^{1/72}`;
* concentration (Maurey–Pisier form of Borell–TIS, `MaxConc.lintegral_exp_max_le`;
  Pisier 1986, *Probabilistic methods in the geometry of Banach spaces*, Thm 2.2; Adler–Taylor
  Thm 2.1.1): `E e^{t(M - EM)} ≤ e^{π² t² σ²/8}` with `σ² ≤ 4A`;

so `E[(max e^{√κ X(ν i)})^p] ≤ exp(fgmE κ p · (1 + A))` (`fgm_core`), and `A ≤ fgmD κ (1 + C)`
(`fgmA_le`) gives the `K_ε e^{ε C²}` bound for every `ε > 0` (in fact `e^{O(C)}`).
-/

noncomputable section

open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal RealInnerProductSpace Real

namespace QuantumZipper
namespace RegUnif

open CharFun TwoPoint KolmD RegSample LQGDimension

/-- Exponential moment of a finite Gaussian maximum from a bound on its expectation. -/
theorem fgm_gauss_exp_le {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (F : Finset ι) (v : ι → E)
    {t σ B : ℝ} (ht : 0 ≤ t) (hσ : ∀ i ∈ F, ‖v i‖ ≤ σ) (hB : vecExpectedMax F v 0 ≤ B) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * ⨆ i : F, ⟪v i, x⟫ + (0 : ι → ℝ) i)) ∂stdGaussian E ≤
      ENNReal.ofReal (Real.exp (t * B + π ^ 2 / 8 * t ^ 2 * σ ^ 2)) := by
  have h := MaxConc.lintegral_exp_max_le F v 0 hσ t
  set EM := vecExpectedMax F v 0
  have e : ∀ x : E, ENNReal.ofReal (Real.exp (t * ⨆ i : F, ⟪v i, x⟫ + (0 : ι → ℝ) i)) =
      ENNReal.ofReal (Real.exp (t * ((⨆ i : F, ⟪v i, x⟫ + (0 : ι → ℝ) i) - EM))) *
        ENNReal.ofReal (Real.exp (t * EM)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal (Real.exp (π ^ 2 / 8 * t ^ 2 * σ ^ 2)) *
        ENNReal.ofReal (Real.exp (t * EM)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (t * EM + π ^ 2 / 8 * t ^ 2 * σ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))

end RegUnif
end QuantumZipper
