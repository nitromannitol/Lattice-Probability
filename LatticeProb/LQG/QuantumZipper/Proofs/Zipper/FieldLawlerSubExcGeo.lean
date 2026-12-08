/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module QuantumZipper.Proofs.Zipper.FieldLawlerSubExcGeo at commit fdb5cad; only the module paths of local imports are changed, a deprecated import is replaced.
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
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.SmoothingConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodSample
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.TietzeExtension
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegKolm
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm12.CharFun
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Oscillation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.Complex.ExponentialBounds
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMMoments
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSample
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleMeanValue
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import LatticeProb.LQG.QuantumZipper.Field.CoordsFull
public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Probability.Independence.Basic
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
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.Measurability
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceAS
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Complex.RealDeriv
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegSwap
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
public import Mathlib.Topology.Path
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.StrongMarkov
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.GermZeroOne
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsets
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Logic.Equiv.List
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodMeasurableReg
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegHarm
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Dynkin
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.OptionalStopping
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Increments
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AtomlessUncond
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm14.FromThm13
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Convex
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraBdrySurj
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoJaniszewski
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Order.Compact
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsCayley
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CaraExt
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Topology.Semicontinuity.Basic
public import LatticeProb.LQG.QuantumZipper.Blueprint.ComplexAnalysis
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CarLengthArea
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeDistortion
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.FrozenLocalDynkin
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoSep
public import Mathlib.Topology.MetricSpace.Sequences
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeCovering
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.Williams.PathLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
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
public import Mathlib.Analysis.SpecificLimits.Basic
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
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasurable
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasND
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeCanonical4
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeTranslation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceVague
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
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaLogSing
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.SetAlgebra
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.MixedLocal
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscMarkov
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.ZoomRadialFinal
public import LatticeProb.LQG.QuantumZipper.Proofs.Section5.Prop16MeasArea
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux1
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FractionalMoments
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.WedgeRC3All2Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.KolmN
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.UnifSWGaussRatio
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.AbsMax
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWFarDefs
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# FL-EXCLOWER: transport of crosscuts and harmonic measures by the similarity `flSim σ m`

For `σ = ±1`, `m > 0`, the map `flSim σ m : z ↦ (σ Re z + i Im z)/m` is a homeomorphism of `ℂ`
onto itself mapping `ℍ` onto `ℍ` and bounded sets to bounded sets; a harmonic function composed
with its inverse (`w ↦ m w` or `w ↦ −m conj w`) is harmonic. Hence it carries a crosscut `η` to
the crosscut `flSim σ m ∘ η`, the unbounded component `H_η` onto `H_{flSim ∘ η}`, and the harmonic
measure `h` of `η` in `H_η` to the harmonic measure `h ∘ flSim σ m⁻¹` (conformal invariance of
harmonic measure; `flSim` is conformal or anticonformal). Also: reversing the parameter of a
crosscut swaps its endpoints and keeps its point set. Own elementary proofs of these standard
facts (cost rule of AGENT_GUIDE).
-/

noncomputable section

open Filter Set Metric Complex
open scoped Topology ComplexConjugate

namespace QuantumZipper
namespace FieldLawler

open Thm18Asm.LWFar

/-- A harmonic function composed with complex conjugation is harmonic. -/
lemma fl_harmonicAt_conj {g : ℂ → ℝ} {w : ℂ} (hg : InnerProductSpace.HarmonicAt g (conj w)) :
    InnerProductSpace.HarmonicAt (fun u => g (conj u)) w := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (InnerProductSpace.isOpen_setOfPred_harmonicAt (f := g)) _ hg
  obtain ⟨F, hF, hFeq⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := g)
      (z := conj w) (R := r) (fun y hy => hball hy)
  have hmem : ∀ u ∈ ball w r, conj u ∈ ball (conj w) r := fun u hu => by
    rw [mem_ball, dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]; exact hu
  have hG : DifferentiableOn ℂ (conj ∘ F ∘ conj) (ball w r) := by
    intro u hu
    have hd := ((hF _ (hmem u hu)).differentiableAt.hasDerivAt).conj_conj
    rw [Complex.conj_conj] at hd
    exact hd.differentiableAt.differentiableWithinAt
  have hGa : AnalyticAt ℂ (conj ∘ F ∘ conj) w :=
    hG.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp hGa.harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with u hu
  simp only [Function.comp_apply, Complex.conj_re]
  exact hFeq (hmem u hu)

section Transport

variable {σ m : ℝ} (hσ : σ = 1 ∨ σ = -1) (hm : 0 < m)

end Transport

end FieldLawler
end QuantumZipper
