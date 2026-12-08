/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.MesoModel.MesoInterfaces at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import Mathlib
public import LatticeProb.LQG.MatedCRT.Frozen.IsCellCoupling
public import LatticeProb.LQG.MatedCRT.Frozen.LFMultigraph
public import LatticeProb.LQG.MatedCRT.Frozen.Adj
public import LatticeProb.LQG.MatedCRT.Frozen.CellularEmbedding
public import LatticeProb.LQG.MatedCRT.CellFamily.Interfaces
public import LatticeProb.LQG.Metric.Statement.Field
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import LatticeProb.LQG.MatedCRT.CellFamily.ProducersCellCoupling
public import Mathlib.Topology.Connected.LocallyPathConnected
public import LatticeProb.LQG.Metric.Topo.Disconnect
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoDegree
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Tietze
public import LatticeProb.LQG.Metric.Topo.RectMeet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic.Positivity.Finset
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.RMTStep3
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.HoloLog
public import LatticeProb.LQG.QuantumZipper.Common.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Analysis.Pushforward
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsUnivalent
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Path
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.BasicsCayley
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Tauto
public import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTPath2
public import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTLrCoord
public import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTSideCond
public import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTGraph
public import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTEdge
public import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTIsLocallyFinite
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeBasic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import LatticeProb.LQG.QuantumZipper.SLE.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import LatticeProb.LQG.QuantumZipper.Field.Sample
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import LatticeProb.LQG.QuantumZipper.Proofs.Zipper.UnzipInvariance
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMMoments
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Floor
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.OptionalStopping
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import LatticeProb.LQG.QuantumZipper.GFF.Kernels
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Increments
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Normed
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Oscillation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm12.CharFun
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.Williams.PathLaw
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
public import LatticeProb.LQG.MatedCRT.Frozen.IsCorrelatedBM2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoJaniszewski
public import LatticeProb.LQG.Metric.Complex.JordanMapCurve
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeDistortion
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.FrozenLocalDynkin
public import LatticeProb.LQG.QuantumZipper.Proofs.ItoLite.Dynkin
public import LatticeProb.LQG.MatedCRT.CellFamily.ProducersGrid

@[expose] public section

/-!
# Inputs for mesoscopic cell-model estimates

The probabilistic inputs are stated at the unit-cell coupling and dyadic-mesh level.
The event form of joint scaling below is the scale-transfer consequence of the equality in law of `(h_b, η^b)` with
`(h, η)` and the resulting cell-configuration identity.

The mesh families carry the **multigraph** identification
(`CellFamily.MultigraphCoupledRandomFamily`), the scaled-grid estimate inputs are bad-event (outer-measure)
bounds with no measurability fields, and the unit-mesh output is `UnitMesoscopicOutput`
(no Borel premise).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRTHarmonic.MesoModel

/-- A cell-model sample space, together with its unit-mesh cell embedding and the mesh-indexed
embeddings used in the scaled-grid estimate. The sample space may be restricted to the full-measure event
on which all these geometric objects are defined. Its unit coupling is still the frozen
`IsCellCoupling` definition. The mesh family is a
`CellFamily.MultigraphCoupledRandomFamily`: almost surely each mesh graph *is* the mated-CRT multigraph
(`coupled.meshGraph_eq`), so its walk laws, degrees
and looplessness are those of `MatedCRT.graph`. -/
structure MatedCRTUnitMesoModel (γ : ℝ) where
  coupled : CellFamily.MultigraphCoupledRandomFamily γ
  standardBorel : StandardBorelSpace coupled.family.Ω
  unitLocallyFinite : ∀ ω, MatedCRT.IsLocallyFinite 1 (coupled.bm ω)
  unitEmbedding : ∀ ω,
    CellularEmbedding (MatedCRT.graph 1 (coupled.bm ω) (unitLocallyFinite ω)) 0
  unitEmbedding_cell : ∀ ω, (unitEmbedding ω).cell = coupled.cell ω
  radius : coupled.family.Ω → ℕ → ℝ
  radius_pos : ∀ ω k, 0 < radius ω k
  ρ : ℝ
  hρ : ρ ∈ Set.Ioo 0 1
  q : ℝ
  hq : 0 < q ∧ q < 2 / (2 + γ) ^ 2
  hγ : γ ∈ Set.Ioo 0 2

end MatedCRTHarmonic.MesoModel
