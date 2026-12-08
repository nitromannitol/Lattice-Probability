/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.Uniqueness.Objects.Producer.BLb at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Objects.CorrectedEvent.EventPredicate
public import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI2
public import LatticeProb.LQG.Metric.Topo.RectMeet
public import LatticeProb.LQG.Metric.Topo.Shortcut
public import LatticeProb.LQG.Metric.Topo.CrosscutRadial
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import LatticeProb.LQG.Metric.Metric.InternalOps
public import LatticeProb.LQG.Metric.Metric.Geodesic
public import LatticeProb.LQG.Metric.Topo.Disconnect
public import Mathlib.Order.Interval.Set.Union
public import LatticeProb.LQG.Metric.Metric.CurveLength
public import LatticeProb.LQG.Metric.Metric.Internal
public import LatticeProb.LQG.Metric.Metric.WeylConcat
public import LatticeProb.LQG.Metric.Metric.CurveNatural
public import LatticeProb.LQG.Metric.Topo.RectCross
public import LatticeProb.LQG.Metric.Field.CameronMartin
public import LatticeProb.LQG.Metric.Blueprint.M2Defs
public import LatticeProb.LQG.Metric.Papers.GM.S6.GeodSelN
public import LatticeProb.LQG.Metric.Field.CircleAvgGauss
public import LatticeProb.LQG.Metric.Field.MeasurableAvg
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.IsLFPPExponent
public import LatticeProb.LQG.Supercritical.Uniqueness.NV1Evidence
public import LatticeProb.LQG.Metric.Metric.WeylScaling
public import LatticeProb.LQG.Metric.Field.CircleAvgLaw
public import LatticeProb.LQG.Metric.Field.Measurable
public import LatticeProb.LQG.Metric.Papers.GM.S1.Subseq
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.WeylScale
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.Barrier.Barrier
public import LatticeProb.LQG.Metric.Field.CircleAvgProc
public import LatticeProb.LQG.Metric.Field.CircleAvgRate
public import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI
public import Mathlib

@[expose] public section




 














set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SupercriticalLQGUniqueness.Uniqueness.Objects.Producer

 
theorem internal_anti (D : LSCMetric) {Y Z : Set ℂ} (hYZ : Y ⊆ Z) {x y : ℂ} (hx : x ∈ Y)
    (hy : y ∈ Y) :
    D.internal Z (⟨x, hYZ hx⟩, ⟨y, hYZ hy⟩) ≤ D.internal Y (⟨x, hx⟩, ⟨y, hy⟩) := by
  rw [LSCMetric.internal_eq_internalEDist, LSCMetric.internal_eq_internalEDist]
  exact LQGMetric.MetricGeometry.internalEDist_anti (image_mono hYZ) _ _

end SupercriticalLQGUniqueness.Uniqueness.Objects.Producer
