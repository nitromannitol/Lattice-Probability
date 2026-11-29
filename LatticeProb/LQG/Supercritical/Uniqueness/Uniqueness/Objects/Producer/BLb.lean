/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.Uniqueness.Objects.Producer.BLb at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Objects.CorrectedEvent.EventPredicate
import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI2
import LatticeProb.LQG.Metric.Topo.RectMeet
import LatticeProb.LQG.Metric.Topo.Shortcut
import LatticeProb.LQG.Metric.Topo.CrosscutRadial
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import LatticeProb.LQG.Metric.Metric.InternalOps
import LatticeProb.LQG.Metric.Metric.Geodesic
import LatticeProb.LQG.Metric.Topo.Disconnect
import Mathlib.Order.Interval.Set.Union
import LatticeProb.LQG.Metric.Metric.CurveLength
import LatticeProb.LQG.Metric.Metric.Internal
import LatticeProb.LQG.Metric.Metric.WeylConcat
import LatticeProb.LQG.Metric.Metric.CurveNatural
import LatticeProb.LQG.Metric.Topo.RectCross
import LatticeProb.LQG.Metric.Field.CameronMartin
import LatticeProb.LQG.Metric.Blueprint.M2Defs
import LatticeProb.LQG.Metric.Papers.GM.S6.GeodSelN
import LatticeProb.LQG.Metric.Field.CircleAvgGauss
import LatticeProb.LQG.Metric.Field.MeasurableAvg
import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.IsLFPPExponent
import LatticeProb.LQG.Supercritical.Uniqueness.NV1Evidence
import LatticeProb.LQG.Metric.Metric.WeylScaling
import LatticeProb.LQG.Metric.Field.CircleAvgLaw
import LatticeProb.LQG.Metric.Field.Measurable
import LatticeProb.LQG.Metric.Papers.GM.S1.Subseq
import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.WeylScale
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.Barrier.Barrier
import LatticeProb.LQG.Metric.Field.CircleAvgProc
import LatticeProb.LQG.Metric.Field.CircleAvgRate
import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI
import Mathlib




 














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
