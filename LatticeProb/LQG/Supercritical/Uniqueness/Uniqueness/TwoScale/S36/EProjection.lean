/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.Uniqueness.TwoScale.S36.EProjection at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.TwoScale.Consolidated.RationalAround
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.IsLFPPExponent
public import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI2
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.PathInfimum.PathInf
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LatticeProb.LQG.Supercritical.Uniqueness.NV1Evidence
public import LatticeProb.LQG.Metric.Field.CircleAvgBridge
public import LatticeProb.LQG.Metric.Field.CircleAvgCont
public import LatticeProb.LQG.Metric.Field.CircleAvgPairing
public import LatticeProb.LQG.Metric.LFPP.WeylField
public import LatticeProb.LQG.Metric.Meas.UM
public import LatticeProb.LQG.Metric.Field.StandardBorelRange
public import LatticeProb.LQG.Metric.Field.CameronMartin
public import LatticeProb.LQG.Metric.Metric.CurveNatural

@[expose] public section




 















set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace SupercriticalLQGUniqueness.Uniqueness.TwoScale.S36

open LQGMetric (DistC)

 

 
theorem measurable_aroundDist_fixed (A : EuclideanAnnulus) :
    Measurable fun D : LSCMetric => aroundDist D A := by
  have h1 : Measurable fun D : LSCMetric =>
      ((D, (A.center, A.innerRadius, A.outerRadius)) : LSCMetric × (ℂ × ℝ × ℝ)) :=
    measurable_id.prodMk measurable_const
  have h2 := TwoScale.Consolidated.measurable_aroundRat.comp h1
  have heq : (fun D : LSCMetric => aroundDist D A) =
      TwoScale.Consolidated.aroundRat ∘ fun D : LSCMetric =>
        ((D, (A.center, A.innerRadius, A.outerRadius)) : LSCMetric × (ℂ × ℝ × ℝ)) := by
    funext D
    exact TwoScale.Consolidated.aroundDist_eq_aroundRat D A
  rw [heq]
  exact h2

 
end SupercriticalLQGUniqueness.Uniqueness.TwoScale.S36
