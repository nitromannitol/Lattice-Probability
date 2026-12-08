/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Lim.FiniteLFPP at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.Disconnects
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import LatticeProb.LQG.Metric.Blueprint.M2Defs
public import LatticeProb.LQG.Metric.Metric.InternalC
public import LatticeProb.LQG.Metric.Metric.InternalLimitC
public import Mathlib.Analysis.SpecificLimits.Basic
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.LSCFun
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.Normed.Module.Connected
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17CoreC
public import Mathlib.Topology.Metrizable.Basic
public import LatticeProb.LQG.Metric.Field.StandardBorelRange
public import LatticeProb.LQG.Metric.Field.RandomDistVersion
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17Core3B
public import LatticeProb.LQG.Metric.Papers.GM.S3.GoodAnnulusMeas4a
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.LaneCAroundWitness
public import LatticeProb.LQG.Metric.Papers.GM.S3.AttainedP36Conf
public import LatticeProb.LQG.Metric.Field.StandardBorelMetric
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.LaneCLFPPMetricMeas
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.PfeAxioms.HeatVersionMeasurable
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.LscTop.LFPP

@[expose] public section

 

set_option autoImplicit false
noncomputable section

open MeasureTheory
open LQGMetric LQGMetric.LFPP
open scoped ENNReal

namespace SupercriticalLQGUniqueness.B2.DG20Lim

 
def normalizedContLFPP (ξ : ℝ) (a : Set.Ioi (0 : ℝ))
    (φ : C(ℂ, ℝ)) : ContMetric :=
  (lfppContMetric ξ φ φ.continuous).smulPos (a : ℝ)⁻¹
    (inv_pos.mpr a.property)

end SupercriticalLQGUniqueness.B2.DG20Lim
