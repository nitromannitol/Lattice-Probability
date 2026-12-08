/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module LQGMetric.Metric.InternalLimitC at commit fdb5cad; only the module paths of local imports are changed. -/
module

public import LatticeProb.LQG.Metric.Metric.InternalLimit
public import LatticeProb.LQG.Metric.Metric.InternalC
public import LatticeProb.LQG.Metric.Metric.LengthLimit
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.Order.Compact
public import LatticeProb.LQG.Metric.Metric.InternalOps
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import LatticeProb.LQG.Metric.Metric.LengthSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# DFGPS Lemma 2.11: limits of internal metrics (`lem-internal-conv`)

**DFGPS Lemma 2.11** (Dubédat–Falconet–Gwynne–Pfeffer–Sun, *Weak LQG metrics and Liouville first
passage percolation*,
arXiv:1905.00380, `lqg-metric-estimates-final.tex`:971–988). Let `V ⊂ ℂ` be open, `Dⁿ` continuous
length metrics on `ℂ` converging locally uniformly to a continuous metric `D`, and suppose
`Dⁿ(·,·;V̄)` converges (pointwise suffices) to a metric `D̃` on `V̄` inducing the Euclidean
topology. Then `D(·,·;V) = D̃(·,·;V)` (`ContMetric.internal_eq_of_tendsto_internal_closure`).

Proof, following DFGPS tex:980–988: for `u, v` near a point `z ∈ V`, the `Dⁿ`-distance from `u`
to `v` is smaller than the `Dⁿ`-distance from `u` to a small circle around `z`, uniformly for
large `n`; since `Dⁿ` is a length metric, `Dⁿ(u, v) = Dⁿ(u, v; V̄)`
(`ContMetric.eventually_internal_closure_eq`). Passing to the limit, `D = D̃` near every point
of `V`, so the identity `V → V` is a local isometry and preserves internal metrics
(`internalEDist_eq_of_isLocalIsometryOn`). Deviation from DFGPS: the hypotheses are weaker (the
lemma uses neither that `D`, `D̃` are length metrics nor uniform convergence of `Dⁿ(·,·;V̄)`);
DFGPS apply the lemma (tex:1013) to a `D` not yet known to be a length metric, which this version
covers. `U = ℂ` (the only case used, tex:1013, 1018).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Metric
open scoped ENNReal

namespace LQGMetric

open MetricGeometry

/-- The identity `MetricFunSpace d hd → X`. -/
def metricFunSpaceVal {X : Type*} (d : X × X → ℝ) (hd : IsMetricFun d) :
    MetricFunSpace d hd → X := id

namespace ContMetric

theorem edist_pt (D : ContMetric) (z w : ℂ) :
    edist (D.pt z) (D.pt w) = ENNReal.ofReal (D.1 (z, w)) := edist_dist _ _

theorem nonneg (D : ContMetric) (z w : ℂ) : 0 ≤ D.1 (z, w) :=
  (dist_nonneg : 0 ≤ dist (D.pt z) (D.pt w))

end ContMetric

end LQGMetric
