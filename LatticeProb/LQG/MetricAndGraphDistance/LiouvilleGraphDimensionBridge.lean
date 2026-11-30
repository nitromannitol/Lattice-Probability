import LatticeProb.LQG.MetricAndGraphDistance.LiouvilleGraph
import LatticeProb.LQG.Metric.Dimension.LGDScale
import LatticeProb.LQG.MetricAndGraphDistance.LGDExponentExists

/-!
# Liouville graph distance at dyadic mass scales

The graph distance defined by arbitrary-centred ball covers agrees with the
Ding–Zeitouni–Zhang graph distance after squaring the scale. This relates the
mass-scale exponent of Ding–Gwynne to the radius-scale exponent.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatticeProb.LQG

/-- The two graph distances use the same ball covers when the mass cutoff is
`δ²`. -/
theorem liouvilleGraphDistance_sq_eq_lgdDZZ (μ : Measure ℂ) (δ : ℝ) (z w : ℂ) :
    liouvilleGraphDistance μ (δ ^ 2) z w = LQGMetric.lgdDZZ μ δ z w := by
  rw [LQGMetric.lgdDZZ_eq_lgdFree]
  apply le_antisymm
  · unfold LQGMetric.lgdFree
    refine le_iInf fun n => le_iInf fun h => ?_
    obtain ⟨c, ρ, P, hm, hc⟩ := h
    apply sInf_le
    refine ⟨n, rfl, ?_⟩
    exact ⟨fun i => (c i, ρ i), hm, P, hc⟩
  · unfold liouvilleGraphDistance
    refine le_sInf fun x hx => ?_
    obtain ⟨n, rfl, balls, hm, P, hc⟩ := hx
    unfold LQGMetric.lgdFree
    exact iInf_le_of_le n (iInf_le _ ⟨fun i => (balls i).1, fun i => (balls i).2, P, hm, hc⟩)

end LatticeProb.LQG
