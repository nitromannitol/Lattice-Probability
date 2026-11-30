import LatticeProb.LQG.MetricAndGraphDistance.LGDExponentCircleProfile
import LatticeProb.LQG.MetricAndGraphDistance.LiouvilleGraphDimensionBridge

/-!
# The whole-plane Liouville graph dimension

The mass-scale dimension follows from the radius-scale exponent for the
whole-plane LQG measure.
-/

open MeasureTheory Filter Topology

namespace LatticeProb.LQG

/-- Ding–Gwynne, arXiv:1807.01072v3, Theorem 1.4 and (1.8), for the
dyadic mass-scale graph distance between `0` and `1`. -/
theorem wholePlaneLQGGraphDimension_holds : WholePlaneLQGGraphDimension := by
  intro γ hγ hγ2
  have hex := exists_isLGDExponent hγ hγ2
  have hχ : 0 < LQGMetric.chiDZZ γ := by
    unfold LQGMetric.chiDZZ
    rw [dite_eq_left hex]
    exact hex.choose_spec.1
  refine ⟨LQGMetric.dGamma γ, ?_, ?_⟩
  · exact div_pos (by norm_num) hχ
  · intro Ω _ P _ hC hcirc μ hG hμ
    filter_upwards [ae_tendsto_lgdRatio_zero_one hG hγ hγ2 hμ] with ω hω
    exact isLiouvilleGraphDimension_of_lgdRatio hχ hω

end LatticeProb.LQG
