import LatticeProb.LQG.MetricAndGraphDistance.LiouvilleGraphDimensionBridge

/-!
# The whole-plane Liouville graph dimension

The mass-scale dimension follows from the radius-scale exponent for the
whole-plane LQG measure.
-/

open MeasureTheory Filter Topology

namespace LatticeProb.LQG

/-- The whole-plane graph-dimension statement follows from the radius-scale
exponent between `0` and `1`. -/
theorem wholePlaneLQGGraphDimension_of_lgdRatio
    (h : ∀ (γ : ℝ), 0 < γ → γ < 2 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (μ : Ω → Measure ℂ),
        LatticeProb.Gauss.IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ 0 hcirc μ →
        ∀ᵐ ω ∂P, Tendsto (fun δ : ℝ =>
          Real.log (LQGMetric.lgdDZZ (μ ω) δ 0 1).toNat / Real.log δ⁻¹)
            (𝓝[>] 0) (𝓝 (LQGMetric.chiDZZ γ))) :
    WholePlaneLQGGraphDimension := by
  intro γ hγ hγ2
  have hex := exists_isLGDExponent hγ hγ2
  have hχ : 0 < LQGMetric.chiDZZ γ := by
    unfold LQGMetric.chiDZZ
    rw [dite_eq_left hex]
    exact hex.choose_spec.1
  refine ⟨LQGMetric.dGamma γ, ?_, ?_⟩
  · exact div_pos (by norm_num) hχ
  · intro Ω _ P _ hC hcirc μ hG hμ
    filter_upwards [h γ hγ hγ2 Ω P hC hcirc μ hG hμ] with ω hω
    exact isLiouvilleGraphDimension_of_lgdRatio hχ hω

end LatticeProb.LQG
