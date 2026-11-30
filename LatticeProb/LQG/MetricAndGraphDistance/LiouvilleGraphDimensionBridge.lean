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

/-- A radius-scale exponent gives half that exponent at dyadic mass scales. -/
theorem tendsto_liouvilleGraphExponent_of_lgdRatio {μ : Measure ℂ} {z w : ℂ} {χ : ℝ}
    (hlim : Tendsto (fun δ : ℝ => Real.log (LQGMetric.lgdDZZ μ δ z w).toNat /
      Real.log δ⁻¹) (𝓝[>] 0) (𝓝 χ)) :
    Tendsto (liouvilleGraphExponent μ z w) atTop (𝓝 (χ / 2)) := by
  have hd (n : ℕ) : 0 < dyadicScale n := pow_pos (by norm_num) n
  have hdy : Tendsto (fun n : ℕ => dyadicScale n) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hδ : Tendsto (fun n : ℕ => Real.sqrt (dyadicScale n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hdy,
      Eventually.of_forall fun n => Real.sqrt_pos.2 (hd n)⟩
  have hlog (n : ℕ) : Real.log (Real.sqrt (dyadicScale n))⁻¹ =
      (n : ℝ) * Real.log 2 / 2 := by
    rw [Real.log_inv, Real.log_sqrt (hd n).le, dyadicScale, Real.log_pow, Real.log_inv]
    ring
  convert (hlim.comp hδ).div_const 2 using 1
  funext n
  simp only [liouvilleGraphExponent, Function.comp_apply]
  rw [← liouvilleGraphDistance_sq_eq_lgdDZZ μ (Real.sqrt (dyadicScale n)) z w,
    Real.sq_sqrt (hd n).le, hlog, div_div,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- A positive radius-scale exponent yields the mass-scale dimension, including
finiteness of the dyadic distances. -/
theorem isLiouvilleGraphDimension_of_lgdRatio {μ : Measure ℂ} {z w : ℂ} {χ : ℝ}
    (hχ : 0 < χ)
    (hlim : Tendsto (fun δ : ℝ => Real.log (LQGMetric.lgdDZZ μ δ z w).toNat /
      Real.log δ⁻¹) (𝓝[>] 0) (𝓝 χ)) :
    IsLiouvilleGraphDimension μ z w (2 / χ) := by
  have hexp := tendsto_liouvilleGraphExponent_of_lgdRatio hlim
  refine ⟨div_pos (by norm_num) hχ, ?_, ?_⟩
  · have hpos : ∀ᶠ n : ℕ in atTop, 0 < liouvilleGraphExponent μ z w n :=
      hexp.eventually (Ioi_mem_nhds (half_pos hχ))
    filter_upwards [hpos] with n hn htop
    have hz : liouvilleGraphExponent μ z w n = 0 := by
      simp [liouvilleGraphExponent, htop]
    linarith
  · have heq : (1 : ℝ) / (2 / χ) = χ / 2 := by
      field_simp
    simpa only [heq] using hexp

end LatticeProb.LQG
