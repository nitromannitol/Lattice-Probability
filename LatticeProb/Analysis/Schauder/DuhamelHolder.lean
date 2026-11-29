import LatticeProb.Analysis.Schauder.DuhamelPower

/-!
# Hölder increments from heat-average bounds

Split the derivative bound at the square of the spatial separation. The
short-time comparison uses the two pointwise bounds. The long-time
comparison uses the bound on the difference of the derivatives.
-/

namespace LatticeProb.Analysis.Schauder

open Filter Set Topology

noncomputable section

private theorem abs_sub_le_antiderivative {F F' G G' : ℝ → ℝ} {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t)
    (hF : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hG : ∀ r, 0 < r → HasDerivAt G (G' r) r)
    (h : ∀ r ∈ Ioo s t, |F' r| ≤ G' r) :
    |F t - F s| ≤ G t - G s := by
  have hplus : MonotoneOn (fun r => G r + F r) (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
    · intro r hr
      exact ((hG r (hs.trans_le hr.1)).add (hF r (hs.trans_le hr.1))).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro r hr
      exact ((hG r (hs.trans hr.1)).add (hF r (hs.trans hr.1))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      change 0 ≤ deriv (G + F) r
      rw [((hG r (hs.trans hr.1)).add (hF r (hs.trans hr.1))).deriv]
      linarith [(abs_le.mp (h r hr)).1]
  have hminus : MonotoneOn (fun r => G r - F r) (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
    · intro r hr
      exact ((hG r (hs.trans_le hr.1)).sub (hF r (hs.trans_le hr.1))).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro r hr
      exact ((hG r (hs.trans hr.1)).sub (hF r (hs.trans hr.1))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      change 0 ≤ deriv (G - F) r
      rw [((hG r (hs.trans hr.1)).sub (hF r (hs.trans hr.1))).deriv]
      linarith [(abs_le.mp (h r hr)).2]
  have hp := hplus ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hm := hminus ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Comparison with a positive power up to any positive time. -/
theorem abs_sub_limit_le_of_hasDerivAt_le_rpow {F F' : ℝ → ℝ} {a β L τ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ)
    (hF : ∀ t, 0 < t → HasDerivAt F (F' t) t)
    (hbound : ∀ t ∈ Ioo 0 τ, |F' t| ≤ a * t ^ (β - 1))
    (hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    |F τ - L| ≤ a / β * τ ^ β := by
  have hpow : Continuous (fun t : ℝ => t ^ β) := Real.continuous_rpow_const hβ.le
  have hG : Tendsto (fun t : ℝ => a / β * t ^ β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => a / β * t ^ β) := continuous_const.mul hpow
    have h := (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa only [Real.zero_rpow hβ.ne', mul_zero] using h
  have hleft : Tendsto (fun t => |F τ - F t|) (𝓝[>] (0 : ℝ)) (𝓝 |F τ - L|) :=
    (continuous_abs.tendsto _).comp (hlim.const_sub (F τ))
  have hright : Tendsto (fun t => a / β * τ ^ β - a / β * t ^ β)
      (𝓝[>] (0 : ℝ)) (𝓝 (a / β * τ ^ β)) := by
    simpa only [sub_zero] using hG.const_sub (a / β * τ ^ β)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
  refine abs_sub_le_antiderivative ht.1 ht.2.le hF
    (fun r hr => hasDerivAt_div_mul_rpow a hβ.ne' hr) ?_
  exact fun r hr => hbound r ⟨ht.1.trans hr.1, hr.2⟩

/-- Bounds on pointwise derivatives at short times and their difference at
long times yield a Hölder bound on the limiting difference. -/
theorem abs_sub_limit_le_of_heat_bounds {F G F' G' : ℝ → ℝ} {L M α A B C δ : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hC : 0 ≤ C)
    (hF : ∀ t, 0 < t → HasDerivAt F (F' t) t)
    (hG : ∀ t, 0 < t → HasDerivAt G (G' t) t)
    (hlimF : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hlimG : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 M))
    (hFbound : ∀ t ∈ Ioo 0 1, |F' t| ≤ A * t ^ (α / 2 - 1))
    (hGbound : ∀ t ∈ Ioo 0 1, |G' t| ≤ A * t ^ (α / 2 - 1))
    (hdiff : ∀ t ∈ Ioo (δ ^ 2) 1, |F' t - G' t| ≤ B * δ * t ^ ((α - 1) / 2 - 1))
    (hB : 0 ≤ B) (hfinal : |F 1 - G 1| ≤ C * δ) :
    |L - M| ≤ (4 * A / α + 2 * B / (1 - α) + C) * δ ^ α := by
  let τ := δ ^ 2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ' : τ ≤ 1 := by simpa [τ] using pow_le_pow_left₀ hδ.le hδ' 2
  have hshortF := abs_sub_limit_le_of_hasDerivAt_le_rpow (half_pos hα) hτ hF
    (fun t ht => hFbound t ⟨ht.1, ht.2.trans_le hτ'⟩) hlimF
  have hshortG := abs_sub_limit_le_of_hasDerivAt_le_rpow (half_pos hα) hτ hG
    (fun t ht => hGbound t ⟨ht.1, ht.2.trans_le hτ'⟩) hlimG
  let γ := (α - 1) / 2
  have hγ : γ < 0 := by dsimp [γ]; linarith
  have hlong := abs_sub_le_antiderivative hτ hτ'
    (fun t ht => (hF t ht).sub (hG t ht))
    (fun t ht => hasDerivAt_div_mul_rpow (B * δ) hγ.ne ht) hdiff
  rw [Real.one_rpow, mul_one] at hlong
  have hcoef : B * δ / γ = -(2 * B / (1 - α) * δ) := by
    dsimp [γ]
    field_simp [sub_ne_zero.mpr hα'.ne, sub_ne_zero.mpr hα'.ne']
    ring
  have hlong' : |F 1 - G 1 - (F τ - G τ)| ≤ 2 * B / (1 - α) * δ * τ ^ γ := by
    refine hlong.trans ?_
    rw [hcoef]
    have : 0 ≤ 2 * B / (1 - α) * δ := by positivity
    linarith
  have hrpow (p : ℝ) : τ ^ p = δ ^ (2 * p) := by
    dsimp [τ]
    rw [Real.rpow_mul hδ.le, Real.rpow_two]
  have hshort : τ ^ (α / 2) = δ ^ α := by
    rw [hrpow, show (2 : ℝ) * (α / 2) = α by ring]
  have hscale : δ * τ ^ γ = δ ^ α := by
    calc
      δ * τ ^ γ = δ ^ (1 : ℝ) * δ ^ (2 * γ) := by rw [Real.rpow_one, hrpow]
      _ = δ ^ (1 + 2 * γ) := (Real.rpow_add hδ _ _).symm
      _ = δ ^ α := by congr 1; dsimp [γ]; ring
  have hδpow : δ ≤ δ ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ' hα'.le
  have htriangle : |L - M| ≤ |F τ - L| + |G τ - M| +
      |F 1 - G 1 - (F τ - G τ)| + |F 1 - G 1| := by
    have heq : L - M = (-(F τ - L) + (G τ - M)) +
        (-(F 1 - G 1 - (F τ - G τ)) + (F 1 - G 1)) := by ring
    rw [heq]
    have h := (abs_add_le (-(F τ - L) + (G τ - M))
      (-(F 1 - G 1 - (F τ - G τ)) + (F 1 - G 1))).trans
      (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    simpa only [abs_neg, add_assoc] using h
  calc
    |L - M| ≤ |F τ - L| + |G τ - M| +
        |F 1 - G 1 - (F τ - G τ)| + |F 1 - G 1| := htriangle
    _ ≤ A / (α / 2) * τ ^ (α / 2) + A / (α / 2) * τ ^ (α / 2) +
          2 * B / (1 - α) * δ * τ ^ γ + C * δ ^ α :=
      add_le_add (add_le_add (add_le_add hshortF hshortG) hlong')
        (hfinal.trans (mul_le_mul_of_nonneg_left hδpow hC))
    _ = _ := by
      rw [hshort, mul_assoc (2 * B / (1 - α)), hscale]
      ring

end
end LatticeProb.Analysis.Schauder
