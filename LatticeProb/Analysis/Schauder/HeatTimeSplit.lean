import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A time-splitting estimate for heat-potential increments

Integrate the short-time second-derivative bound up to the squared
separation, and the long-time spatial increment bound after that point.
-/

namespace LatticeProb.Analysis.Schauder

open Set MeasureTheory intervalIntegral
open scoped Interval

/-- The two heat estimates give a Hölder bound for their integral over any fixed positive time. -/
theorem abs_integral_Ioo_le_of_heat_split {g : ℝ → ℝ} {σ A B r T : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (hT : 0 < T) (hg : IntegrableOn g (Ioo 0 T))
    (hsmall : ∀ t ∈ Ioo 0 T, |g t| ≤ A * t ^ (σ / 2 - 1))
    (hlarge : ∀ t ∈ Ioo (r ^ 2) T, |g t| ≤ B * r * t ^ ((σ - 3) / 2)) :
    |∫ t in Ioo 0 T, g t| ≤ (2 * A / σ + 2 * B / (1 - σ)) * r ^ σ := by
  let ρ := r ^ 2
  let ε := min T ρ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hε : 0 < ε := lt_min hT hρ
  have hεT : ε ≤ T := min_le_left _ _
  have hεr : ε ≤ ρ := min_le_right _ _
  have hI : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hg
  have hI₀ : IntervalIntegrable g volume 0 ε := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le]
    exact hg.mono_set (Ioo_subset_Ioo_right hεT)
  have hI₁ : IntervalIntegrable g volume ε T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hεT]
    exact hg.mono_set (Ioo_subset_Ioo_left hε.le)
  have hp (a : ℝ) : ρ ^ a = r ^ (2 * a) := by
    dsimp only [ρ]
    rw [Real.rpow_mul hr.le, Real.rpow_two]
  have hnear : (∫ t in 0..ε, |g t|) ≤ (2 * A / σ) * r ^ σ := by
    let β := σ / 2 - 1
    have hβ : -1 < β := by dsimp [β]; linarith
    calc
      _ ≤ ∫ t in 0..ε, A * t ^ β := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hε.le
          (by simpa only [Real.norm_eq_abs] using hI₀.norm)
          ((intervalIntegrable_rpow' hβ).const_mul A)
        intro t ht
        exact hsmall t ⟨ht.1, ht.2.trans_le hεT⟩
      _ = (2 * A / σ) * ε ^ (σ / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hβ)]
        have he : β + 1 = σ / 2 := by dsimp [β]; ring
        rw [he, Real.zero_rpow (half_pos hσ).ne', sub_zero]
        field_simp [hσ.ne']
      _ ≤ _ := by
        have h := Real.rpow_le_rpow hε.le hεr (half_pos hσ).le
        rw [hp, show (2 : ℝ) * (σ / 2) = σ by ring] at h
        exact mul_le_mul_of_nonneg_left h (by positivity)
  have hfar : (∫ t in ε..T, |g t|) ≤ (2 * B / (1 - σ)) * r ^ σ := by
    by_cases hTρ : T ≤ ρ
    · rw [show ε = T from min_eq_left hTρ, intervalIntegral.integral_same]
      positivity
    · have hε' : ε = ρ := min_eq_right (le_of_not_ge hTρ)
      let γ := (σ - 3) / 2
      have hγ : γ + 1 < 0 := by dsimp [γ]; linarith
      have hγ' : γ ≠ -1 := by intro h; linarith
      have hzero : (0 : ℝ) ∉ [[ε, T]] := by
        rw [uIcc_of_le hεT, mem_Icc]
        exact fun h => hε.not_ge h.1
      have hpow : 0 ≤ T ^ (γ + 1) := Real.rpow_nonneg hT.le _
      calc
        _ ≤ ∫ t in ε..T, (B * r) * t ^ γ := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo hεT
            (by simpa only [Real.norm_eq_abs] using hI₁.norm)
            ((intervalIntegrable_rpow (Or.inr hzero)).const_mul (B * r))
          intro t ht
          exact hlarge t ⟨by simpa only [hε'] using ht.1, ht.2⟩
        _ = (B * r / (-(γ + 1))) * (ε ^ (γ + 1) - T ^ (γ + 1)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inr ⟨hγ', hzero⟩)]
          field_simp [hγ.ne]
          ring
        _ ≤ (B * r / (-(γ + 1))) * ε ^ (γ + 1) := by
          apply mul_le_mul_of_nonneg_left (sub_le_self _ hpow)
          exact div_nonneg (mul_nonneg hB hr.le) (neg_pos.mpr hγ).le
        _ = _ := by
          rw [hε', hp, show (2 : ℝ) * (γ + 1) = σ - 1 by dsimp [γ]; ring]
          rw [Real.rpow_sub_one hr.ne']
          have he : -(γ + 1) = (1 - σ) / 2 := by dsimp [γ]; ring
          rw [he]
          field_simp [(sub_pos.mpr hσ').ne', hr.ne']
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    ← intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁]
  have h₀ := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) hε.le
  have h₁ := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) hεT
  calc
    _ ≤ |∫ t in 0..ε, g t| + |∫ t in ε..T, g t| := abs_add_le _ _
    _ ≤ (2 * A / σ) * r ^ σ + (2 * B / (1 - σ)) * r ^ σ := by
      apply add_le_add
      · exact (by simpa only [Real.norm_eq_abs] using h₀ :
          |∫ t in 0..ε, g t| ≤ ∫ t in 0..ε, |g t|).trans hnear
      · exact (by simpa only [Real.norm_eq_abs] using h₁ :
          |∫ t in ε..T, g t| ≤ ∫ t in ε..T, |g t|).trans hfar
    _ = _ := by ring

end LatticeProb.Analysis.Schauder
