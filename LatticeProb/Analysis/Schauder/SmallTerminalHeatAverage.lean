import LatticeProb.Analysis.Schauder.HeatAverageDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A uniform small terminal heat average on fixed supports

For data supported in a fixed compact set, a common large time makes
both the heat average and its first derivative small in the data supremum.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter MeasureTheory
open scoped Topology

variable {d : ℕ}

/-- Fixed compact support makes the heat residual uniformly small at a sufficiently large time. -/
theorem exists_heatAverage_abs_add_norm_fderiv_le (hd : 0 < d)
    {S : Set (Euc d)} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ {f : Euc d → ℝ}, Continuous f → tsupport f ⊆ S →
      ∀ {M : ℝ}, (∀ x, |f x| ≤ M) → ∀ x,
        |heatAverage T f x| + ‖fderiv ℝ (heatAverage T f) x‖ ≤ ε * M := by
  obtain ⟨C, hC, hgrad⟩ := exists_norm_fderiv_heatAverage_le_integral_abs (d := d)
  let V := (volume : Measure (Euc d)).real S
  let A := (4 * Real.pi) ^ (-(d : ℝ) / 2)
  let b (t : ℝ) := (A * t ^ (-(d : ℝ) / 2) + C * t ^ (-(d : ℝ) / 2 - 1 / 2)) * V
  have hd₀ : 0 < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hd)
  have h₁ : Tendsto (fun t : ℝ => t ^ (-(d : ℝ) / 2)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop hd₀
  have h₂ : Tendsto (fun t : ℝ => t ^ (-(d : ℝ) / 2 - 1 / 2)) atTop (𝓝 0) := by
    have h : 0 < (d : ℝ) / 2 + 1 / 2 := by linarith
    simpa only [neg_add, ← neg_div, sub_eq_add_neg] using tendsto_rpow_neg_atTop h
  have hlim : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero, add_zero, zero_mul] using
      ((h₁.const_mul A).add (h₂.const_mul C)).mul_const V
  have hnear : ∀ᶠ t in atTop, b t < ε := hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨T, hT, hb⟩ := ((eventually_ge_atTop (1 : ℝ)).and hnear).exists
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  refine ⟨T, hT₀, ?_⟩
  intro f hf hfs M hM x
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hfc : HasCompactSupport f := hS.of_isClosed_subset (isClosed_tsupport f) hfs
  have hfI : Integrable f (volume : Measure (Euc d)) := hf.integrable_of_hasCompactSupport hfc
  have hi : (∫ y, |f y|) ≤ M * V := by
    have hSi : Integrable (S.indicator (fun _ => M)) :=
      (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_ne_top)
    refine (integral_mono hfI.abs hSi fun y => ?_).trans_eq ?_
    · by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        exact hM y
      · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport fun h => hy (hfs h), abs_zero]
    · rw [integral_indicator_const M hS.measurableSet, smul_eq_mul]
      exact mul_comm _ _
  let D := A * T ^ (-(d : ℝ) / 2) + C * T ^ (-(d : ℝ) / 2 - 1 / 2)
  have hD : 0 ≤ D := by dsimp [D, A]; positivity
  calc
    _ ≤ D * ∫ y, |f y| := by
      change _ ≤ (A * T ^ (-(d : ℝ) / 2) + C * T ^ (-(d : ℝ) / 2 - 1 / 2)) * ∫ y, |f y|
      rw [add_mul]
      exact add_le_add (abs_heatAverage_le_integral_abs hT₀ hfI x) (hgrad hT₀ hf hfc x)
    _ ≤ D * (M * V) := mul_le_mul_of_nonneg_left hi hD
    _ = b T * M := by dsimp [D, b]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb.le hM₀

end LatticeProb.Analysis.Schauder
