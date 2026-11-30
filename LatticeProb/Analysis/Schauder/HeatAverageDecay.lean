import LatticeProb.Analysis.Schauder.HeatAverageSpatialJets
import LatticeProb.Analysis.Schauder.KernelDerivDom

/-!
# Large-time decay of heat averages of compactly supported data

The suprema of the average and its first derivative decay quantitatively
in terms of the integrable mass of the datum.
-/

namespace LatticeProb.Analysis.Schauder

open Filter MeasureTheory

variable {d : ℕ}

/-- The heat average of a scalar datum at time (t). -/
noncomputable def heatAverage (t : ℝ) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ y, heatKernel d t y * f (x - y)

private theorem heatKernel_le_time_power {t : ℝ} (ht : 0 < t) (y : Euc d) :
    heatKernel d t y ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
  unfold heatKernel
  rw [Real.mul_rpow (by positivity) ht.le]
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- The value of the heat average is bounded by the integrable mass times
the height of the kernel. -/
theorem abs_heatAverage_le_integral_abs {t : ℝ} (ht : 0 < t)
    {f : Euc d → ℝ} (hf : Integrable f) (x : Euc d) :
    |heatAverage t f x| ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      t ^ (-(d : ℝ) / 2) * ∫ y, |f y| := by
  let c := (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)
  have he : heatAverage t f x = ∫ y, heatKernel d t (x - y) * f y := by
    unfold heatAverage
    rw [← integral_sub_left_eq_self (fun y => heatKernel d t (x - y) * f y) volume x]
    simp only [sub_sub_cancel]
  rw [he, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.abs.const_mul c) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg ht _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (heatKernel_le_time_power ht _) (abs_nonneg _)

/-- The gradient of a heat average gains a further power of (t⁻¹ᐟ²). -/
theorem exists_norm_fderiv_heatAverage_le_integral_abs :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ {f : Euc d → ℝ},
      Continuous f → HasCompactSupport f → ∀ x,
      ‖fderiv ℝ (heatAverage t f) x‖ ≤ C * t ^ (-(d : ℝ) / 2 - 1 / 2) * ∫ y, |f y| := by
  obtain ⟨C₀, hC₀, hK⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_le (d := d) 1 0
  let C := C₀ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro t ht f hf hfc x
  have hbase (y : Euc d) : ‖fderiv ℝ (heatKernel d t) y‖ ≤ C * t ^ (-(d : ℝ) / 2 - 1 / 2) := by
    have h := hK t ht y
    simp only [pow_zero, mul_one, pow_one, norm_iteratedFDeriv_one] at h
    refine h.trans ?_
    have h2t : 0 < 2 * t := by positivity
    refine (mul_le_mul_of_nonneg_left (heatKernel_le_time_power h2t y) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le, one_div, Real.sqrt_eq_rpow,
      show -(d : ℝ) / 2 - 1 / 2 = -(1 / 2) + -(d : ℝ) / 2 by ring,
      Real.rpow_add ht, Real.rpow_neg ht.le (1 / 2)]
    dsimp [C]
    ring
  have hder := (hasFDerivAt_integral_comp_sub_mul_of_hasCompactSupport
    ((contDiff_heatKernel (d := d) t).of_le le_top) hf hfc x).fderiv
  change fderiv ℝ (heatAverage t f) x = _ at hder
  rw [hder, ← integral_sub_left_eq_self
    (fun y => f (x - y) • fderiv ℝ (heatKernel d t) y) volume x]
  simp only [sub_sub_cancel]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hf.integrable_of_hasCompactSupport hfc).abs.const_mul _)
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm |f y|]
  exact mul_le_mul_of_nonneg_right (hbase _) (abs_nonneg _)

end LatticeProb.Analysis.Schauder
