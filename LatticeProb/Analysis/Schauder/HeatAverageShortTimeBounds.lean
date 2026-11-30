import LatticeProb.Analysis.Schauder.HeatAverageJointSmooth
import LatticeProb.Analysis.Schauder.DirDerivComm

/-!
# Integrable short-time bounds for a heat average

The kernel has mass one. Its first derivative has an integrable
short-time bound in the value supremum, and its second derivative has
one in the Hölder increments of the datum.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter MeasureTheory

variable {d : ℕ}

/-- The heat average is bounded by the supremum of the datum. -/
theorem abs_heatAverage_le_of_abs_le {t : ℝ} (ht : 0 < t) {f : Euc d → ℝ}
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : Euc d) :
    |heatAverage t f x| ≤ M := by
  unfold heatAverage
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, M * heatKernel d t y := by
      refine norm_integral_le_of_norm_le ((integrable_heatKernel ht).const_mul M)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg ht y),
        mul_comm (heatKernel d t y)]
      exact mul_le_mul_of_nonneg_right (hM (x - y)) (heatKernel_nonneg ht y)
    _ = M := by rw [integral_const_mul, integral_heatKernel ht, mul_one]

/-- The first derivative of the heat average grows at most like (t⁻¹ᐟ²). -/
theorem exists_norm_fderiv_heatAverage_le_of_abs_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ {f : Euc d → ℝ},
      Continuous f → HasCompactSupport f → ∀ {M : ℝ}, (∀ x, |f x| ≤ M) → ∀ x,
      ‖fderiv ℝ (heatAverage t f) x‖ ≤ C * M * t ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (d := d) 1
  refine ⟨C, hC, ?_⟩
  intro t ht f hf hfc M hM x
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hd := (hasFDerivAt_integral_comp_sub_mul_of_hasCompactSupport
    ((contDiff_heatKernel (d := d) t).of_le le_top) hf hfc x).fderiv
  change fderiv ℝ (heatAverage t f) x = _ at hd
  rw [hd]
  let A := C * M * t ^ (-1 / 2 : ℝ)
  have ht₂ : 0 < 2 * t := by positivity
  have hbound' (y : Euc d) : ‖fderiv ℝ (heatKernel d t) y‖ ≤
      C * t ^ (-1 / 2 : ℝ) * heatKernel d (2 * t) y := by
    simpa only [Real.rpow_zero, mul_one, norm_iteratedFDeriv_one, Nat.cast_one, zero_sub] using
      hbound 0 t le_rfl zero_le_one ht y
  calc
    _ ≤ ∫ y, A * heatKernel d (2 * t) y := by
      refine norm_integral_le_of_norm_le ((integrable_heatKernel ht₂).const_mul A)
        (Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (hM (x - y)) (hbound' y) (norm_nonneg _) hM₀).trans_eq ?_
      dsimp [A]
      ring
    _ = _ := by rw [integral_const_mul, integral_heatKernel ht₂, mul_one]

/-- The second Fréchet derivative has an integrable short-time Hölder bound. -/
theorem norm_fderiv_fderiv_heatAverage_le_of_holder {σ H M t : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hH : 0 ≤ H) (ht : 0 < t)
    {f : Euc d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hM : ∀ x, |f x| ≤ M)
    (hinc : ∀ x y, |f (x - y) - f x| ≤ H * ‖y‖ ^ σ) (x : Euc d) :
    ‖fderiv ℝ (fderiv ℝ (heatAverage t f)) x‖ ≤
      32 * 2 ^ ((d : ℝ) / 2) * H * t ^ (σ / 2 - 1) := by
  let A := 32 * 2 ^ ((d : ℝ) / 2) * H * t ^ (σ / 2 - 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : ContDiff ℝ 2 (heatAverage t f) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_heatAverage_pos hf hfc).of_le (by simp) |>.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hA
  intro a ha
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hA
  intro b hb
  rw [Real.norm_eq_abs, ← dirDeriv_dirDeriv_eq_fderiv_fderiv hc]
  exact abs_dirDeriv_two_heatAverage_le_of_holder hσ hσ' hH ht hf hfc hM hinc x ha.le hb.le

end LatticeProb.Analysis.Schauder
