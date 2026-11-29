import LatticeProb.Analysis.Schauder.HolderMoment
import LatticeProb.Analysis.Schauder.KernelMeanZero

/-!
# Cancellation against Hölder data

A mean-zero integrable kernel acts on increments of a bounded continuous datum.
For a second heat-kernel derivative the weighted Gaussian bound gives the
short-time estimate used in the Hessian Hölder bound.
-/

namespace LatticeProb.Analysis.Schauder

open MeasureTheory Filter

variable {d : ℕ}

/-- Cancellation lets the convolution of a mean-zero kernel be written in terms of increments. -/
theorem integral_mul_comp_sub_eq_integral_mul_increment {K g : Euc d → ℝ}
    (hK : Integrable K) (hK0 : ∫ y, K y = 0) (hg : Continuous g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (x : Euc d) :
    ∫ y, K y * g (x - y) = ∫ y, K y * (g (x - y) - g x) := by
  have hgK : Integrable (fun y => K y * g (x - y)) :=
    hK.mul_bdd (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hM (x - y))
  simp_rw [mul_sub]
  rw [integral_sub hgK (hK.mul_const _), integral_mul_const, hK0, zero_mul, sub_zero]

/-- A second heat-kernel derivative acting on globally Hölder data is controlled
by the Hölder seminorm times the short-time power. -/
theorem abs_integral_dirDeriv_two_mul_comp_sub_le_of_holder {σ H M t : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hH : 0 ≤ H) (ht : 0 < t)
    {g : Euc d → ℝ} (hg : Continuous g) (hM : ∀ x, |g x| ≤ M)
    (hinc : ∀ x y, |g (x - y) - g x| ≤ H * ‖y‖ ^ σ)
    (x : Euc d) {a b : Euc d} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |∫ y, dirDeriv a (dirDeriv b (heatKernel d t)) y * g (x - y)| ≤
      32 * 2 ^ ((d : ℝ) / 2) * H * t ^ (σ / 2 - 1) := by
  let K := dirDeriv a (dirDeriv b (heatKernel d t))
  let C : ℝ := 32 * 2 ^ ((d : ℝ) / 2) * H * t ^ (σ / 2 - 1)
  have hK : Integrable K := integrable_dirDeriv_dirDeriv_heatKernel ht b a
  have hmean : ∫ y, K y = 0 := integral_dirDeriv_dirDeriv_heatKernel ht a b
  have ht' : 0 < 2 * t := by positivity
  rw [show dirDeriv a (dirDeriv b (heatKernel d t)) = K from rfl,
    integral_mul_comp_sub_eq_integral_mul_increment hK hmean hg hM]
  have hbound (y : Euc d) : ‖K y * (g (x - y) - g x)‖ ≤ C * heatKernel d (2 * t) y := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |K y| * |g (x - y) - g x| ≤ |K y| * (H * ‖y‖ ^ σ) :=
        mul_le_mul_of_nonneg_left (hinc x y) (abs_nonneg _)
      _ = H * (|K y| * ‖y‖ ^ σ) := by ring
      _ ≤ H * (32 * 2 ^ ((d : ℝ) / 2) * t ^ (σ / 2 - 1) * heatKernel d (2 * t) y) :=
        mul_le_mul_of_nonneg_left (abs_dirDeriv_dirDeriv_heatKernel_mul_rpow_le ht hσ hσ' ha hb y) hH
      _ = _ := by dsimp [C]; ring
  have hdom := (integrable_heatKernel (d := d) ht').const_mul C
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, C * heatKernel d (2 * t) y :=
      norm_integral_le_of_norm_le hdom (Eventually.of_forall hbound)
    _ = _ := by rw [integral_const_mul, integral_heatKernel ht', mul_one]

end LatticeProb.Analysis.Schauder
