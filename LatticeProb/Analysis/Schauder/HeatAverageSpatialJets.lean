import LatticeProb.Analysis.Schauder.CompactConvolutionDerivative
import LatticeProb.Analysis.Schauder.HolderKernelCancellation
import LatticeProb.Analysis.Schauder.KernelHolderMoment
import LatticeProb.Analysis.Schauder.KernelThirdMeanZero

/-!
# Spatial jets of a heat average with compactly supported data

The derivatives act on the kernel. Their vanishing means reduce the
second- and third-order estimates to Hölder increments of the datum.
-/

namespace LatticeProb.Analysis.Schauder

open MeasureTheory

variable {d : ℕ}

/-- A single directional derivative of a convolution acts on its smooth kernel. -/
theorem dirDeriv_integral_comp_sub_mul {K f : Euc d → ℝ} (hK : ContDiff ℝ 1 K)
    (hf : Continuous f) (hfc : HasCompactSupport f) (v : Euc d) :
    dirDeriv v (fun x => ∫ y, K y * f (x - y)) =
      fun x => ∫ y, dirDeriv v K y * f (x - y) := by
  funext x
  exact fderiv_integral_comp_sub_mul_apply_of_hasCompactSupport hK hf hfc x v

private theorem contDiff_dirDeriv_kernel {K : Euc d → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    (v : Euc d) : ContDiff ℝ (⊤ : ℕ∞) (dirDeriv v K) :=
  (hK.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- The second directional derivatives of the heat average satisfy the
integrable short-time bound. -/
theorem abs_dirDeriv_two_heatAverage_le_of_holder {σ H M t : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hH : 0 ≤ H) (ht : 0 < t)
    {f : Euc d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hM : ∀ x, |f x| ≤ M)
    (hinc : ∀ x y, |f (x - y) - f x| ≤ H * ‖y‖ ^ σ)
    (x : Euc d) {a b : Euc d} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |dirDeriv a (dirDeriv b (fun x => ∫ y, heatKernel d t y * f (x - y))) x| ≤
      32 * 2 ^ ((d : ℝ) / 2) * H * t ^ (σ / 2 - 1) := by
  have hk : ContDiff ℝ (⊤ : ℕ∞) (heatKernel d t) := (contDiff_heatKernel t).of_le le_top
  rw [dirDeriv_integral_comp_sub_mul (hk.of_le (by simp)) hf hfc b,
    dirDeriv_integral_comp_sub_mul ((contDiff_dirDeriv_kernel hk b).of_le (by simp)) hf hfc a]
  exact abs_integral_dirDeriv_two_mul_comp_sub_le_of_holder hσ hσ' hH ht hf hM hinc x ha hb

/-- The third directional derivatives of the heat average satisfy the
weighted short-time bound used for Hölder increments of the Hessian. -/
theorem exists_abs_dirDeriv_three_heatAverage_le_of_holder :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ H M t : ℝ}, 0 ≤ σ → σ ≤ 1 → 0 ≤ H → 0 < t →
      ∀ {f : Euc d → ℝ}, Continuous f → HasCompactSupport f → (∀ x, |f x| ≤ M) →
      (∀ x y, |f (x - y) - f x| ≤ H * ‖y‖ ^ σ) →
      ∀ x a b c : Euc d, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      |dirDeriv a (dirDeriv b (dirDeriv c (fun x => ∫ y, heatKernel d t y * f (x - y)))) x| ≤
        C * H * t ^ ((σ - 3) / 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_integrable_abs_integral_dirDeriv_three_heatKernel_mul_sub_le (d := d)
  refine ⟨C, hC, ?_⟩
  intro σ H M t hσ hσ' hH ht f hf hfc hM hinc x a b c ha hb hc
  have hk : ContDiff ℝ (⊤ : ℕ∞) (heatKernel d t) := (contDiff_heatKernel t).of_le le_top
  have hk₁ := contDiff_dirDeriv_kernel hk c
  have hk₂ := contDiff_dirDeriv_kernel hk₁ b
  rw [dirDeriv_integral_comp_sub_mul (hk.of_le (by simp)) hf hfc c,
    dirDeriv_integral_comp_sub_mul (hk₁.of_le (by simp)) hf hfc b,
    dirDeriv_integral_comp_sub_mul (hk₂.of_le (by simp)) hf hfc a]
  have hK := integrable_dirDeriv_three_heatKernel ht a b c
  change |∫ y, dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y * f (x - y)| ≤ _
  rw [integral_mul_comp_sub_eq_integral_mul_increment hK
    (integral_dirDeriv_three_heatKernel ht a b c) hf hM x]
  exact (hbound σ t hσ hσ' ht f hf H hH x (hinc x) a b c ha hb hc).2

end LatticeProb.Analysis.Schauder
