import LatticeProb.Analysis.Schauder.KernelChainIntegrable

/-!
# Weighted heat-kernel derivative estimates

A Hölder weight is controlled by a quadratic moment at the scale of the heat kernel. Combined
with Gaussian domination of derivatives, this yields weighted bounds for every derivative order.
-/

namespace LatticeProb.Analysis.Schauder

open MeasureTheory

noncomputable section

variable {d : ℕ}

/-- The Hölder moment is dominated by a quadratic moment at the matching scale:
`s^α ≤ t^{α/2} (1 + s²/t)` for `s ≥ 0`, `t > 0` and `0 ≤ α ≤ 1`. -/
private theorem rpow_le_rpow_half_mul_one_add {t α : ℝ} (ht : 0 < t) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {s : ℝ} (hs : 0 ≤ s) : s ^ α ≤ t ^ (α / 2) * (1 + s ^ 2 / t) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hu0 : 0 ≤ s / Real.sqrt t := by positivity
  have h1 : (s / Real.sqrt t) ^ α ≤ 1 + (s / Real.sqrt t) ^ 2 := by
    rcases le_total (s / Real.sqrt t) 1 with h | h
    · have := Real.rpow_le_one hu0 h hα0
      nlinarith [sq_nonneg (s / Real.sqrt t)]
    · calc (s / Real.sqrt t) ^ α ≤ (s / Real.sqrt t) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h hα1
        _ = s / Real.sqrt t := Real.rpow_one _
        _ ≤ 1 + (s / Real.sqrt t) ^ 2 := by nlinarith [sq_nonneg (s / Real.sqrt t - 1)]
  have h2 : s ^ α = t ^ (α / 2) * (s / Real.sqrt t) ^ α := by
    have hs' : s = Real.sqrt t * (s / Real.sqrt t) := by field_simp
    have hroot : Real.sqrt t ^ α = t ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
      congr 1
      ring
    calc s ^ α = (Real.sqrt t * (s / Real.sqrt t)) ^ α := by rw [← hs']
      _ = Real.sqrt t ^ α * (s / Real.sqrt t) ^ α := Real.mul_rpow hq.le hu0
      _ = t ^ (α / 2) * (s / Real.sqrt t) ^ α := by rw [hroot]
  have h3 : (s / Real.sqrt t) ^ 2 = s ^ 2 / t := by
    rw [div_pow, Real.sq_sqrt ht.le]
  rw [h2, ← h3]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le _)

/-- Every space derivative of the heat kernel, weighted by a Hölder power, is controlled by
    a doubled-time heat kernel. The constant is uniform for exponents in `[0, 1]`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α t : ℝ), 0 ≤ α → α ≤ 1 → 0 < t → ∀ y : Euc d,
        ‖iteratedFDeriv ℝ n (heatKernel d t) y‖ * ‖y‖ ^ α ≤
          C * t ^ ((α - (n : ℝ)) / 2) * heatKernel d (2 * t) y := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_le (d := d) n 1
  refine ⟨C, hC0, fun α t hα0 hα1 ht y => ?_⟩
  have hw := rpow_le_rpow_half_mul_one_add ht hα0 hα1 (norm_nonneg y)
  have hbound := hC t ht y
  simp only [pow_one] at hbound
  have hinv : (1 / Real.sqrt t) ^ n = t ^ (-(n : ℝ) / 2) := by
    rw [one_div, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
      ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hscale : t ^ (α / 2) * (1 / Real.sqrt t) ^ n =
      t ^ ((α - (n : ℝ)) / 2) := by
    rw [hinv, ← Real.rpow_add ht]
    congr 1
    ring
  calc ‖iteratedFDeriv ℝ n (heatKernel d t) y‖ * ‖y‖ ^ α
      ≤ ‖iteratedFDeriv ℝ n (heatKernel d t) y‖ *
          (t ^ (α / 2) * (1 + ‖y‖ ^ 2 / t)) :=
        mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = t ^ (α / 2) *
          (‖iteratedFDeriv ℝ n (heatKernel d t) y‖ * (1 + ‖y‖ ^ 2 / t)) := by ring
    _ ≤ t ^ (α / 2) * (C * (1 / Real.sqrt t) ^ n * heatKernel d (2 * t) y) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ht.le _)
    _ = C * t ^ ((α - (n : ℝ)) / 2) * heatKernel d (2 * t) y := by rw [← hscale]; ring

/-- A Hölder increment convolved with a third heat-kernel derivative is integrable and obeys
    the corresponding weighted Gaussian estimate. -/
theorem exists_integrable_abs_integral_dirDeriv_three_heatKernel_mul_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α t : ℝ), 0 ≤ α → α ≤ 1 → 0 < t →
      ∀ (g : Euc d → ℝ), Continuous g → ∀ (K : ℝ), 0 ≤ K → ∀ x : Euc d,
      (∀ y, |g (x - y) - g x| ≤ K * ‖y‖ ^ α) →
      ∀ a b c : Euc d, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      Integrable (fun y => dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y *
        (g (x - y) - g x)) ∧
      |∫ y, dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y *
        (g (x - y) - g x)| ≤ C * K * t ^ ((α - 3) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (d := d) 3
  refine ⟨C, hC0, ?_⟩
  intro α t hα0 hα1 ht g hg K hK x hinc a b c ha hb hc
  have hs : ContDiff ℝ (⊤ : ℕ∞) (heatKernel d t) := (contDiff_heatKernel t).of_le le_top
  have hder : Continuous (dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t)))) :=
    (contDiff_dirDeriv (contDiff_dirDeriv (contDiff_dirDeriv hs c) b) a).continuous
  have h3 : ContDiff ℝ 3 (heatKernel d t) := hs.of_le (WithTop.coe_le_coe.2 le_top)
  have hdir : ∀ y, |dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y| ≤
      ‖iteratedFDeriv ℝ 3 (heatKernel d t) y‖ := by
    intro y
    calc |dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y|
        ≤ ‖iteratedFDeriv ℝ 3 (heatKernel d t) y‖ * (‖a‖ * ‖b‖ * ‖c‖) :=
          abs_dirDeriv_three_le h3 y a b c
      _ ≤ ‖iteratedFDeriv ℝ 3 (heatKernel d t) y‖ * 1 :=
          mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left (norm_nonneg c)
              ((mul_le_of_le_one_left (norm_nonneg b) ha).trans hb)).trans hc) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 3 (heatKernel d t) y‖ := mul_one _
  have hmajor : ∀ y, |dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y *
      (g (x - y) - g x)| ≤ C * K * t ^ ((α - 3) / 2) * heatKernel d (2 * t) y := by
    intro y
    rw [abs_mul]
    calc |dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y| * |g (x - y) - g x|
        ≤ ‖iteratedFDeriv ℝ 3 (heatKernel d t) y‖ * (K * ‖y‖ ^ α) :=
          mul_le_mul (hdir y) (hinc y) (abs_nonneg _) (norm_nonneg _)
      _ = K * (‖iteratedFDeriv ℝ 3 (heatKernel d t) y‖ * ‖y‖ ^ α) := by ring
      _ ≤ K * (C * t ^ ((α - 3) / 2) * heatKernel d (2 * t) y) :=
          mul_le_mul_of_nonneg_left (hC α t hα0 hα1 ht y) hK
      _ = C * K * t ^ ((α - 3) / 2) * heatKernel d (2 * t) y := by ring
  have hcont : Continuous (fun y => dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y *
      (g (x - y) - g x)) := hder.mul ((hg.comp (continuous_const.sub continuous_id)).sub continuous_const)
  have hG := (integrable_heatKernel (d := d) (by positivity : 0 < 2 * t)).const_mul
    (C * K * t ^ ((α - 3) / 2))
  have hint : Integrable (fun y => dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y *
      (g (x - y) - g x)) := by
    apply hG.mono' hcont.aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs]
    exact hmajor y
  refine ⟨hint, abs_integral_le_integral_abs.trans ?_⟩
  calc ∫ y, |dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y * (g (x - y) - g x)|
      ≤ ∫ y, C * K * t ^ ((α - 3) / 2) * heatKernel d (2 * t) y :=
        integral_mono hint.abs hG hmajor
    _ = C * K * t ^ ((α - 3) / 2) := by
        rw [integral_const_mul, integral_heatKernel (by positivity : 0 < 2 * t), mul_one]

end
end LatticeProb.Analysis.Schauder
