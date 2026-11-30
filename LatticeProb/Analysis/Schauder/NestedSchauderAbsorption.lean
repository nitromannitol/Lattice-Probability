import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absorbing estimates on nested neighborhoods

A geometric growth bound for the coefficient of the data is compatible
with iteration if the coefficient of the wider norm decreases sufficiently.
The final bound is independent of the initial global norm.
-/

namespace LatticeProb.Analysis.Schauder

open Filter
open scoped Topology

/-- The geometric losses from concentric cutoffs can be absorbed using a
uniform bound on the norms before taking a boundary approximation limit. -/
theorem le_of_nested_errors {a : ℕ → ℝ} {B M ρ : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hρ : 1 ≤ ρ)
    (hbounded : ∀ n, a n ≤ M)
    (hstep : ∀ n, a n ≤ B * ρ ^ n + (1 / (2 * ρ)) * a (n + 1)) :
    a 0 ≤ 2 * B := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  let b (n : ℕ) := a n / ρ ^ n
  have hb (n : ℕ) : b n ≤ M := by
    refine (div_le_iff₀ (pow_pos hρ₀ n)).mpr ((hbounded n).trans ?_)
    exact le_mul_of_one_le_right hM (one_le_pow₀ hρ)
  have hb_step (n : ℕ) : b n ≤ B + (1 / 2 : ℝ) * b (n + 1) := by
    apply (div_le_iff₀ (pow_pos hρ₀ n)).mpr
    refine (hstep n).trans_eq ?_
    dsimp only [b]
    rw [pow_succ]
    field_simp [hρ₀.ne', pow_ne_zero n hρ₀.ne']
  have hN : ∀ m n : ℕ, b n ≤ 2 * B + (1 / 2 : ℝ) ^ m * M := by
    intro m
    induction m with
    | zero =>
      intro n
      simp only [pow_zero, one_mul]
      exact (hb n).trans (le_add_of_nonneg_left (by positivity))
    | succ m ih =>
      intro n
      calc
        b n ≤ B + (1 / 2 : ℝ) * b (n + 1) := hb_step n
        _ ≤ B + (1 / 2 : ℝ) * (2 * B + (1 / 2 : ℝ) ^ m * M) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (n + 1)) (by norm_num : 0 ≤ (1 / 2 : ℝ)))
        _ = _ := by rw [pow_succ]; ring
  have hlim : Tendsto (fun m : ℕ => 2 * B + (1 / 2 : ℝ) ^ m * M) atTop (𝓝 (2 * B)) := by
    have hz : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    simpa only [zero_mul, add_zero] using (hz.mul_const M).const_add (2 * B)
  have h := ge_of_tendsto' hlim (fun m => hN m 0)
  simpa only [b, pow_zero, div_one] using h

/-- Choosing interpolation at a scale proportional to the fifth power
of the cutoff radius absorbs the wider norm and gives a polynomial loss. -/
theorem exists_interpolation_parameter_for_cutoff_step {A P D₀ D₁ : ℝ}
    (hA : 0 ≤ A) (hP : 0 < P) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r θ : ℝ}, 0 < r → r ≤ 1 → 0 < θ → θ ≤ 1 →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
        D₀ * r⁻¹ + D₁ * r⁻¹ ^ 5 * A * ε ^ (-P) ≤
          C * θ ^ (-P) * r ^ (-(5 + 5 * P)) ∧
        D₁ * r⁻¹ ^ 5 * ε ≤ θ := by
  let C := D₀ + D₁ * A * (1 + D₁) ^ P
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r θ hr hr₁ hθ hθ₁
  let ε := θ * r ^ 5 / (1 + D₁)
  have hden : 0 < 1 + D₁ := by positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1 := by
    dsimp only [ε]
    apply (div_le_one hden).mpr
    calc
      θ * r ^ 5 ≤ 1 * 1 :=
        mul_le_mul hθ₁ (pow_le_one₀ hr.le hr₁) (pow_nonneg hr.le _) zero_le_one
      _ = 1 := one_mul _
      _ ≤ 1 + D₁ := le_add_of_nonneg_right hD₁
  have hθpow : 1 ≤ θ ^ (-P) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hθ hθ₁ (neg_nonpos.mpr hP.le)
  have hP₀ : r⁻¹ ≤ r ^ (-(5 + 5 * P)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith)
  have hrpowN : (r⁻¹) ^ (5 : ℕ) = r ^ (-5 : ℝ) := by
    rw [Real.rpow_neg hr.le, inv_pow, Real.rpow_ofNat]
  have hepow : ε ^ (-P) = θ ^ (-P) * r ^ (-(5 * P)) * (1 + D₁) ^ P := by
    dsimp only [ε]
    rw [Real.div_rpow (by positivity) hden.le, Real.mul_rpow hθ.le (by positivity),
      ← Real.rpow_natCast r 5, ← Real.rpow_mul hr.le, Real.rpow_neg hden.le]
    rw [div_inv_eq_mul, show (↑(5 : ℕ) : ℝ) * -P = -(5 * P) by push_cast; ring]
  have hpow5 : r ^ (-5 : ℝ) * r ^ (-(5 * P)) = r ^ (-(5 + 5 * P)) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  refine ⟨ε, hε, hε₁, ?_, ?_⟩
  · have h₀ : D₀ * r⁻¹ ≤ D₀ * θ ^ (-P) * r ^ (-(5 + 5 * P)) := by
      calc
        _ ≤ D₀ * r ^ (-(5 + 5 * P)) := mul_le_mul_of_nonneg_left hP₀ hD₀
        _ = D₀ * 1 * r ^ (-(5 + 5 * P)) := by rw [mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθpow hD₀)
          (Real.rpow_nonneg hr.le _)
    have h₁ : D₁ * r⁻¹ ^ 5 * A * ε ^ (-P) =
        (D₁ * A * (1 + D₁) ^ P) * θ ^ (-P) * r ^ (-(5 + 5 * P)) := by
      rw [hrpowN, hepow, ← hpow5]
      ring
    rw [h₁]
    exact (add_le_add h₀ le_rfl).trans_eq (by dsimp [C]; ring)
  · have hcancel : r⁻¹ ^ 5 * ε = θ / (1 + D₁) := by
      dsimp only [ε]
      rw [← mul_div_assoc, ← mul_assoc, mul_comm ((r⁻¹) ^ 5) θ, mul_assoc,
        ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, mul_one]
    rw [mul_assoc, hcancel, ← mul_div_assoc]
    exact (div_le_iff₀ hden).mpr (by nlinarith)

end LatticeProb.Analysis.Schauder
