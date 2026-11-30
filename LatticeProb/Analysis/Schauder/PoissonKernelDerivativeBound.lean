import LatticeProb.Analysis.Schauder.RadialPowerDerivatives
import LatticeProb.Analysis.HessianAndViscosityEstimates.PoissonBallKernel

/-!
# Derivative bounds for the unit-ball Poisson kernel

The quadratic numerator and the translated radial factor have quantitative
bounds near a boundary point of the unit ball.
-/

namespace LatticeProb.Analysis.Schauder

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem fderiv_one_sub_norm_sq :
    fderiv ℝ (fun y : E => 1 - ‖y‖ ^ 2) =
      fun y => (-2 : ℝ) • innerSL ℝ y := by
  funext y
  rw [fderiv_const_sub, fderiv_norm_sq_apply]
  ext v
  simp only [neg_apply, smul_apply, nsmul_eq_mul, smul_eq_mul]
  ring

private theorem fderiv_fderiv_one_sub_norm_sq :
    fderiv ℝ (fderiv ℝ (fun y : E => 1 - ‖y‖ ^ 2)) =
      fun _ => (-2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
  rw [fderiv_one_sub_norm_sq]
  funext y
  rw [fderiv_fun_const_smul (innerSL ℝ).differentiableAt, ContinuousLinearMap.fderiv]

omit [InnerProductSpace ℝ E] in
/-- The quadratic numerator is controlled by the distance to a unit vector. -/
theorem norm_one_sub_norm_sq_le {x ζ : E} (hx : ‖x‖ ≤ 1) (hζ : ‖ζ‖ = 1) :
    ‖1 - ‖x‖ ^ 2‖ ≤ 2 * ‖x - ζ‖ := by
  have hr := norm_sub_norm_le ζ x
  rw [hζ, norm_sub_rev] at hr
  have hx0 := norm_nonneg x
  have hr0 := norm_nonneg (x - ζ)
  have hsq : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ hx0 hx
  rw [Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- The first derivative of the quadratic numerator is bounded by `2 ‖x‖`. -/
theorem norm_iteratedFDeriv_one_one_sub_norm_sq_le (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y : E => 1 - ‖y‖ ^ 2) x‖ ≤ 2 * ‖x‖ := by
  rw [norm_iteratedFDeriv_one, fderiv_const_sub, fderiv_norm_sq_apply, norm_neg]
  calc
    ‖(2 : ℕ) • innerSL ℝ x‖ ≤ (2 : ℕ) * ‖innerSL ℝ x‖ := norm_nsmul_le
    _ = _ := by simp [innerSL_apply_norm]

/-- The second derivative of the quadratic numerator has norm at most two. -/
theorem norm_iteratedFDeriv_two_one_sub_norm_sq_le (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y : E => 1 - ‖y‖ ^ 2) x‖ ≤ 2 := by
  have hinner : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [innerSL_apply_norm, one_mul]
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one,
    fderiv_fderiv_one_sub_norm_sq]
  simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

/-- The third derivative of the quadratic numerator vanishes. -/
theorem norm_iteratedFDeriv_three_one_sub_norm_sq (x : E) :
    ‖iteratedFDeriv ℝ 3 (fun y : E => 1 - ‖y‖ ^ 2) x‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
    fderiv_fderiv_one_sub_norm_sq, iteratedFDeriv_succ_const]
  simp

/-- Derivative bounds for a radial power translated to an arbitrary center. -/
theorem exists_norm_iteratedFDeriv_norm_sub_rpow_le [FiniteDimensional ℝ E] (p : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ζ : E, x ≠ ζ →
      ‖iteratedFDeriv ℝ k (fun y : E => ‖y - ζ‖ ^ p) x‖ ≤
        C * ‖x - ζ‖ ^ (p - (k : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_norm_rpow_le (E := E) p k
  refine ⟨C, hC, fun x ζ hx => ?_⟩
  rw [iteratedFDeriv_comp_sub (f := fun z : E => ‖z‖ ^ p) k ζ x]
  exact h (x - ζ) (sub_ne_zero.mpr hx)

end
end LatticeProb.Analysis.Schauder
