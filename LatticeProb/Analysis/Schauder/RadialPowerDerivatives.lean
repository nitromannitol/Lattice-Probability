import LatticeProb.Analysis.HessianAndViscosityEstimates.HessianLpScale

/-!
# Derivatives of radial powers

Homogeneity and compactness of the unit sphere give derivative bounds for
real powers of the norm away from the origin.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric
open scoped ContDiff

noncomputable section

/-- Every iterated derivative of a radial power has its expected homogeneity bound. -/
theorem exists_norm_iteratedFDeriv_norm_rpow_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun z : E => ‖z‖ ^ p) x‖ ≤ C * ‖x‖ ^ (p - (k : ℝ)) := by
  let f : E → ℝ := fun z => ‖z‖ ^ p
  have hf (x : E) (hx : x ≠ 0) : ContDiffAt ℝ k f x := by
    exact (Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).comp x
      (contDiffAt_norm ℝ hx)
  have hcont : ContinuousOn (iteratedFDeriv ℝ k f) (sphere (0 : E) 1) := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h
      subst y
      simp at hy
    exact ((hf y hy0).continuousAt_iteratedFDeriv (by exact le_rfl)).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hcont
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx
  let r : ℝ := ‖x‖
  let y : E := r⁻¹ • x
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hynorm : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hy : y ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hynorm
  have hy0 : y ≠ 0 := by
    intro h
    simp [h] at hynorm
  have hxy : r • y = x := by
    simp [y, smul_smul, hr.ne']
  have hscale : (fun z : E => f (r • z)) = r ^ p • f := by
    funext z
    simp only [f, norm_smul, Real.norm_of_nonneg hr.le, Pi.smul_apply, smul_eq_mul]
    exact Real.mul_rpow hr.le (norm_nonneg z)
  have hs := HessianAdapter.iteratedFDeriv_comp_affine f (0 : E) hr.ne' k y
  simp only [zero_add] at hs
  rw [hscale, iteratedFDeriv_const_smul_apply (hf y hy0), hxy] at hs
  have hn := congrArg norm hs
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
    Real.norm_of_nonneg (pow_nonneg hr.le _)] at hn
  have hnorm : ‖iteratedFDeriv ℝ k f x‖ =
      (r ^ p / r ^ k) * ‖iteratedFDeriv ℝ k f y‖ := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero k hr.ne')).2
    nlinarith only [hn]
  calc
    ‖iteratedFDeriv ℝ k f x‖ =
        r ^ (p - (k : ℝ)) * ‖iteratedFDeriv ℝ k f y‖ := by
      rw [hnorm, Real.rpow_sub hr, Real.rpow_natCast]
    _ ≤ r ^ (p - (k : ℝ)) * max B 0 :=
      mul_le_mul_of_nonneg_left ((hB y hy).trans (le_max_left _ _))
        (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [mul_comm]

end
end LatticeProb.Analysis.Schauder
