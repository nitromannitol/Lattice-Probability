import LatticeProb.Analysis.Elliptic.HolderTrace
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# A Dirichlet cutoff in flat chart coordinates

A smooth cutoff in the chart preserves the zero boundary value. On the
half-space its supremum is bounded by the supremum on the original domain.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- Localize an extension in a boundary chart after pulling it back by
the inverse chart map. -/
theorem dirichlet_chart_cutoff (i : Fin d) {q : E d} (χ : ContDiffBump q) {R : ℝ}
    (hχR : χ.rOut < R) {U : Set (E d)} {Ψ : E d → E d} (hΨ : ContDiff ℝ 2 Ψ)
    (hinside : ∀ y ∈ ball q R, 0 < y i → Ψ y ∈ U)
    (hboundary : ∀ y ∈ ball q R, y i = 0 → Ψ y ∈ frontier U)
    {u v : E d → ℝ} (hv : ContDiff ℝ 2 v) (heq : EqOn v u U)
    (hu : ContinuousOn u (closure U)) (hzero : ∀ x ∈ frontier U, u x = 0) :
    let w : E d → ℝ := fun y => χ y * v (Ψ y)
    ContDiff ℝ 2 w ∧ HasCompactSupport w ∧
      (∀ y, y i = 0 → w y = 0) ∧
      EqOn w (u ∘ Ψ) (halfSpace i ∩ ball q χ.rIn) ∧
      supNorm (halfSpace i) w ≤ supNorm U u := by
  let w : E d → ℝ := fun y => χ y * v (Ψ y)
  have heq' := heq.of_subset_closure hv.continuous.continuousOn hu subset_closure subset_rfl
  have hχzero (y : E d) (hy : y ∉ ball q R) : χ y = 0 :=
    χ.zero_of_le_dist (hχR.le.trans (le_of_not_gt fun h => hy (mem_ball.mpr h)))
  have hw : ContDiff ℝ 2 w := χ.contDiff.mul (hv.comp hΨ)
  have hwc : HasCompactSupport w := χ.hasCompactSupport.mul_right
  refine ⟨hw, hwc, ?_, ?_, ?_⟩
  · intro y hy
    by_cases hyR : y ∈ ball q R
    · have h := hboundary y hyR hy
      change χ y * v (Ψ y) = 0
      rw [heq' (frontier_subset_closure h), hzero _ h, mul_zero]
    · simp only [hχzero y hyR, zero_mul]
  · intro y hy
    have hyR : y ∈ ball q R :=
      ball_subset_ball (χ.rIn_lt_rOut.trans hχR).le hy.2
    change χ y * v (Ψ y) = u (Ψ y)
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy.2), one_mul, heq (hinside y hyR hy.1)]
  · refine iSup₂_le fun y hy => ?_
    change ENNReal.ofReal |w y| ≤ supNorm U u
    by_cases hyR : y ∈ ball q R
    · have hp := hinside y hyR hy
      have habs : |w y| ≤ |u (Ψ y)| := by
        change |χ y * v (Ψ y)| ≤ _
        rw [heq hp, abs_mul, abs_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
      exact (ENNReal.ofReal_le_ofReal habs).trans
        (le_iSup_of_le (Ψ y) (le_iSup_of_le hp le_rfl))
    · simp only [w, hχzero y hyR, zero_mul, abs_zero, ENNReal.ofReal_zero, zero_le]

end LatticeProb.Elliptic.HolderExtension
