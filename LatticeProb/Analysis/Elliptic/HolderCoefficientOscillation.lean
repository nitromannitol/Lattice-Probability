import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# Hölder oscillation of a Lipschitz coefficient

On a shrinking ball, both the supremum and the Hölder seminorm of the
difference from the central value tend to zero. This controls the leading
coefficient error in flattened coordinates.
-/

namespace LatticeProb.Elliptic

open LatticeProb.Euclidean.Lattice (radius radius_nonneg)
open Set Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The norm of the coefficient difference is controlled by the radius and
its Lipschitz constant. -/
theorem c0HolderNorm_sub_const_le_of_lipschitzOnWith_ball {σ r R : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hr : 0 < r) (hrR : r ≤ R)
    {p : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (ball p R)) :
    c0HolderNorm σ (ball p r) (fun x => f x - f p) ≤
      ENNReal.ofReal ((L : ℝ) * r + (L : ℝ) * (2 * r) ^ (1 - σ)) := by
  have hp : p ∈ ball p R := mem_ball_self (hr.trans_le hrR)
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hsup : supNorm (ball p r) (fun x => f x - f p) ≤ ENNReal.ofReal ((L : ℝ) * r) := by
    apply supNorm_le_of_abs_bound
    intro x hx
    have hxp := hf.dist_le_mul x (ball_subset_ball hrR hx) p hp
    rw [Real.dist_eq] at hxp
    exact hxp.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le hL)
  have hh : holderSeminorm σ (ball p r) (fun x => f x - f p) ≤
      ENNReal.ofReal ((L : ℝ) * (2 * r) ^ (1 - σ)) := by
    apply holderSeminorm_le_of_increment_bound
    intro x hx y hy
    rw [sub_sub_sub_cancel_right]
    by_cases hxy : x = y
    · subst y
      simp [Real.zero_rpow hσ.ne', radius]
    have hdist : 0 < dist x y := dist_pos.mpr hxy
    have hdist' : dist x y ≤ 2 * r :=
      (dist_triangle_right x y p).trans (by linarith [mem_ball.mp hx, mem_ball.mp hy])
    have hrad : dist x y ≤ radius (x - y) := by
      rw [dist_eq_norm]
      exact pi_norm_le_radius _
    have hpow : dist x y = dist x y ^ (1 - σ) * dist x y ^ σ := by
      rw [← Real.rpow_add hdist, sub_add_cancel, Real.rpow_one]
    have hinc := hf.dist_le_mul x (ball_subset_ball hrR hx) y (ball_subset_ball hrR hy)
    rw [Real.dist_eq] at hinc
    calc
      |f x - f y| ≤ (L : ℝ) * dist x y := hinc
      _ = (L : ℝ) * dist x y ^ (1 - σ) * dist x y ^ σ := by
        rw [mul_assoc, ← hpow]
      _ ≤ (L : ℝ) * (2 * r) ^ (1 - σ) * radius (x - y) ^ σ := by
        gcongr
  unfold c0HolderNorm
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hsup hh

/-- For a fixed Lipschitz bound, the Hölder oscillation around the central
value becomes arbitrarily small on a sufficiently small ball. -/
theorem exists_c0HolderNorm_sub_const_le_of_lipschitzOnWith_ball {σ R : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hR : 0 < R)
    (p : Fin d → ℝ) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ (f : (Fin d → ℝ) → ℝ),
      LipschitzOnWith L f (ball p R) →
      c0HolderNorm σ (ball p r) (fun x => f x - f p) ≤ ENNReal.ofReal ε := by
  let G : ℝ → ℝ := fun r => (L : ℝ) * r + (L : ℝ) * (2 * r) ^ (1 - σ)
  have hpow : Continuous (fun t : ℝ => t ^ (1 - σ)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr hσ'.le)
  have hG : Continuous G := by
    exact (continuous_const.mul continuous_id).add
      (continuous_const.mul (hpow.comp (continuous_const.mul continuous_id)))
  have hG0 : G 0 = 0 := by
    simp [G, Real.zero_rpow (sub_ne_zero.mpr hσ'.ne')]
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := 0)) ε hε
  let r := min δ R / 2
  have hr : 0 < r := half_pos (lt_min hδ hR)
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_left δ R]
  have hrR : r ≤ R := by dsimp [r]; linarith [min_le_right δ R]
  refine ⟨r, hr, hrR, fun f hf => ?_⟩
  apply (c0HolderNorm_sub_const_le_of_lipschitzOnWith_ball hσ hσ' hr hrR hf).trans
  apply ENNReal.ofReal_le_ofReal
  have hdist : dist r 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ
  have h := hsmall hdist
  rw [hG0, Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h.le

end LatticeProb.Elliptic
