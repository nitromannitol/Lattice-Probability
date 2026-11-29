import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation

/-!
# Hölder bounds for compactly supported smooth data

A continuously differentiable compactly supported function is globally
Lipschitz and bounded, which gives a finite scalar Hölder norm.
-/

namespace LatticeProb.Elliptic

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A compactly supported (C^1) function has a finite global Hölder norm. -/
theorem c0HolderNorm_lt_top_of_contDiff_compactSupport {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) :
    c0HolderNorm σ univ u < ⊤ := by
  obtain ⟨M, hM⟩ := hu.continuous.bounded_above_of_compact_support huc
  have hderc : HasCompactSupport (fderiv ℝ u) := huc.fderiv ℝ
  obtain ⟨L, hL⟩ := (hu.continuous_fderiv (by norm_num)).bounded_above_of_compact_support hderc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let K : ℝ≥0 := ⟨L, hL₀⟩
  have hLip : LipschitzWith K u :=
    lipschitzWith_of_nnnorm_fderiv_le (hu.differentiable one_ne_zero) hL
  have hM' (x : Fin d → ℝ) : |u x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x
  have hrad (x y : Fin d → ℝ) : |u x - u y| ≤ L * radius (x - y) := by
    have h := hLip.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pi_norm_le_radius _) hL₀)
  unfold c0HolderNorm
  exact ENNReal.add_lt_top.mpr
    ⟨(supNorm_le_of_abs_bound fun x _ => hM' x).trans_lt ENNReal.ofReal_lt_top,
      (HolderExtension.holderSeminorm_le_of_abs_and_radius_lipschitz hσ hσ' zero_lt_one
        hM₀ hL₀ (fun x _ => hM' x) (fun x _ y _ => hrad x y)).trans_lt ENNReal.ofReal_lt_top⟩

end LatticeProb.Elliptic
