import LatticeProb.Analysis.Schauder.CompactSchauderEstimate

/-!
# The whole-space estimate in coordinate Hölder norms
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic
open scoped ENNReal

variable {d : ℕ}

/-- The compact-support Schauder estimate with extended-nonnegative norm bounds. -/
theorem exists_c2HolderNorm_univ_le_of_compactSupport {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 u → HasCompactSupport u →
      c2HolderNorm σ univ u ≤
        ENNReal.ofReal C * (supNorm univ u + c0HolderNorm σ univ (laplacian u)) := by
  obtain ⟨C, hC, hest⟩ := exists_c2HolderNorm_le_of_compactSupport (d := d) hσ hσ'
  refine ⟨C, hC, ?_⟩
  intro u hu huc
  by_cases hM : supNorm univ u < ⊤
  · by_cases hF : c0HolderNorm σ univ (laplacian u) < ⊤
    · let M := (supNorm univ u).toReal
      let H := (c0HolderNorm σ univ (laplacian u)).toReal
      have hM₀ : 0 ≤ M := ENNReal.toReal_nonneg
      have hH₀ : 0 ≤ H := ENNReal.toReal_nonneg
      have h := hest u hu huc M H hM₀ hH₀
        (fun x => abs_le_supNorm_toReal hM (mem_univ x))
        (fun x y => (abs_sub_le_holderSeminorm_toReal hF (mem_univ x) (mem_univ y)).trans
          (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hF.ne le_add_self)
            (Real.rpow_nonneg (LatticeProb.Euclidean.Lattice.radius_nonneg _) _)))
      simpa only [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add hM₀ hH₀, M, H,
        ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_toReal hF.ne] using h
    · have h : c0HolderNorm σ univ (laplacian u) = ⊤ := top_le_iff.mp (le_of_not_gt hF)
      rw [h, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
      exact le_top
  · have h : supNorm univ u = ⊤ := top_le_iff.mp (le_of_not_gt hM)
    rw [h, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top

end LatticeProb.Analysis.Schauder
