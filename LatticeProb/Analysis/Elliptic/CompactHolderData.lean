import LatticeProb.Analysis.Elliptic.HolderInteriorCutoff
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

/-- A three times continuously differentiable compactly supported function
has finite second-order Hölder norm. -/
theorem c2HolderNorm_lt_top_of_contDiff_three_compactSupport {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 3 u) (huc : HasCompactSupport u) :
    c2HolderNorm σ univ u < ⊤ := by
  have hfirst (i : Fin d) : ContDiff ℝ 2 (partialDeriv i u) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hfirstc (i : Fin d) : HasCompactSupport (partialDeriv i u) :=
    HolderExtension.InteriorCutoff.hasCompactSupport_partialDeriv i huc
  have hsecond (i j : Fin d) :
      c0HolderNorm σ univ (secondPartial i j u) < ⊤ := by
    have heq : secondPartial i j u = partialDeriv i (partialDeriv j u) :=
      funext (secondPartial_eq_fderiv_partialDeriv (hu.of_le (by norm_num)) i j)
    rw [heq]
    exact c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ'
      (((hfirst j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      (HolderExtension.InteriorCutoff.hasCompactSupport_partialDeriv i (hfirstc j))
  have h0 : supNorm univ u < ⊤ := le_self_add.trans_lt
    (c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ' (hu.of_le (by norm_num)) huc)
  have h1 (i : Fin d) : supNorm univ (partialDeriv i u) < ⊤ := le_self_add.trans_lt
    (c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ'
      ((hfirst i).of_le (by norm_num)) (hfirstc i))
  simp only [c2HolderNorm, ENNReal.add_lt_top]
  refine ⟨⟨⟨h0, ENNReal.sum_lt_top.mpr fun i _ => h1 i⟩,
    ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => le_self_add.trans_lt (hsecond i j)⟩,
    ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => le_add_self.trans_lt (hsecond i j)⟩

end LatticeProb.Elliptic
