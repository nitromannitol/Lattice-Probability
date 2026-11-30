import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation

/-!
# Derivative interpolation on convex patches

A common interior ball gives short coordinate segments in any convex
patch that contains it. The constants depend only on the interior
radius and the outer bound.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- The value supremum and Hessian bound give a first derivative estimate
at any positive scale at most half the radius of an interior ball. -/
theorem abs_partialDeriv_le_of_convex_interior_ball {S : Set (E d)}
    (hopen : IsOpen S) (hconv : Convex ℝ S)
    {p : E d} {R D : ℝ} (hR : 0 < R) (hRS : closedBall p R ⊆ S)
    (hDS : ∀ x ∈ S, ‖x - p‖ ≤ D)
    {σ h : ℝ} (hh : 0 < h) (hhR : h ≤ R / 2)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 2 u S) (hun : c2HolderNorm σ S u < ⊤)
    (i : Fin d) {x : E d} (hx : x ∈ S) :
    |partialDeriv i u x| ≤ 2 * (supNorm S u).toReal / h +
      (d * (D / R + 1)) * h * (c2HolderNorm σ S u).toReal := by
  let α := h / R
  have hα : 0 < α := div_pos hh hR
  have hαR : α * R = h := div_mul_cancel₀ _ hR.ne'
  have hα₁ : α ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith)
  let ei : E d := Pi.single i 1
  have hei : ‖ei‖ = 1 := by simp [ei, Pi.norm_single]
  let z := (1 - α) • x + α • p
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) : z + t • ei ∈ S := by
    have htp : p + (t / α) • ei ∈ closedBall p R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hei, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 hα.le)]
      exact (div_le_iff₀ hα).mpr (by rw [mul_comm, hαR]; exact ht.2)
    have h := hconv hx (hRS htp) (show 0 ≤ 1 - α by linarith) hα.le (by ring : 1 - α + α = 1)
    have he : (1 - α) • x + α • (p + (t / α) • ei) = z + t • ei := by
      simp only [z, smul_add, smul_smul, mul_div_cancel₀ t hα.ne', add_assoc]
    rwa [he] at h
  obtain ⟨s, hs, hval⟩ := exists_partialDeriv_eq_forward_slope_of_mem_segment
    hopen i (hu.of_le (by norm_num)) hh hmem
  have hz : z ∈ S := by simpa only [zero_smul, add_zero] using hmem 0 ⟨le_rfl, hh.le⟩
  have hzh := hmem h ⟨hh.le, le_rfl⟩
  have hzs := hmem s (Ioo_subset_Icc_self hs)
  have hsup : supNorm S u < ⊤ := supNorm_le_c2HolderNorm.trans_lt hun
  let M := (supNorm S u).toReal
  let N := (c2HolderNorm σ S u).toReal
  have hstep : |partialDeriv i u (z + s • ei)| ≤ 2 * M / h := by
    rw [hval, abs_div, abs_of_pos hh]
    apply (div_le_div_iff_of_pos_right hh).mpr
    calc
      _ ≤ |u (z + h • ei)| + |u z| := abs_sub _ _
      _ ≤ M + M := add_le_add (abs_le_supNorm_toReal hsup hzh) (abs_le_supNorm_toReal hsup hz)
      _ = 2 * M := by ring
  have hdist : ‖x - (z + s • ei)‖ ≤ (D / R + 1) * h := by
    have he : x - (z + s • ei) = α • (x - p) + (-s) • ei := by
      ext j
      simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα, abs_neg,
      abs_of_pos hs.1, hei, mul_one]
    calc
      _ ≤ α * D + h := add_le_add (mul_le_mul_of_nonneg_left (hDS x hx) hα.le) hs.2.le
      _ = _ := by dsimp [α]; ring
  have hcomp := (abs_sub_partialDeriv_le_of_convex hopen hconv hu hun i hx hzs).trans
    (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ (d : ℝ) * N))
  calc
    _ ≤ |partialDeriv i u x - partialDeriv i u (z + s • ei)| +
        |partialDeriv i u (z + s • ei)| := by
      simpa only [sub_add_cancel] using abs_add_le
        (partialDeriv i u x - partialDeriv i u (z + s • ei)) (partialDeriv i u (z + s • ei))
    _ ≤ (d * N) * ((D / R + 1) * h) + 2 * M / h := add_le_add hcomp hstep
    _ = _ := by ring

end LatticeProb.Elliptic.HolderExtension
