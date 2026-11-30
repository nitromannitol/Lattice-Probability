import LatticeProb.Analysis.Elliptic.Dirichlet
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# The Euclidean unit ball as a smooth coordinate domain
-/

namespace LatticeProb.Elliptic

open Set Metric LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}

/-- Switching to the Euclidean norm identifies the coordinate unit ball with a metric ball. -/
theorem radius_lt_one_eq_preimage_ball :
    {x : Fin d → ℝ | radius x < 1} =
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm ⁻¹'
        ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext x
  change radius x < 1 ↔ _
  rw [mem_preimage, mem_ball_zero_iff, radius_norm]
  rfl

/-- The closure of the coordinate unit ball corresponds to the Euclidean closed ball. -/
theorem closure_radius_lt_one_eq_preimage_closedBall :
    closure {x : Fin d → ℝ | radius x < 1} =
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm ⁻¹'
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  let e := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.toHomeomorph
  rw [radius_lt_one_eq_preimage_ball]
  change closure (e ⁻¹' ball 0 1) = e ⁻¹' closedBall 0 1
  rw [← e.preimage_closure, closure_ball _ one_ne_zero]

/-- The boundary of the coordinate unit ball corresponds to the Euclidean unit sphere. -/
theorem frontier_radius_lt_one_eq_preimage_sphere :
    frontier {x : Fin d → ℝ | radius x < 1} =
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm ⁻¹'
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  let e := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.toHomeomorph
  rw [radius_lt_one_eq_preimage_ball]
  change frontier (e ⁻¹' ball 0 1) = e ⁻¹' sphere 0 1
  rw [← e.preimage_frontier, frontier_ball _ one_ne_zero]

/-- The Euclidean unit ball satisfies the defining-function hypotheses for the Dirichlet estimates. -/
theorem isC2HolderDomain_euclidean_unitBall (σ : ℝ) :
    IsC2HolderDomain σ {x : Fin d → ℝ | radius x < 1} := by
  let U : Set (Fin d → ℝ) := {x | radius x < 1}
  let e := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm
  have hU : U = e ⁻¹' ball 0 1 := radius_lt_one_eq_preimage_ball
  have hopen : IsOpen U := by rw [hU]; exact isOpen_ball.preimage e.continuous
  have hconv : Convex ℝ U := by
    rw [hU]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).linear_preimage e.toLinearMap
  have hzero : (0 : Fin d → ℝ) ∈ U := by
    rw [hU]
    simpa only [mem_preimage, map_zero] using (mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin d))) zero_lt_one)
  have hbounded : Bornology.IsBounded U := by
    apply (isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1)).subset
    intro x hx
    exact mem_closedBall_zero_iff.mpr ((pi_norm_le_radius x).trans hx.le)
  let ρ (x : Fin d → ℝ) := -1 + (1 : ℝ) * ∑ i, x i ^ 2
  have hρ : ContDiff ℝ 2 ρ := by dsimp [ρ]; fun_prop
  refine ⟨hopen, hconv.isConnected ⟨0, hzero⟩, hbounded, ρ, hρ, ?_, ?_, ?_⟩
  · intro R
    let M := max 1 R
    have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
    have hMr (x : Fin d → ℝ) (hx : radius x < R) : radius x ≤ M :=
      hx.le.trans (le_max_right _ _)
    have hr (x : Fin d → ℝ) : radius x ^ 2 = ∑ i, x i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h₀ (x : Fin d → ℝ) (hx : radius x < R) : |ρ x| ≤ 1 + M ^ 2 := by
      dsimp only [ρ]
      rw [one_mul, ← hr]
      refine (abs_add_le (-1 : ℝ) (radius x ^ 2)).trans ?_
      rw [abs_neg, abs_one, abs_of_nonneg (sq_nonneg _)]
      exact add_le_add le_rfl (pow_le_pow_left₀ (radius_nonneg _) (hMr x hx) 2)
    have h₁ (i : Fin d) (x : Fin d → ℝ) (hx : radius x < R) : |partialDeriv i ρ x| ≤ 2 * M := by
      rw [partialDeriv_affine_sum_sq, mul_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left ((abs_coord_le_radius x i).trans (hMr x hx)) (by norm_num)
    have h₂ (i j : Fin d) (x : Fin d → ℝ) : secondPartial i j ρ x = if i = j then 2 else 0 := by
      simpa only [ρ, one_mul, mul_one] using secondPartial_affine_sum_sq (-1) 1 i j x
    refine (c2HolderNorm_le_of_bounds (B₂ := 2) (H := 0) h₀ h₁
      (fun i j x _ => ?_) (fun i j x _ y _ => ?_)).trans_lt ?_
    · rw [h₂]
      split <;> norm_num
    · rw [h₂, h₂, sub_self, abs_zero, zero_mul]
    · exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr
          ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩,
            ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩,
          ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩
  · ext x
    change radius x < 1 ↔ ρ x < 0
    dsimp only [ρ]
    rw [one_mul, ← show radius x ^ 2 = ∑ i, x i ^ 2 from
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    constructor
    · intro hx
      nlinarith [mul_pos (sub_pos.mpr hx) (add_pos_of_nonneg_of_pos (radius_nonneg x) zero_lt_one)]
    · intro hx
      by_contra hn
      have hn' : 1 ≤ radius x := le_of_not_gt hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (add_nonneg (radius_nonneg x) zero_le_one)]
  · intro x hx hdx
    have hcoord (i : Fin d) : x i = 0 := by
      have h := partialDeriv_affine_sum_sq (-1) 1 i x
      change partialDeriv i ρ x = _ at h
      rw [partialDeriv, hdx, zero_apply] at h
      linarith
    have hx₀ : x = 0 := funext hcoord
    rw [hx₀] at hx
    simp [ρ] at hx

end LatticeProb.Elliptic
