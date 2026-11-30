import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hölder increments from boundary growth of the gradient

Move two points radially inward before joining them. Gradient growth
of order `(1 - ‖x‖) ^ (σ - 1)` is integrable along each radial segment.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric MeasureTheory
open scoped Interval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem norm_sub_smul_inward_le {f : E → F} {σ A : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hA : 0 ≤ A) (hf : ContDiffOn ℝ 1 f (ball 0 1))
    (hgrad : ∀ z ∈ ball (0 : E) 1, ‖fderiv ℝ f z‖ ≤ A * (1 - ‖z‖) ^ (σ - 1))
    {x : E} (hx : x ∈ ball 0 1) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ‖f ((1 - t) • x) - f x‖ ≤ (A / σ) * t ^ σ := by
  have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
  let p (s : ℝ) := (1 - s) • x
  have hpC : Continuous p := by dsimp [p]; fun_prop
  have hpnorm (s : ℝ) (hs : s ∈ Icc 0 t) : ‖p s‖ = (1 - s) * ‖x‖ := by
    rw [show p s = (1 - s) • x from rfl, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hs.2.trans ht'.le))]
  have hp (s : ℝ) (hs : s ∈ Icc 0 t) : p s ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right, hpnorm s hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1)).trans_lt hx'
  let D (s : ℝ) := fderiv ℝ f (p s) (-x)
  have hDC : ContinuousOn D (Icc 0 t) :=
    (((hf.fderiv_of_isOpen (m := 0) isOpen_ball (by norm_num)).continuousOn).comp
      hpC.continuousOn hp).clm_apply continuousOn_const
  have hz : IntervalIntegrable D volume 0 t := ContinuousOn.intervalIntegrable_of_Icc ht.le hDC
  have hg : ∫ s in 0..t, D s = f (p t) - f x := by
    have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (f ∘ p) (D s) s := by
      have hq : HasDerivAt p (-x) s := by
        simpa [p] using ((hasDerivAt_id' s).const_sub 1).smul_const x
      exact ((hf.contDiffAt (isOpen_ball.mem_nhds (hp s (Ioo_subset_Icc_self hs)))).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt s hq
    simpa only [Function.comp_apply, p, sub_zero, one_smul] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le (hf.continuousOn.comp hpC.continuousOn hp) hd hz
  have hpow : -1 < σ - 1 := by linarith
  have hdom : IntervalIntegrable (fun s : ℝ => A * s ^ (σ - 1)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' hpow).const_mul A
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖D s‖ ≤ A * s ^ (σ - 1) := by
    have hs' := Ioo_subset_Icc_self hs
    have hr : s ≤ 1 - ‖p s‖ := by
      rw [hpnorm s hs']
      have h := mul_le_of_le_one_right (sub_nonneg.mpr (hs.2.trans ht').le) hx'.le
      linarith
    calc
      ‖D s‖ ≤ ‖fderiv ℝ f (p s)‖ * ‖-x‖ := (fderiv ℝ f (p s)).le_opNorm _
      _ ≤ ‖fderiv ℝ f (p s)‖ := mul_le_of_le_one_right (norm_nonneg _) (by simpa using hx'.le)
      _ ≤ A * (1 - ‖p s‖) ^ (σ - 1) := hgrad _ (hp s hs')
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs.1 hr (sub_nonpos.mpr hσ'.le)) hA
  calc
    ‖f ((1 - t) • x) - f x‖ = ‖∫ s in 0..t, D s‖ := by rw [hg]
    _ ≤ ∫ s in 0..t, ‖D s‖ := intervalIntegral.norm_integral_le_integral_norm ht.le
    _ ≤ ∫ s in 0..t, A * s ^ (σ - 1) :=
      intervalIntegral.integral_mono_on_of_le_Ioo ht.le hz.norm hdom hbound
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hpow),
        sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero]
      ring

/-- The classical gradient growth bound at the boundary of the unit ball
implies Hölder increments on the ball. -/
theorem norm_sub_le_rpow_of_ball_gradient_bound {f : E → F} {σ A : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hA : 0 ≤ A) (hf : ContDiffOn ℝ 1 f (ball 0 1))
    (hgrad : ∀ z ∈ ball (0 : E) 1, ‖fderiv ℝ f z‖ ≤ A * (1 - ‖z‖) ^ (σ - 1))
    {x y : E} (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    ‖f x - f y‖ ≤ A * (2 / σ + 2) * ‖x - y‖ ^ σ := by
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hσ.ne']
  have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hy
  let r := ‖x - y‖
  let t := r / 2
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hr' : r < 2 := (norm_sub_le x y).trans_lt (by linarith)
  have ht : 0 < t := half_pos hr
  have ht' : t < 1 := by dsimp [t]; linarith
  have ht₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
  let X := (1 - t) • x
  let Y := (1 - t) • y
  have hradial (z : E) (hz : z ∈ ball 0 1) :
      ‖f ((1 - t) • z) - f z‖ ≤ (A / σ) * r ^ σ :=
    (norm_sub_smul_inward_le hσ hσ' hA hf hgrad hz ht ht').trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le (by dsimp [t]; linarith) hσ.le) (by positivity))
  let S := closedBall (0 : E) (1 - t)
  have hSub : S ⊆ ball 0 1 := closedBall_subset_ball (sub_lt_self _ ht)
  have hin (z : E) (hz : ‖z‖ ≤ 1) : (1 - t) • z ∈ S := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht₀]
    exact mul_le_of_le_one_right ht₀ hz
  have hD (z : E) (hz : z ∈ S) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (isOpen_ball.mem_nhds (hSub hz))).differentiableAt (by norm_num)
  have hbound (z : E) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ A * t ^ (σ - 1) :=
    (hgrad z (hSub hz)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht (by linarith [mem_closedBall_zero_iff.mp hz])
        (sub_nonpos.mpr hσ'.le)) hA)
  have hxy' : ‖X - Y‖ ≤ r := by
    dsimp [X, Y]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht₀]
    exact mul_le_of_le_one_left hr.le (sub_le_self _ ht.le)
  have hcentral : ‖f X - f Y‖ ≤ 2 * A * r ^ σ := by
    have h := (convex_closedBall (0 : E) (1 - t)).norm_image_sub_le_of_norm_fderiv_le
      hD hbound (hin y hy'.le) (hin x hx'.le)
    calc
      _ ≤ A * t ^ (σ - 1) * r := h.trans (mul_le_mul_of_nonneg_left hxy' (by positivity))
      _ = 2 * A * t ^ σ := by
        rw [Real.rpow_sub_one ht.ne', show r = 2 * t by dsimp [t]; ring]
        field_simp
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ht.le (by dsimp [t]; linarith) hσ.le) (by positivity)
  have htriangle : ‖f x - f y‖ ≤ ‖f X - f x‖ + ‖f X - f Y‖ + ‖f Y - f y‖ := by
    simpa only [dist_eq_norm, norm_sub_rev (f x) (f X)] using
      (dist_triangle (f x) (f Y) (f y)).trans
        (add_le_add (dist_triangle (f x) (f X) (f Y)) le_rfl)
  calc
    _ ≤ (A / σ) * r ^ σ + 2 * A * r ^ σ + (A / σ) * r ^ σ :=
      htriangle.trans (add_le_add (add_le_add (hradial x hx) hcentral) (hradial y hy))
    _ = _ := by ring

end LatticeProb.Analysis.Schauder
