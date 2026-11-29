import LatticeProb.Analysis.Schauder.Continuum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Differentiating convolutions with a compactly supported factor

A continuous compactly supported factor permits differentiation of a convolution in the other,
continuously differentiable factor. The result is expressed in the original convolution variables.
-/

namespace LatticeProb.Analysis.Schauder

open MeasureTheory Set Metric Filter
open scoped Topology Pointwise

noncomputable section

variable {d : ℕ}

private theorem integrable_compact_fderiv_factor {K g : Euc d → ℝ}
    (hK : ContDiff ℝ 1 K) (hg : Continuous g) (hgc : HasCompactSupport g) (x : Euc d) :
    Integrable (fun z => g z • fderiv ℝ K (x - z)) := by
  have hc : Continuous (fun z => g z • fderiv ℝ K (x - z)) :=
    hg.smul ((hK.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
  exact hc.integrable_of_hasCompactSupport hgc.smul_right

private theorem hasFDerivAt_integral_compact_factor {K g : Euc d → ℝ}
    (hK : ContDiff ℝ 1 K) (hg : Continuous g) (hgc : HasCompactSupport g) (x : Euc d) :
    HasFDerivAt (fun w => ∫ z, g z * K (w - z))
      (∫ z, g z • fderiv ℝ K (x - z)) x := by
  have hcompact : IsCompact (closedBall x 1 - tsupport g) := by
    have heq : closedBall x 1 - tsupport g =
        (fun p : Euc d × Euc d => p.1 - p.2) '' (closedBall x 1 ×ˢ tsupport g) := by
      ext z
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
    rw [heq]
    exact ((isCompact_closedBall x 1).prod hgc.isCompact).image
      (continuous_fst.sub continuous_snd)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn
    (hK.continuous_fderiv one_ne_zero).continuousOn
  let B := max M 0
  have hbd : ∀ z w, w ∈ ball x 1 → ‖g z • fderiv ℝ K (w - z)‖ ≤ B * ‖g z‖ := by
    intro z w hw
    by_cases hz : z ∈ tsupport g
    · have hM' : ‖fderiv ℝ K (w - z)‖ ≤ B :=
        (hM _ ⟨w, ball_subset_closedBall hw, z, hz, rfl⟩).trans (le_max_left _ _)
      rw [norm_smul]
      calc ‖g z‖ * ‖fderiv ℝ K (w - z)‖ ≤ ‖g z‖ * B :=
            mul_le_mul_of_nonneg_left hM' (norm_nonneg _)
        _ = B * ‖g z‖ := mul_comm _ _
    · have hz0 : g z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp only [hz0, zero_smul, norm_zero, mul_zero, le_refl]
  have hvalue : Integrable (fun z => g z * K (x - z)) := by
    apply (hg.mul (hK.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    exact hgc.mul_right
  have hder := integrable_compact_fderiv_factor hK hg hgc x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w z => g z * K (w - z)) (F' := fun w z => g z • fderiv ℝ K (w - z))
    (bound := fun z => B * ‖g z‖) (ball_mem_nhds x zero_lt_one) ?_ hvalue
    hder.aestronglyMeasurable ?_ ?_ ?_
  · exact Eventually.of_forall fun w =>
      (hg.mul (hK.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun z w hw => hbd z w hw
  · exact (hg.integrable_of_hasCompactSupport hgc).norm.const_mul B
  · exact Eventually.of_forall fun z w _ => by
      have hk := ((hK.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp w
        ((hasFDerivAt_id w).sub (hasFDerivAt_const z w))).const_mul (g z)
      simpa using hk

/-- A convolution with a continuous compactly supported factor can be differentiated in its
continuously differentiable factor. -/
theorem hasFDerivAt_integral_comp_sub_mul_of_hasCompactSupport
    {K g : Euc d → ℝ} (hK : ContDiff ℝ 1 K)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : Euc d) :
    HasFDerivAt (fun x => ∫ y, K y * g (x - y))
      (∫ y, g (x - y) • fderiv ℝ K y) x := by
  have h := hasFDerivAt_integral_compact_factor hK hg hgc x
  have heq : (fun w => ∫ y, K y * g (w - y)) = fun w => ∫ z, g z * K (w - z) := by
    funext w
    rw [← integral_sub_left_eq_self (fun z => g z * K (w - z)) volume w]
    simp only [sub_sub_cancel, mul_comm]
  have hder : (∫ y, g (x - y) • fderiv ℝ K y) =
      ∫ z, g z • fderiv ℝ K (x - z) := by
    rw [← integral_sub_left_eq_self (fun z => g z • fderiv ℝ K (x - z)) volume x]
    simp only [sub_sub_cancel]
  rw [heq, hder]
  exact h

/-- The derivative of the convolution evaluated in a direction. -/
theorem fderiv_integral_comp_sub_mul_apply_of_hasCompactSupport
    {K g : Euc d → ℝ} (hK : ContDiff ℝ 1 K)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x v : Euc d) :
    fderiv ℝ (fun x => ∫ y, K y * g (x - y)) x v =
      ∫ y, fderiv ℝ K y v * g (x - y) := by
  have h := integrable_compact_fderiv_factor hK hg hgc x
  have h' : Integrable (fun y => g (x - y) • fderiv ℝ K y) := by
    simpa only [sub_sub_cancel] using h.comp_sub_left x
  rw [(hasFDerivAt_integral_comp_sub_mul_of_hasCompactSupport hK hg hgc x).fderiv,
    ContinuousLinearMap.integral_apply h']
  simp only [smul_apply, smul_eq_mul, mul_comm]

end
end LatticeProb.Analysis.Schauder
