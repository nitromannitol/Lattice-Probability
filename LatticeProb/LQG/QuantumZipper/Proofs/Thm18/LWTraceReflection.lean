import LatticeProb.LQG.QuantumZipper.Proofs.RS.TraceMain

/-!
# Reflection of the Loewner trace

Reflection across the imaginary axis changes the sign of the driving
function. The identity holds at every time with a radial limit.
-/

noncomputable section

open Set Filter Complex MeasureTheory intervalIntegral
open scoped Topology NNReal ComplexConjugate

namespace QuantumZipper.Thm18Asm.LWFar

private theorem revMap_reflect {W : ℝ → ℝ} (hW : Continuous W)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ H) :
    revMap (fun s => -W s) t (-conj z) = -conj (revMap W t z) := by
  obtain ⟨u, hu⟩ := exists_isReverseSol W hW z hz t ht
  have hr : IsReverseSol (fun s => -W s) (-conj z) t (fun s => -conj (u s)) := by
    refine ⟨(continuous_conj.comp_continuousOn hu.1).neg, fun s hs => ⟨?_, ?_⟩⟩
    · simpa only [neg_im, conj_im, neg_neg] using (hu.2 s hs).1
    have heq :
        (∫ r in (0 : ℝ)..s, (2 : ℂ) / -conj (u r)) =
          -conj (∫ r in (0 : ℝ)..s, (2 : ℂ) / u r) := by
      rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro r _
      simp only [div_neg, map_div₀, map_ofNat]
    change -conj (u s) = -conj z - ((-W s : ℝ) : ℂ) -
      ∫ r in (0 : ℝ)..s, (2 : ℂ) / -conj (u r)
    rw [(hu.2 s hs).2, heq]
    simp only [map_sub, conj_ofReal, ofReal_neg]
    ring
  rw [revMap_eq (fun s => -W s) hW.neg _ ht le_rfl hr, revMap_eq W hW _ ht le_rfl hu]

/-- The reflected inverse forward map agrees along the imaginary axis
with the inverse map of the sign-reversed driver. -/
theorem fwdMapInv_mul_I_reflect {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : 0 < y) :
    fwdMapInv (fun s => -W s) t (y * I) = -conj (fwdMapInv W t (y * I)) := by
  have hyH : (y : ℂ) * I ∈ H := by simpa [H, mul_im] using hy
  rw [UnzipInvariance.fwdMapInv_eq_revMap_timeRev (fun s => -W s) hW.neg (by simp [hW0]) ht hyH,
    UnzipInvariance.fwdMapInv_eq_revMap_timeRev W hW hW0 ht hyH]
  have hV : Continuous fun s => W (t - s) - W t := by fun_prop
  have he : (fun s => -W (t - s) - -W t) = fun s => -(W (t - s) - W t) := by
    funext s
    ring
  have hi : -conj ((y : ℂ) * I) = y * I := by simp
  rw [he]
  simpa only [hi] using revMap_reflect hV ht hyH

/-- Reflection of a trace at a time where its inverse map has a radial limit. -/
theorem trace_reflect_of_tendsto {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {t : ℝ} (ht : 0 ≤ t)
    (h : Tendsto (fun y : ℝ => fwdMapInv W t (y * I)) (𝓝[>] 0) (𝓝 (trace W t))) :
    trace (fun s => -W s) t = -conj (trace W t) := by
  have hr : Tendsto (fun y : ℝ => fwdMapInv (fun s => -W s) t (y * I))
      (𝓝[>] 0) (𝓝 (-conj (trace W t))) := by
    refine ((continuous_conj.neg.tendsto (trace W t)).comp h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (fwdMapInv_mul_I_reflect hW hW0 ht (show 0 < y from hy)).symm
  exact hr.limUnder_eq

end QuantumZipper.Thm18Asm.LWFar
