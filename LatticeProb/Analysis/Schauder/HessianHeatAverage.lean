import LatticeProb.Analysis.Schauder.BoundedDerivsCompact
import LatticeProb.Analysis.Schauder.CommutedHeat
import LatticeProb.Analysis.Schauder.DuhamelHolder
import LatticeProb.Analysis.Schauder.HeatApproxId
import LatticeProb.Analysis.Schauder.HeatAverageDeriv
import LatticeProb.Analysis.Schauder.HeatEquation
import LatticeProb.Analysis.Schauder.HolderKernelCancellation
import LatticeProb.Analysis.Schauder.KernelChainIntegrable
import LatticeProb.Analysis.Schauder.PsiBound

/-!
# Heat averages of a compactly supported Hessian

Their derivative in time is a second heat-kernel derivative acting on
the Laplacian. Cancellation bounds its size near the initial time.
-/

namespace LatticeProb.Analysis.Schauder

open Filter MeasureTheory Topology

noncomputable section

variable {d : ℕ}

/-- The heat average of a second directional derivative. -/
def hessianHeatAverage (u : Euc d → ℝ) (a b : Euc d) (t : ℝ) (x : Euc d) : ℝ :=
  ∫ y, heatKernel d t y * dirDeriv a (dirDeriv b u) (x - y)

/-- The time derivative of the heat average is the second kernel derivative convolved
with the Laplacian of the function. -/
theorem hasDerivAt_hessianHeatAverage {u : Euc d → ℝ} (hu : BoundedDerivs 2 u)
    (a b x : Euc d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => hessianHeatAverage u a b s x)
      (∫ y, dirDeriv a (dirDeriv b (heatKernel d t)) y * laplacianSum u (x - y)) t := by
  have hab : BoundedDerivs 0 (dirDeriv a (dirDeriv b u)) := (hu.dirDeriv b).dirDeriv a
  obtain ⟨M, hM⟩ := hab.exists_abs_le
  have h := hasDerivAt_integral_heatKernel_mul hab.continuous hM x ht
  have hcomm := integral_laplacianSum_heatKernel_mul_comp_sub ht hu
    (integrable_dirDeriv_three_heatKernel ht) (integrable_dirDeriv_four_heatKernel ht) x a b
  simp_rw [laplacianSum_heatKernel ht] at hcomm
  exact hcomm ▸ h

/-- The heat average converges to the Hessian entry as time tends to zero. -/
theorem tendsto_hessianHeatAverage {u : Euc d → ℝ} (hu : BoundedDerivs 2 u)
    (a b x : Euc d) :
    Tendsto (fun t => hessianHeatAverage u a b t x) (𝓝[>] (0 : ℝ))
      (𝓝 (dirDeriv a (dirDeriv b u) x)) := by
  have hab : BoundedDerivs 0 (dirDeriv a (dirDeriv b u)) := (hu.dirDeriv b).dirDeriv a
  obtain ⟨M, hM⟩ := hab.exists_abs_le
  exact tendsto_integral_heatKernel_mul hab.continuous hM x

/-- At time one the heat average of a Hessian entry is bounded using only the supremum
of the original function. -/
theorem abs_hessianHeatAverage_one_le {u : Euc d → ℝ} (hu : BoundedDerivs 2 u)
    {M : ℝ} (hM : 0 ≤ M) (huM : ∀ x, |u x| ≤ M) {a b : Euc d}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (x : Euc d) :
    |hessianHeatAverage u a b 1 x| ≤ (2 ^ ((d : ℝ) / 2) + 1) * M := by
  unfold hessianHeatAverage
  have hK : ContDiff ℝ 2 (heatKernel d 1) := (contDiff_heatKernel 1).of_le (by simp)
  rw [integral_mul_dirDeriv_dirDeriv_comp_sub hK (integrable_heatKernel one_pos)
    (integrable_dirDeriv_heatKernel one_pos)
    (integrable_dirDeriv_dirDeriv_heatKernel one_pos) hu x a b]
  let K := dirDeriv b (dirDeriv a (heatKernel d 1))
  have hint : Integrable (fun y => M * |K y|) :=
    (integrable_dirDeriv_dirDeriv_heatKernel one_pos a b).abs.const_mul M
  have hpoint (y : Euc d) : ‖K y * u (x - y)‖ ≤ M * |K y| := by
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (huM (x - y)) (abs_nonneg _)
  have hL1 := integral_abs_dirDeriv_dirDeriv_heatKernel_le (d := d) one_pos a b
  have hab : ‖a‖ * ‖b‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, M * |K y| := norm_integral_le_of_norm_le hint (Eventually.of_forall hpoint)
    _ = M * ∫ y, |K y| := integral_const_mul _ _
    _ ≤ M * ((2 ^ ((d : ℝ) / 2) + 1) * ‖a‖ * ‖b‖ / 1) :=
      mul_le_mul_of_nonneg_left hL1 hM
    _ = M * (2 ^ ((d : ℝ) / 2) + 1) * (‖a‖ * ‖b‖) := by ring
    _ ≤ M * (2 ^ ((d : ℝ) / 2) + 1) * 1 :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    _ = _ := by rw [mul_one, mul_comm]

/-- The pointwise Hessian bound for a twice differentiable function with compact support and
globally Hölder Laplacian. -/
theorem abs_dirDeriv_two_le_of_holder_laplacian {u : Euc d → ℝ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) {σ M H : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (huM : ∀ x, |u x| ≤ M)
    (hinc : ∀ x y, |laplacianSum u (x - y) - laplacianSum u x| ≤ H * ‖y‖ ^ σ)
    {a b : Euc d} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (x : Euc d) :
    |dirDeriv a (dirDeriv b u) x| ≤
      (2 ^ ((d : ℝ) / 2) + 1) * M + 32 * 2 ^ ((d : ℝ) / 2) * H / (σ / 2) := by
  have hw := boundedDerivs_of_hasCompactSupport hu huc
  obtain ⟨hlap, N, hN⟩ := continuous_and_exists_abs_le_laplacianSum hw
  have hD := abs_sub_limit_le_of_hasDerivAt_le_rpow (a := 32 * 2 ^ ((d : ℝ) / 2) * H)
    (half_pos hσ) one_pos (fun _ ht => hasDerivAt_hessianHeatAverage hw a b x ht)
    (fun t ht => abs_integral_dirDeriv_two_mul_comp_sub_le_of_holder
      hσ.le hσ' hH ht.1 hlap hN hinc x ha hb)
    (tendsto_hessianHeatAverage hw a b x)
  rw [Real.one_rpow, mul_one] at hD
  have hpoint := abs_hessianHeatAverage_one_le hw hM huM ha hb x
  calc
    |dirDeriv a (dirDeriv b u) x|
        ≤ |hessianHeatAverage u a b 1 x| +
          |hessianHeatAverage u a b 1 x - dirDeriv a (dirDeriv b u) x| := by
      have h := abs_sub_le (dirDeriv a (dirDeriv b u) x) (hessianHeatAverage u a b 1 x) 0
      simpa only [sub_zero, abs_sub_comm (dirDeriv a (dirDeriv b u) x), add_comm] using h
    _ ≤ _ := add_le_add hpoint hD

end
end LatticeProb.Analysis.Schauder
