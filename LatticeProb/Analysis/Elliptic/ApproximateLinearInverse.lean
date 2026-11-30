import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Surjectivity from a contracting residual

For an operator with an a priori estimate, the range is closed. An
approximate solution that contracts each residual then forces the range
to have zero distance from every datum.
-/

namespace LatticeProb.Elliptic

open Set Metric
open scoped NNReal

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An a priori lower bound and a residual reduction by one half imply surjectivity. -/
theorem surjective_of_norm_le_and_residual_half (L : X →L[ℝ] Y)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖x‖ ≤ C * ‖L x‖)
    (hstep : ∀ y, ∃ x, ‖y - L x‖ ≤ (1 / 2 : ℝ) * ‖y‖) : Function.Surjective L := by
  let K : ℝ≥0 := ⟨C, hC⟩
  have hL : AntilipschitzWith K L :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hbound (x - y)
  have hclosed : IsClosed (range L) := hL.isClosed_range L.uniformContinuous
  have hR : (range L).Nonempty := ⟨L 0, 0, rfl⟩
  intro y
  have hd : infDist y (range L) = 0 := by
    by_contra hne
    let D := infDist y (range L)
    have hD : 0 < D := lt_of_le_of_ne infDist_nonneg (Ne.symm hne)
    obtain ⟨z, ⟨x, rfl⟩, hdist⟩ := (infDist_lt_iff hR).mp (show D < 2 * D by linarith)
    obtain ⟨w, hw⟩ := hstep (y - L x)
    have hw' : D ≤ ‖y - (L x + L w)‖ := by
      simpa only [dist_eq_norm, map_add] using
        (infDist_le_dist_of_mem (x := y) (s := range L) (mem_range_self (x + w)))
    rw [dist_eq_norm] at hdist
    rw [← sub_sub] at hw'
    linarith
  have hy := (mem_closure_iff_infDist_zero hR).mpr hd
  rwa [hclosed.closure_eq] at hy

end LatticeProb.Elliptic
