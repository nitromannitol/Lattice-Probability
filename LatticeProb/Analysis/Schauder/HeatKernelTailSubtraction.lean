import LatticeProb.Analysis.Schauder.KernelDef
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrable large-time heat kernel differences

Subtracting the spatially constant value of the heat kernel at the origin
gains one power of time decay. This gives an integrable large-time kernel
for the Newtonian potential in dimension two.
-/

namespace LatticeProb.Analysis.Schauder

open Set MeasureTheory Filter

variable {d : ℕ}

/-- The centered difference of the heat kernel gains a factor of (t^{-1}). -/
theorem abs_heatKernel_sub_center_le {t : ℝ} (ht : 0 < t) (z : Euc d) :
    |heatKernel d t z - heatKernel d t 0| ≤
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) * ‖z‖ ^ 2 / 4) * t ^ (-(d : ℝ) / 2 - 1) := by
  let a := -(d : ℝ) / 2
  let s := ‖z‖ ^ 2 / (4 * t)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hneg : Real.exp (-s) - 1 ≤ 0 :=
    sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hbound : |Real.exp (-s) - 1| ≤ s := by
    rw [abs_of_nonpos hneg]
    linarith [Real.add_one_le_exp (-s)]
  have hzero : heatKernel d t 0 = (4 * Real.pi * t) ^ a := by simp [heatKernel, a]
  have heq : heatKernel d t z = (4 * Real.pi * t) ^ a * Real.exp (-s) := by
    simp [heatKernel, a, s, neg_div]
  have hcoef : 0 ≤ (4 * Real.pi * t) ^ a := Real.rpow_nonneg (by positivity) _
  rw [heq, hzero, show (4 * Real.pi * t) ^ a * Real.exp (-s) - (4 * Real.pi * t) ^ a =
    (4 * Real.pi * t) ^ a * (Real.exp (-s) - 1) by ring, abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ (4 * Real.pi * t) ^ a * s := mul_le_mul_of_nonneg_left hbound hcoef
    _ = _ := by
      change (4 * Real.pi * t) ^ a * (‖z‖ ^ 2 / (4 * t)) =
        ((4 * Real.pi) ^ a * ‖z‖ ^ 2 / 4) * t ^ (a - 1)
      rw [Real.mul_rpow (by positivity) ht.le, Real.rpow_sub_one ht.ne']
      field_simp

/-- The difference has an absolutely integrable large-time tail in every
positive dimension. -/
theorem integrableOn_heatKernel_sub_center (hd : 0 < d) (z : Euc d) :
    IntegrableOn (fun t : ℝ => heatKernel d t z - heatKernel d t 0) (Ioi 1) := by
  let a := -(d : ℝ) / 2 - 1
  let A := (4 * Real.pi) ^ (-(d : ℝ) / 2) * ‖z‖ ^ 2 / 4
  have ha : a < -1 := by
    dsimp [a]
    linarith [(Nat.cast_pos.mpr hd : 0 < (d : ℝ))]
  have hdom : IntegrableOn (fun t : ℝ => A * t ^ a) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul A
  have hc (w : Euc d) : ContinuousOn (fun t : ℝ => heatKernel d t w) (Ioi 1) := by
    intro t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    have hA : ContinuousAt (fun s : ℝ => (4 * Real.pi * s) ^ (-(d : ℝ) / 2)) t :=
      (continuousAt_const.mul continuousAt_id).rpow_const (Or.inl (by positivity : 4 * Real.pi * t ≠ 0))
    have hB : ContinuousAt (fun s : ℝ => -‖w‖ ^ 2 / (4 * s)) t :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity : 4 * t ≠ 0)
    exact (hA.mul (Real.continuous_exp.continuousAt.comp hB)).continuousWithinAt
  refine hdom.mono' (((hc z).sub (hc 0)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact abs_heatKernel_sub_center_le (zero_lt_one.trans ht) z

end LatticeProb.Analysis.Schauder
