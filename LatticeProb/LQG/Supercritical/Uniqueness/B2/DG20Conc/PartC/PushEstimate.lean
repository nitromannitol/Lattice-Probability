/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCPushEstimate at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.InwardPush
import Mathlib.Topology.MetricSpace.Pseudo.Basic

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter

namespace SupercriticalLQGUniqueness.B2.DG20Conc

 
theorem partC_inwardPush_sub_eq (d : ℝ) (z : ℂ) :
    partCInwardPush d z - z =
      (d * (5 - partCSquareNormSq z)) • (z - partCSquareCenter) := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.smul_re]
    change (1 / 2 + (1 + d * (5 - partCSquareNormSq z)) * partCSquareX z) - z.re =
      (d * (5 - partCSquareNormSq z)) * (z.re - 1 / 2)
    dsimp [partCSquareX]
    ring
  · simp only [Complex.sub_im, Complex.smul_im]
    change (1 / 2 + (1 + d * (5 - partCSquareNormSq z)) * partCSquareY z) - z.im =
      (d * (5 - partCSquareNormSq z)) * (z.im - 1 / 2)
    dsimp [partCSquareY]
    ring

 
theorem partC_inwardPush_dist_le {d : ℝ} (hd : 0 ≤ d)
    {z : ℂ} (hz : z ∈ partCDoublePrimeCross) :
    dist (partCInwardPush d z) z ≤ 30 * d := by
  obtain ⟨_, hrhi, _, hqhi⟩ := partC_closed_ring_radius z hz
  have hq0 : 0 ≤ partCSquareNormSq z := by
    unfold partCSquareNormSq
    positivity
  have hqmax : partCSquareNormSq z ≤ 25 / 2 := by nlinarith
  have hwabs : |5 - partCSquareNormSq z| ≤ 15 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hx : |partCSquareX z| ≤ 5 / 2 :=
    (le_max_left _ _).trans hrhi
  have hy : |partCSquareY z| ≤ 5 / 2 :=
    (le_max_right _ _).trans hrhi
  have hnorm : ‖z - partCSquareCenter‖ ≤ 4 := by
    have hsq : ‖z - partCSquareCenter‖ ^ 2 = partCSquareNormSq z := by
      simp [Complex.sq_norm, Complex.normSq_apply, partCSquareNormSq,
        partCSquareX, partCSquareY, partCSquareCenter]
      ring
    nlinarith [norm_nonneg (z - partCSquareCenter), hsq]
  rw [dist_eq_norm, partC_inwardPush_sub_eq, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg hd]
  have hm : |5 - partCSquareNormSq z| * ‖z - partCSquareCenter‖ ≤
      (15 / 2 : ℝ) * 4 :=
    mul_le_mul hwabs hnorm (norm_nonneg _) (by positivity)
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hm)]

 
end SupercriticalLQGUniqueness.B2.DG20Conc
