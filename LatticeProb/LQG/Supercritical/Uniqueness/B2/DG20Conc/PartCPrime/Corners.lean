/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCPrimeCorners at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartCPrime.Wide
import LatticeProb.LQG.Metric.Topo.RectCross

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.DDDF

theorem partC_prime_wide_corners
    {top bot left right : ℝ → ℂ}
    (htop : AdmPath (partCPrimeWideRect 0).toSet
      (partCPrimeWideRect 0).side₁ (partCPrimeWideRect 0).side₂ top)
    (hbot : AdmPath (partCPrimeWideRect 1).toSet
      (partCPrimeWideRect 1).side₁ (partCPrimeWideRect 1).side₂ bot)
    (hleft : AdmPath (partCPrimeWideRect 2).toSet
      (partCPrimeWideRect 2).side₁ (partCPrimeWideRect 2).side₂ left)
    (hright : AdmPath (partCPrimeWideRect 3).toSet
      (partCPrimeWideRect 3).side₁ (partCPrimeWideRect 3).side₂ right) :
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, top s = left t) ∧
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, top s = right t) ∧
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, bot s = left t) ∧
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, bot s = right t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hv_meet (H := partCPrimeWideRect 0) (V := partCPrimeWideRect 2)
    all_goals first | assumption | norm_num [partCPrimeWideRect]
  · apply hv_meet (H := partCPrimeWideRect 0) (V := partCPrimeWideRect 3)
    all_goals first | assumption | norm_num [partCPrimeWideRect]
  · apply hv_meet (H := partCPrimeWideRect 1) (V := partCPrimeWideRect 2)
    all_goals first | assumption | norm_num [partCPrimeWideRect]
  · apply hv_meet (H := partCPrimeWideRect 1) (V := partCPrimeWideRect 3)
    all_goals first | assumption | norm_num [partCPrimeWideRect]

end SupercriticalLQGUniqueness.B2.DG20Conc
