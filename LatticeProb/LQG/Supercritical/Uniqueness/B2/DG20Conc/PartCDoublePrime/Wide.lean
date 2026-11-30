/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCDoublePrimeWide at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.Annuli
import LatticeProb.LQG.Metric.Papers.DDDF.P18S1Geom
import LatticeProb.LQG.Metric.Papers.DDDF.T20CCross

 








set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.DDDF

 
def partCDoublePrimeWideRect (j : Fin 4) : MarkedRect :=
  match j.val with
  | 0 => ⟨-2, 2, 5, 1, true⟩
  | 1 => ⟨-2, -2, 5, 1, true⟩
  | 2 => ⟨-2, -2, 1, 5, false⟩
  | _ => ⟨2, -2, 1, 5, false⟩

 
theorem partC_double_prime_wide_rect_subset (j : Fin 4) :
    (partCDoublePrimeWideRect j).toSet ⊆ partCDoublePrimeCross := by
  have hinner : interior partCInnerCluster =
      Ioo (-1 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 2 := by
    simp [partCInnerCluster, Complex.interior_reProdIm, interior_Icc]
  intro z hz
  fin_cases j <;>
    simp only [partCDoublePrimeWideRect, MarkedRect.toSet, partCDoublePrimeCross,
      partCOuterCluster, hinner, Complex.mem_reProdIm, mem_sdiff, mem_Icc,
      mem_Ioo] at hz ⊢ <;>
    rcases hz with ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩⟩
  all_goals
    constructor
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · intro h
      rcases h with ⟨⟨_, _⟩, ⟨_, _⟩⟩
      linarith

 

theorem partC_double_prime_wide_corners
    {top bot left right : ℝ → ℂ}
    (htop : AdmPath (partCDoublePrimeWideRect 0).toSet
      (partCDoublePrimeWideRect 0).side₁
      (partCDoublePrimeWideRect 0).side₂ top)
    (hbot : AdmPath (partCDoublePrimeWideRect 1).toSet
      (partCDoublePrimeWideRect 1).side₁
      (partCDoublePrimeWideRect 1).side₂ bot)
    (hleft : AdmPath (partCDoublePrimeWideRect 2).toSet
      (partCDoublePrimeWideRect 2).side₁
      (partCDoublePrimeWideRect 2).side₂ left)
    (hright : AdmPath (partCDoublePrimeWideRect 3).toSet
      (partCDoublePrimeWideRect 3).side₁
      (partCDoublePrimeWideRect 3).side₂ right) :
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, top s = left t) ∧
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, top s = right t) ∧
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, bot s = left t) ∧
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, bot s = right t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hv_meet (H := partCDoublePrimeWideRect 0)
      (V := partCDoublePrimeWideRect 2)
    all_goals first | assumption | norm_num [partCDoublePrimeWideRect]
  · apply hv_meet (H := partCDoublePrimeWideRect 0)
      (V := partCDoublePrimeWideRect 3)
    all_goals first | assumption | norm_num [partCDoublePrimeWideRect]
  · apply hv_meet (H := partCDoublePrimeWideRect 1)
      (V := partCDoublePrimeWideRect 2)
    all_goals first | assumption | norm_num [partCDoublePrimeWideRect]
  · apply hv_meet (H := partCDoublePrimeWideRect 1)
      (V := partCDoublePrimeWideRect 3)
    all_goals first | assumption | norm_num [partCDoublePrimeWideRect]

end SupercriticalLQGUniqueness.B2.DG20Conc
