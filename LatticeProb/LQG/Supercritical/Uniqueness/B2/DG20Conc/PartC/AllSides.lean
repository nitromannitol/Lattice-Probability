/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCAllSides at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.TopBridge
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.BottomBridge
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.LeftBridge
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.RightBridge

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.LFPP LQGMetric.DDDF

 
theorem partC_four_wide_of_twelve_long {ξ : ℝ} {f : ℂ → ℝ}
    (γ : Fin 8 → ℝ → ℂ) (δtop δbot δleft δright : ℝ → ℂ)
    (hγ : ∀ j : Fin 8,
      AdmPath (partCDoublePrimeLongRect j).toSet
        (partCDoublePrimeLongRect j).side₁
        (partCDoublePrimeLongRect j).side₂ (γ j))
    (htop : AdmPath partCTopConnector.toSet
      partCTopConnector.side₁ partCTopConnector.side₂ δtop)
    (hbot : AdmPath partCBottomConnector.toSet
      partCBottomConnector.side₁ partCBottomConnector.side₂ δbot)
    (hleft : AdmPath partCLeftConnector.toSet
      partCLeftConnector.side₁ partCLeftConnector.side₂ δleft)
    (hright : AdmPath partCRightConnector.toSet
      partCRightConnector.side₁ partCRightConnector.side₂ δright) :
    ∃ top bot left right : ℝ → ℂ,
      AdmPath (partCDoublePrimeWideRect 0).toSet
        (partCDoublePrimeWideRect 0).side₁
        (partCDoublePrimeWideRect 0).side₂ top ∧
      AdmPath (partCDoublePrimeWideRect 1).toSet
        (partCDoublePrimeWideRect 1).side₁
        (partCDoublePrimeWideRect 1).side₂ bot ∧
      AdmPath (partCDoublePrimeWideRect 2).toSet
        (partCDoublePrimeWideRect 2).side₁
        (partCDoublePrimeWideRect 2).side₂ left ∧
      AdmPath (partCDoublePrimeWideRect 3).toSet
        (partCDoublePrimeWideRect 3).side₁
        (partCDoublePrimeWideRect 3).side₂ right ∧
      lfppLen ξ f top ≤ lfppLen ξ f (γ 0) + lfppLen ξ f δtop + lfppLen ξ f (γ 1) ∧
      lfppLen ξ f bot ≤ lfppLen ξ f (γ 2) + lfppLen ξ f δbot + lfppLen ξ f (γ 3) ∧
      lfppLen ξ f left ≤ lfppLen ξ f (γ 4) + lfppLen ξ f δleft + lfppLen ξ f (γ 5) ∧
      lfppLen ξ f right ≤ lfppLen ξ f (γ 6) + lfppLen ξ f δright + lfppLen ξ f (γ 7) := by
  obtain ⟨top, _, _, hT, hTc⟩ := partC_top_side_bridge_wide (hγ 0) (hγ 1) htop
  obtain ⟨bot, hB, hBc⟩ := partC_bottom_side_bridge_wide (hγ 2) (hγ 3) hbot
  obtain ⟨left, hL, hLc⟩ := partC_left_side_bridge_wide (hγ 4) (hγ 5) hleft
  obtain ⟨right, hR, hRc⟩ := partC_right_side_bridge_wide (hγ 6) (hγ 7) hright
  exact ⟨top, bot, left, right, hT, hB, hL, hR, hTc, hBc, hLc, hRc⟩

end SupercriticalLQGUniqueness.B2.DG20Conc
