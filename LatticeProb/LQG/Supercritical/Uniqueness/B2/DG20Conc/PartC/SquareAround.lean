/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCSquareAround at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.PushCircuit
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.AllSides

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.LFPP LQGMetric.DDDF

theorem partC_four_wide_aroundDist_le {ξ : ℝ} {f : ℂ → ℝ}
    (hf : Continuous f) {top bot left right : ℝ → ℂ}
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
    (lfppContMetric ξ f hf).aroundDist partCDoublePrimeAround
      partCDoublePrimeInner partCDoublePrimeOuter ≤
      lfppLen ξ f top + lfppLen ξ f bot +
        lfppLen ξ f left + lfppLen ξ f right := by
  obtain ⟨γ, hp, hc, hm, hdeg, hlen⟩ :=
    partC_four_wide_closed_loop (ξ := ξ) (f := f) htop hbot hleft hright
  exact (partC_push_closed_loop_aroundDist_le hf hp hc hm hdeg).trans hlen

theorem partC_twelve_long_aroundDist_le {ξ : ℝ} {f : ℂ → ℝ}
    (hf : Continuous f)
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
    (lfppContMetric ξ f hf).aroundDist partCDoublePrimeAround
      partCDoublePrimeInner partCDoublePrimeOuter ≤
      (lfppLen ξ f (γ 0) + lfppLen ξ f δtop + lfppLen ξ f (γ 1)) +
      (lfppLen ξ f (γ 2) + lfppLen ξ f δbot + lfppLen ξ f (γ 3)) +
      (lfppLen ξ f (γ 4) + lfppLen ξ f δleft + lfppLen ξ f (γ 5)) +
      (lfppLen ξ f (γ 6) + lfppLen ξ f δright + lfppLen ξ f (γ 7)) := by
  obtain ⟨top, bot, left, right, hT, hB, hL, hR, hcT, hcB, hcL, hcR⟩ :=
    partC_four_wide_of_twelve_long γ δtop δbot δleft δright hγ htop hbot hleft hright
  calc
    _ ≤ lfppLen ξ f top + lfppLen ξ f bot +
        lfppLen ξ f left + lfppLen ξ f right :=
      partC_four_wide_aroundDist_le hf hT hB hL hR
    _ = (lfppLen ξ f top + lfppLen ξ f bot) +
        (lfppLen ξ f left + lfppLen ξ f right) := by ac_rfl
    _ ≤ ((lfppLen ξ f (γ 0) + lfppLen ξ f δtop + lfppLen ξ f (γ 1)) +
        (lfppLen ξ f (γ 2) + lfppLen ξ f δbot + lfppLen ξ f (γ 3))) +
        ((lfppLen ξ f (γ 4) + lfppLen ξ f δleft + lfppLen ξ f (γ 5)) +
        (lfppLen ξ f (γ 6) + lfppLen ξ f δright + lfppLen ξ f (γ 7))) :=
      add_le_add (add_le_add hcT hcB) (add_le_add hcL hcR)
    _ = _ := by ac_rfl

end SupercriticalLQGUniqueness.B2.DG20Conc
