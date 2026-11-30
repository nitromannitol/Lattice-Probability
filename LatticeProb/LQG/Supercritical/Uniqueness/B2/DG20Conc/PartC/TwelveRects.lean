/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCTwelveRects at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.SquareAround
import LatticeProb.LQG.Metric.Papers.DDDF.S6DiamGeo

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.DDDF

def partCDoublePrimeTwelveRect (j : Fin 12) : MarkedRect :=
  if h : j.val < 8 then partCDoublePrimeLongRect ⟨j.val, h⟩ else
    match j.val with
    | 8 => partCTopConnector
    | 9 => partCBottomConnector
    | 10 => partCLeftConnector
    | _ => partCRightConnector

theorem partC_twelve_rect_nonneg (j : Fin 12) :
    0 ≤ (partCDoublePrimeTwelveRect j).w ∧
      0 ≤ (partCDoublePrimeTwelveRect j).h := by
  fin_cases j <;>
    norm_num [partCDoublePrimeTwelveRect, partCDoublePrimeLongRect,
      partCTopConnector, partCBottomConnector,
      partCLeftConnector, partCRightConnector]

theorem partC_twelve_rect_len_ne_top {ξ : ℝ} {f : ℂ → ℝ}
    (hf : Continuous f) (j : Fin 12) :
    rectLen ξ f (partCDoublePrimeTwelveRect j) ≠ ⊤ :=
  rectLen_ne_top _ (partC_twelve_rect_nonneg j).1
    (partC_twelve_rect_nonneg j).2 hf

theorem partC_twelve_rect_near_paths {ξ : ℝ} {f : ℂ → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Fin 12 → ℝ → ℂ,
      ∀ j : Fin 12,
        AdmPath (partCDoublePrimeTwelveRect j).toSet
          (partCDoublePrimeTwelveRect j).side₁
          (partCDoublePrimeTwelveRect j).side₂ (p j) ∧
        lfppLen ξ f (p j) ≤
          rectLen ξ f (partCDoublePrimeTwelveRect j) + ENNReal.ofReal ε := by
  have hnear : ∀ j : Fin 12, ∃ p : ℝ → ℂ,
      AdmPath (partCDoublePrimeTwelveRect j).toSet
        (partCDoublePrimeTwelveRect j).side₁
        (partCDoublePrimeTwelveRect j).side₂ p ∧
      lfppLen ξ f p ≤
        rectLen ξ f (partCDoublePrimeTwelveRect j) + ENNReal.ofReal ε := by
    intro j
    exact S6D.exists_near (partC_twelve_rect_len_ne_top hf j) hε
  choose p hp using hnear
  exact ⟨p, hp⟩

end SupercriticalLQGUniqueness.B2.DG20Conc
