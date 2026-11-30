/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCLeftConnector at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartCDoublePrime.Connector

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.DDDF

def partCLeftConnector : MarkedRect := ⟨-3, 0, 3, 1, true⟩
def partCLeftConnectorMiddle : MarkedRect := ⟨-2, 0, 1, 1, true⟩

theorem partC_left_connector_middle {δ : ℝ → ℂ}
    (hδ : AdmPath partCLeftConnector.toSet
      partCLeftConnector.side₁ partCLeftConnector.side₂ δ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      AdmPath partCLeftConnectorMiddle.toSet
        partCLeftConnectorMiddle.side₁ partCLeftConnectorMiddle.side₂
        (LFPP.subPath δ a b) ∧
      (LFPP.subPath δ a b) '' Icc (0 : ℝ) 1 ⊆ partCDoublePrimeCross := by
  obtain ⟨z, hz, w, hw, hδp, hδU⟩ := hδ
  have hδ0 : (δ 0).re = -3 := by
    rw [hδp.source]
    norm_num [partCLeftConnector, MarkedRect.side₁,
      Complex.mem_reProdIm] at hz
    exact hz.1
  have hδ1 : (δ 1).re = 0 := by
    rw [hδp.target]
    norm_num [partCLeftConnector, MarkedRect.side₂,
      Complex.mem_reProdIm] at hw
    exact hw.1
  obtain ⟨a, b, ha0, hab, hb1, ha, hb, hmid⟩ :=
    RectCross.exists_sub_crossing zero_le_one
      (Complex.continuous_re.comp_continuousOn hδp.continuousOn)
      (by norm_num : (-2 : ℝ) ≤ -1)
      (by linarith : (δ 0).re ≤ -2)
      (by linarith : -1 ≤ (δ 1).re)
  have hab' : a < b := by
    by_contra h
    have heq : a = b := le_antisymm hab (le_of_not_gt h)
    rw [heq] at ha
    linarith
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1,
      (b - a) * t + a ∈ Icc a b := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2]
  have hδrect : ∀ t ∈ Icc a b,
      δ t ∈ partCLeftConnectorMiddle.toSet := by
    intro t ht
    have hfull := hδU t (Icc_subset_Icc ha0 hb1 ht)
    have hhorizontal := hmid t ht
    norm_num [partCLeftConnectorMiddle, partCLeftConnector,
      MarkedRect.toSet, Complex.mem_reProdIm] at hfull hhorizontal ⊢
    exact ⟨hhorizontal, hfull.2⟩
  have hmiddle : AdmPath partCLeftConnectorMiddle.toSet
      partCLeftConnectorMiddle.side₁ partCLeftConnectorMiddle.side₂
      (LFPP.subPath δ a b) := by
    refine ⟨δ a, ?_, δ b, ?_,
      LFPP.isPiecewiseC1Path_subPath hδp ha0 hab' hb1, ?_⟩
    · have h := hδrect a ⟨le_rfl, hab⟩
      norm_num [partCLeftConnectorMiddle, MarkedRect.side₁,
        MarkedRect.toSet, Complex.mem_reProdIm] at h ⊢
      exact ⟨ha, h.2⟩
    · have h := hδrect b ⟨hab, le_rfl⟩
      norm_num [partCLeftConnectorMiddle, MarkedRect.side₂,
        MarkedRect.toSet, Complex.mem_reProdIm] at h ⊢
      exact ⟨hb, h.2⟩
    · intro t ht
      exact hδrect _ (hsub t ht)
  refine ⟨a, b, ha0, hab', hb1, hmiddle, ?_⟩
  rintro x ⟨t, ht, rfl⟩
  exact (partC_double_prime_long_rect_subset (4 : Fin 8))
    (by
      have h := hδrect _ (hsub t ht)
      norm_num [partCLeftConnectorMiddle, partCDoublePrimeLongRect,
        LFPP.subPath, MarkedRect.toSet, Complex.mem_reProdIm] at h ⊢
      exact ⟨h.1, ⟨by linarith [h.2.1], h.2.2⟩⟩)

theorem partC_left_connector_meets_both
    {γ₀ γ₁ δ : ℝ → ℂ}
    (hγ₀ : AdmPath (partCDoublePrimeLongRect 4).toSet
      (partCDoublePrimeLongRect 4).side₁
      (partCDoublePrimeLongRect 4).side₂ γ₀)
    (hγ₁ : AdmPath (partCDoublePrimeLongRect 5).toSet
      (partCDoublePrimeLongRect 5).side₁
      (partCDoublePrimeLongRect 5).side₂ γ₁)
    (hδ : AdmPath partCLeftConnector.toSet
      partCLeftConnector.side₁ partCLeftConnector.side₂ δ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      (LFPP.subPath δ a b) '' Icc (0 : ℝ) 1 ⊆ partCDoublePrimeCross ∧
      (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        γ₀ s = LFPP.subPath δ a b t) ∧
      (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        γ₁ s = LFPP.subPath δ a b t) := by
  obtain ⟨a, b, ha0, hab, hb1, hmid, hring⟩ :=
    partC_left_connector_middle hδ
  have hmeet₀ : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      γ₀ s = LFPP.subPath δ a b t := by
    have h : ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
        LFPP.subPath δ a b t = γ₀ s := by
      apply hv_meet (H := partCLeftConnectorMiddle)
        (V := partCDoublePrimeLongRect 4)
      all_goals first | assumption | norm_num [partCLeftConnectorMiddle,
        partCDoublePrimeLongRect]
    obtain ⟨t, ht, s, hs, m⟩ := h
    exact ⟨s, hs, t, ht, m.symm⟩
  have hmeet₁ : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      γ₁ s = LFPP.subPath δ a b t := by
    have h : ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
        LFPP.subPath δ a b t = γ₁ s := by
      apply hv_meet (H := partCLeftConnectorMiddle)
        (V := partCDoublePrimeLongRect 5)
      all_goals first | assumption | norm_num [partCLeftConnectorMiddle,
        partCDoublePrimeLongRect]
    obtain ⟨t, ht, s, hs, m⟩ := h
    exact ⟨s, hs, t, ht, m.symm⟩
  exact ⟨a, b, ha0, hab, hb1, hring, hmeet₀, hmeet₁⟩

end SupercriticalLQGUniqueness.B2.DG20Conc
