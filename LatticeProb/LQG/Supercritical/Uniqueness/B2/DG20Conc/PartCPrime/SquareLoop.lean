/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCPrimeSquareLoop at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.SquareWinding
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.Glue4LFPP
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartCPrime.Ball
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.PushDegree

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set QuantumZipper.CA.Topo

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.LFPP LQGMetric.DDDF

 


theorem partC_four_prime_wide_open_loop {ξ : ℝ} {f : ℂ → ℝ}
    {top bot left right : ℝ → ℂ}
    (htop : AdmPath (partCPrimeWideRect 0).toSet
      (partCPrimeWideRect 0).side₁
      (partCPrimeWideRect 0).side₂ top)
    (hbot : AdmPath (partCPrimeWideRect 1).toSet
      (partCPrimeWideRect 1).side₁
      (partCPrimeWideRect 1).side₂ bot)
    (hleft : AdmPath (partCPrimeWideRect 2).toSet
      (partCPrimeWideRect 2).side₁
      (partCPrimeWideRect 2).side₂ left)
    (hright : AdmPath (partCPrimeWideRect 3).toSet
      (partCPrimeWideRect 3).side₁
      (partCPrimeWideRect 3).side₂ right) :
    ∃ γ : ℝ → ℂ,
      ∃ hp : IsPiecewiseC1Path γ (γ 0) (γ 1),
      ∃ _hc : γ 0 = γ 1,
      ∃ hm : MapsTo γ (Icc (0 : ℝ) 1) partCPrimeAround,
      (∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) partCPrimeCenter < 1) ∧
      loopDeg
        ⟨fun u : unitInterval => γ u - partCPrimeCenter,
          (hp.continuousOn.comp_continuous continuous_subtype_val
            (fun u => u.2)).sub continuous_const⟩
        (by
          intro u hz
          exact (hm u.2).2 ((sub_eq_zero.mp hz) ▸ partC_prime_center_mem)) = 1 ∧
      lfppLen ξ f γ ≤ lfppLen ξ f top + lfppLen ξ f bot +
        lfppLen ξ f left + lfppLen ξ f right := by
  obtain ⟨sTL, hsTL, tTL, htTL, eTL⟩ :=
    (partC_prime_wide_corners htop hbot hleft hright).1
  obtain ⟨sTR, hsTR, tTR, htTR, eTR⟩ :=
    (partC_prime_wide_corners htop hbot hleft hright).2.1
  obtain ⟨sBL, hsBL, tBL, htBL, eBL⟩ :=
    (partC_prime_wide_corners htop hbot hleft hright).2.2.1
  obtain ⟨sBR, hsBR, tBR, htBR, eBR⟩ :=
    (partC_prime_wide_corners htop hbot hleft hright).2.2.2
  obtain ⟨_, _, _, _, htp, htm⟩ := htop
  obtain ⟨_, _, _, _, hbp, hbm⟩ := hbot
  obtain ⟨_, _, _, _, hlp, hlm⟩ := hleft
  obtain ⟨_, _, _, _, hrp, hrm⟩ := hright
  let g₀ := Strong.seg top sTR sTL
  let g₁ := Strong.seg left tTL tBL
  let g₂ := Strong.seg bot sBL sBR
  let g₃ := Strong.seg right tBR tTR
  have h01 : g₀ 1 = g₁ 0 := by simpa [g₀, g₁] using eTL
  have h12 : g₁ 1 = g₂ 0 := by simpa [g₁, g₂] using eBL.symm
  have h23 : g₂ 1 = g₃ 0 := by simpa [g₂, g₃] using eBR
  have h30 : g₃ 1 = g₀ 0 := by simpa [g₃, g₀] using eTR.symm
  have hp₀ := partC_strong_seg_piecewise htp hsTR hsTL
  have hp₁ := partC_strong_seg_piecewise hlp htTL htBL
  have hp₂ := partC_strong_seg_piecewise hbp hsBL hsBR
  have hp₃ := partC_strong_seg_piecewise hrp htBR htTR
  have hm₀ : MapsTo g₀ (Icc (0 : ℝ) 1) (partCPrimeWideRect 0).toSet :=
    Strong.mapsTo_seg htm hsTR hsTL
  have hm₁ : MapsTo g₁ (Icc (0 : ℝ) 1) (partCPrimeWideRect 2).toSet :=
    Strong.mapsTo_seg hlm htTL htBL
  have hm₂ : MapsTo g₂ (Icc (0 : ℝ) 1) (partCPrimeWideRect 1).toSet :=
    Strong.mapsTo_seg hbm hsBL hsBR
  have hm₃ : MapsTo g₃ (Icc (0 : ℝ) 1) (partCPrimeWideRect 3).toSet :=
    Strong.mapsTo_seg hrm htBR htTR
  have hupper : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (g₀ t - partCPrimeCenter).im := by
    intro t ht
    have h := hm₀ ht
    norm_num [partCPrimeWideRect, MarkedRect.toSet,
      Complex.mem_reProdIm] at h
    simp only [Complex.sub_im, partCPrimeCenter] at *
    linarith [h.2.1]
  have hleft : ∀ t ∈ Icc (0 : ℝ) 1, (g₁ t - partCPrimeCenter).re < 0 := by
    intro t ht
    have h := hm₁ ht
    norm_num [partCPrimeWideRect, MarkedRect.toSet,
      Complex.mem_reProdIm] at h
    simp only [Complex.sub_re, partCPrimeCenter] at *
    linarith [h.1.2]
  have hbottom : ∀ t ∈ Icc (0 : ℝ) 1, (g₂ t - partCPrimeCenter).im < 0 := by
    intro t ht
    have h := hm₂ ht
    norm_num [partCPrimeWideRect, MarkedRect.toSet,
      Complex.mem_reProdIm] at h
    simp only [Complex.sub_im, partCPrimeCenter] at *
    linarith [h.2.2]
  have hright : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (g₃ t - partCPrimeCenter).re := by
    intro t ht
    have h := hm₃ ht
    norm_num [partCPrimeWideRect, MarkedRect.toSet,
      Complex.mem_reProdIm] at h
    simp only [Complex.sub_re, partCPrimeCenter] at *
    linarith [h.1.1]
  let γ := partCConcat4 g₀ g₁ g₂ g₃
  have hγ0 : γ 0 = g₀ 0 := by norm_num [γ, partCConcat4, concatPath]
  have hγ1 : γ 1 = g₃ 1 := by norm_num [γ, partCConcat4, concatPath]
  have hp : IsPiecewiseC1Path γ (γ 0) (γ 1) := by
    have hp₁' : IsPiecewiseC1Path g₁ (g₀ 1) (g₁ 1) := by
      rw [h01]
      simpa [g₁] using hp₁
    have hp₂' : IsPiecewiseC1Path g₂ (g₁ 1) (g₂ 1) := by
      rw [h12]
      simpa [g₂] using hp₂
    have hp₃' : IsPiecewiseC1Path g₃ (g₂ 1) (g₃ 1) := by
      rw [h23]
      simpa [g₃] using hp₃
    have hp₀' : IsPiecewiseC1Path g₀ (g₀ 0) (g₀ 1) := by
      simpa [g₀] using hp₀
    have h : IsPiecewiseC1Path γ (g₀ 0) (g₃ 1) :=
      partC_concat4_piecewise hp₀' hp₁' hp₂' hp₃'
    rwa [hγ0, hγ1]
  have hc : γ 0 = γ 1 := by
    rw [hγ0, hγ1]
    exact h30.symm
  have hm : MapsTo γ (Icc (0 : ℝ) 1) partCPrimeAround :=
    partC_concat4_mapsTo
      (fun t ht => partC_prime_wide_subset 0 (hm₀ ht))
      (fun t ht => partC_prime_wide_subset 2 (hm₁ ht))
      (fun t ht => partC_prime_wide_subset 1 (hm₂ ht))
      (fun t ht => partC_prime_wide_subset 3 (hm₃ ht))
  have hball : ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ t) partCPrimeCenter < 1 := by
    have hmap : MapsTo γ (Icc (0 : ℝ) 1)
        {z : ℂ | dist z partCPrimeCenter < 1} :=
      partC_concat4_mapsTo
        (fun t ht => partC_prime_wide_ball 0 (hm₀ ht))
        (fun t ht => partC_prime_wide_ball 2 (hm₁ ht))
        (fun t ht => partC_prime_wide_ball 1 (hm₂ ht))
        (fun t ht => partC_prime_wide_ball 3 (hm₃ ht))
    exact hmap
  have hstrong := partC_four_side_winding partCPrimeCenter g₀ g₁ g₂ g₃
    hp₀.continuousOn hp₁.continuousOn hp₂.continuousOn hp₃.continuousOn
    hupper hleft hbottom hright h01 h12 h23 h30
  have hγdeg : loopDeg
      ⟨fun u : unitInterval => γ u - partCPrimeCenter,
        (hp.continuousOn.comp_continuous continuous_subtype_val
          (fun u => u.2)).sub continuous_const⟩
      (by
        intro u hz
        exact (hm u.2).2 ((sub_eq_zero.mp hz) ▸ partC_prime_center_mem)) = 1 := by
    convert hstrong using 1
    congr 1
    ext u
    exact congrArg (fun z : ℂ => z - partCPrimeCenter)
      (partC_concat4_eq_strong_glue4 g₀ g₁ g₂ g₃ u.2)
  have hlen : lfppLen ξ f γ ≤ lfppLen ξ f top + lfppLen ξ f bot +
      lfppLen ξ f left + lfppLen ξ f right := by
    rw [show lfppLen ξ f γ = lfppLen ξ f g₀ + lfppLen ξ f g₁ +
      lfppLen ξ f g₂ + lfppLen ξ f g₃ from partC_concat4_length h01 h12 h23]
    have h₀ := partC_strong_seg_len_le (ξ := ξ) (f := f) top hsTR hsTL
    have h₁ := partC_strong_seg_len_le (ξ := ξ) (f := f) left htTL htBL
    have h₂ := partC_strong_seg_len_le (ξ := ξ) (f := f) bot hsBL hsBR
    have h₃ := partC_strong_seg_len_le (ξ := ξ) (f := f) right htBR htTR
    exact (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃).trans_eq (by ac_rfl)
  exact ⟨γ, hp, hc, hm, hball, hγdeg, hlen⟩

end SupercriticalLQGUniqueness.B2.DG20Conc
