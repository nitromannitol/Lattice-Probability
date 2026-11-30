/- The derivative of the uncentered flow is adapted from the private lemma
   hasDerivWithinAt_vShift in LatticeProb.LQG.QuantumZipper.Proofs.Loewner.ForwardODE. -/
import LatticeProb.LQG.QuantumZipper.Proofs.Loewner.CoreArc1
import Mathlib.Analysis.ODE.Gronwall

/-!
# A real forward solution excludes nearby swallowed points

A forward solution separated from zero on a compact time interval controls
nearby initial points by Grönwall's inequality. This applies to a surviving
real point and bounds its distance from the closed complex hull.
-/

noncomputable section

open Filter Set Metric MeasureTheory intervalIntegral

namespace QuantumZipper.Thm18Asm.LWFar

private theorem hasDerivWithinAt_forwardUncentered {W : ℝ → ℝ} {x : ℂ} {T : ℝ}
    {u : ℝ → ℂ} (hu : IsForwardSol W x T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => u s + (W s : ℂ)) (2 / u t) (Icc 0 T) t := by
  have hu_ne : ∀ s ∈ Icc (0 : ℝ) T, u s ≠ 0 := fun s hs => (hu.2 s hs).1
  have heq : ∀ s ∈ Icc (0 : ℝ) T, u s + (W s : ℂ) = x + ∫ r in (0 : ℝ)..s, 2 / u r := by
    intro s hs
    rw [(hu.2 s hs).2]
    ring
  have hc : ContinuousOn (fun s => (2 : ℂ) / u s) (Icc 0 T) :=
    ContinuousOn.div continuousOn_const hu.1 hu_ne
  have : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  have hi : IntervalIntegrable (fun s => (2 : ℂ) / u s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hc.mono (Icc_subset_Icc_right ht.2)
  have hd : HasDerivWithinAt (fun τ => ∫ r in (0 : ℝ)..τ, (2 : ℂ) / u r) (2 / u t)
      (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.const_add x).congr_of_mem heq ht

private theorem reciprocal_difference_norm_le {u v : ℂ} {m : ℝ} (hm : 0 < m)
    (hu : m ≤ ‖u‖) (hv : m / 2 ≤ ‖v‖) :
    ‖(2 : ℂ) / v - 2 / u‖ ≤ 4 / m ^ 2 * ‖v - u‖ := by
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hm.trans_le hu)
  have hv0 : v ≠ 0 := norm_pos_iff.1 ((half_pos hm).trans_le hv)
  have heq : (2 : ℂ) / v - 2 / u = 2 * (u - v) / (v * u) := by
    field_simp
  rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_two, norm_sub_rev]
  have hp : 0 < ‖v‖ * ‖u‖ := mul_pos (norm_pos_iff.2 hv0) (norm_pos_iff.2 hu0)
  have hden : m ^ 2 / 2 ≤ ‖v‖ * ‖u‖ := by
    nlinarith [mul_le_mul hv hu hm.le (norm_nonneg v)]
  calc
    _ ≤ (2 * ‖v - u‖) / (m ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by ring


/-- Forward solutions that stay away from zero depend Lipschitz continuously
on their initial points on a compact time interval. -/
theorem norm_sub_le_of_forwardSol {W : ℝ → ℝ} {x z : ℂ} {T m : ℝ}
    {u v : ℝ → ℂ} (hm : 0 < m) (hT : 0 ≤ T)
    (hu : IsForwardSol W x T u) (hv : IsForwardSol W z T v)
    (humin : ∀ t ∈ Ico 0 T, m ≤ ‖u t‖)
    (hvmin : ∀ t ∈ Ico 0 T, m / 2 ≤ ‖v t‖)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖v s - u s‖ ≤ ‖z - x‖ * Real.exp (4 / m ^ 2 * T) := by
  have hfx : v 0 - u 0 = z - x := by
    rw [(hv.2 0 ⟨le_rfl, hT⟩).2, (hu.2 0 ⟨le_rfl, hT⟩).2]
    simp only [intervalIntegral.integral_same, add_zero]
    ring
  have hderiv (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun r => v r - u r) (2 / v t - 2 / u t) (Ici t) t := by
    have htT : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have hd := (hasDerivWithinAt_forwardUncentered hv htT).sub
      (hasDerivWithinAt_forwardUncentered hu htT)
    have heq : (fun r => (v r + (W r : ℂ)) - (u r + (W r : ℂ))) =
        fun r => v r - u r := by
      funext r
      abel
    change HasDerivWithinAt (fun r => (v r + (W r : ℂ)) - (u r + (W r : ℂ)))
      _ _ _ at hd
    rw [heq] at hd
    exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hbound (t : ℝ) (ht : t ∈ Ico 0 T) : ‖(2 : ℂ) / v t - 2 / u t‖ ≤
      4 / m ^ 2 * ‖v t - u t‖ + 0 := by
    simpa only [add_zero] using reciprocal_difference_norm_le hm (humin t ht) (hvmin t ht)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := ‖z - x‖) (K := 4 / m ^ 2) (ε := 0) (hv.1.sub hu.1) hderiv
    (by change ‖v 0 - u 0‖ ≤ ‖z - x‖; rw [hfx]) hbound s hs
  rw [sub_zero, gronwallBound_of_K_ne_0 (by positivity)] at hgr
  simp only [zero_div, zero_mul, add_zero] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (by positivity))) (norm_nonneg _))

private theorem norm_sub_lt_half_of_forwardSol {W : ℝ → ℝ} {x z : ℂ} {T s m : ℝ}
    {u v : ℝ → ℂ} (hm : 0 < m) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hu : IsForwardSol W x T u) (hv : IsForwardSol W z s v)
    (humin : ∀ t ∈ Icc 0 T, m ≤ ‖u t‖)
    (hinit : ‖z - x‖ * Real.exp (4 / m ^ 2 * T) < m / 2) :
    ‖v s - u s‖ < m / 2 := by
  have hc : ContinuousOn (fun t => v t - u t) (Icc 0 s) :=
    hv.1.sub (hu.1.mono (Icc_subset_Icc_right hsT))
  by_contra! h
  let A : Set ℝ := {t | t ∈ Icc 0 s ∧ m / 2 ≤ ‖v t - u t‖}
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hc.norm) (fun _ ht => ht.1)
  obtain ⟨b, hbA, hmin⟩ := hA.exists_isLeast ⟨s, ⟨hs, le_rfl⟩, h⟩
  have hb : b ∈ Icc 0 s := hbA.1
  have hbT : b ≤ T := hb.2.trans hsT
  have hub (t : ℝ) (ht : t ∈ Ico 0 b) : m ≤ ‖u t‖ :=
    humin t ⟨ht.1, ht.2.le.trans hbT⟩
  have hvb (t : ℝ) (ht : t ∈ Ico 0 b) : m / 2 ≤ ‖v t‖ := by
    have hlt : ‖v t - u t‖ < m / 2 := by
      by_contra! hn
      exact (not_le_of_gt ht.2) (hmin ⟨⟨ht.1, ht.2.le.trans hb.2⟩, hn⟩)
    have htri := norm_add_le (u t - v t) (v t)
    rw [sub_add_cancel, norm_sub_rev] at htri
    linarith [hub t ht]
  have hgr := norm_sub_le_of_forwardSol hm hb.1
    (isForwardSol_restrict hu hb.1 hbT) (isForwardSol_restrict hv hb.1 hb.2)
    hub hvb (s := b) ⟨hb.1, le_rfl⟩
  have hle : ‖v b - u b‖ ≤ ‖z - x‖ * Real.exp (4 / m ^ 2 * T) :=
    hgr.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT (by positivity))) (norm_nonneg _))
  linarith [hbA.2, hle]

/-- The start of any forward solution on `[0,T]` lies outside the closure
of the forward hull at time `T`. This includes surviving real points. -/
theorem not_mem_closure_fwdHull_of_isForwardSol {W : ℝ → ℝ} (hW : Continuous W)
    {x : ℂ} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℂ} (hu : IsForwardSol W x T u) :
    x ∉ closure (fwdHull W T) := by
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hu.1.norm
  let m := ‖u a‖
  have hm : 0 < m := norm_pos_iff.2 (hu.2 a ha).1
  have hu_min : ∀ t ∈ Icc 0 T, m ≤ ‖u t‖ := fun t ht => hmin ht
  intro hxK
  obtain ⟨z, hzK, hd⟩ := Metric.mem_closure_iff.1 hxK
    (m / 2 / Real.exp (4 / m ^ 2 * T)) (by positivity)
  rw [dist_comm, dist_eq_norm, lt_div_iff₀ (Real.exp_pos _)] at hd
  obtain ⟨s, hs, hzD, hsmall⟩ := CoreArc.exists_small_of_mem_fwdHull hW hzK.1
    hT hzK (half_pos hm)
  obtain ⟨v, hv⟩ := exists_isForwardSol_of_not_mem_fwdHull hs.1 hzK.1 hzD
  rw [fwdMap_eq hW hzK.1 hv ⟨hs.1, le_rfl⟩] at hsmall
  have hgap := norm_sub_lt_half_of_forwardSol hm hs.1 hs.2.le hu hv hu_min hd
  have htri := norm_add_le (u s - v s) (v s)
  rw [sub_add_cancel, norm_sub_rev] at htri
  linarith [hu_min s ⟨hs.1, hs.2.le⟩]

end QuantumZipper.Thm18Asm.LWFar
