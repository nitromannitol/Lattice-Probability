import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWRealForwardFlow

/-!
# A global truncated real forward flow

A global choice of the bounded real Loewner flow agrees with every
finite-horizon solution. It agrees with the positive Loewner equation
on any interval where its centered coordinate stays above the cutoff.
-/

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped NNReal

namespace QuantumZipper.Thm18Asm.LWFar

open Classical in
/-- The uncentered real forward flow with drift `2 / max c (u - W)`. -/
def tamedRealUnc (W : ℝ → ℝ) (c x t : ℝ) : ℝ :=
  if h : Continuous W ∧ 0 < c then
    (exists_tamed_realFwdSol h.1 h.2 (le_max_right t 0) x).choose t
  else 0

/-- The centered real forward flow with drift truncated below `c`. -/
def tamedRealForward (W : ℝ → ℝ) (c x t : ℝ) : ℝ := tamedRealUnc W c x t - W t

private theorem tamedRealUnc_eq {W : ℝ → ℝ} (hW : Continuous W) {c x T : ℝ} (hc : 0 < c)
    {v : ℝ → ℝ} (hv0 : v 0 = x)
    (hv : ∀ s ∈ Icc 0 T, HasDerivWithinAt v (realFwdField W c s (v s)) (Icc 0 T) s) :
    EqOn (tamedRealUnc W c x) v (Icc 0 T) := by
  intro t ht
  rw [tamedRealUnc, dite_eq_left ⟨hW, hc⟩]
  let w := (exists_tamed_realFwdSol hW hc (le_max_right t 0) x).choose
  have hw := (exists_tamed_realFwdSol hW hc (le_max_right t 0) x).choose_spec
  have hsubW : Icc (0 : ℝ) t ⊆ Icc 0 (max t 0) := Icc_subset_Icc_right (le_max_left _ _)
  have hsubV : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hdw (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt w (realFwdField W c s (w s)) (Icc 0 t) s :=
    (hw.2 s (hsubW hs)).mono hsubW
  have hdv (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt v (realFwdField W c s (v s)) (Icc 0 t) s :=
    (hv s (hsubV hs)).mono hsubV
  have heq := ODE_solution_unique_of_mem_Icc_right (s := fun _ => Set.univ)
    (fun s _ => (lipschitz_realFwdField hc s).lipschitzOnWith)
    (fun s hs => (hdw s hs).continuousWithinAt)
    (fun s hs => (hdw s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (fun _ _ => mem_univ _)
    (fun s hs => (hdv s hs).continuousWithinAt)
    (fun s hs => (hdv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (fun _ _ => mem_univ _) (hw.1.trans hv0.symm)
  exact heq ⟨ht.1, le_rfl⟩

private theorem tamedRealUnc_deriv {W : ℝ → ℝ} (hW : Continuous W) {c x T : ℝ}
    (hc : 0 < c) (hT : 0 ≤ T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (tamedRealUnc W c x)
      (realFwdField W c t (tamedRealUnc W c x t)) (Icc 0 T) t := by
  obtain ⟨v, hv0, hv⟩ := exists_tamed_realFwdSol hW hc hT x
  have heq := tamedRealUnc_eq hW hc hv0 hv
  rw [heq ht]
  exact (hv t ht).congr_of_mem (fun _ hs => heq hs) ht

/-- The tamed coordinate equals the specified start when the driver
starts at zero. -/
theorem tamedRealForward_zero {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {c x : ℝ} (hc : 0 < c) : tamedRealForward W c x 0 = x := by
  have hu : tamedRealUnc W c x 0 = x := by
    unfold tamedRealUnc
    rw [dite_eq_left ⟨hW, hc⟩]
    exact (exists_tamed_realFwdSol hW hc (le_max_right 0 0) x).choose_spec.1
  rw [tamedRealForward, hu, hW0, sub_zero]

/-- A tamed real forward coordinate is continuous on every finite
nonnegative time interval. -/
theorem continuousOn_tamedRealForward {W : ℝ → ℝ} (hW : Continuous W) {c x T : ℝ}
    (hc : 0 < c) (hT : 0 ≤ T) : ContinuousOn (tamedRealForward W c x) (Icc 0 T) :=
  (show ContinuousOn (tamedRealUnc W c x) (Icc 0 T) from
    fun t ht => (tamedRealUnc_deriv hW hc hT t ht).continuousWithinAt).sub hW.continuousOn

/-- The centered tamed flow satisfies its integral equation on the
nonnegative time axis. -/
theorem tamedRealForward_integralEq {W : ℝ → ℝ} (hW : Continuous W) {c x t : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) :
    tamedRealForward W c x t = x - W t +
      ∫ s in (0 : ℝ)..t, 2 / max c (tamedRealForward W c x s) := by
  set v := tamedRealUnc W c x with hv
  have hv0 : v 0 = x := by
    rw [hv, tamedRealUnc, dite_eq_left ⟨hW, hc⟩]
    exact (exists_tamed_realFwdSol hW hc (le_max_right 0 0) x).choose_spec.1
  have hvd : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt v (realFwdField W c s (v s)) (Icc 0 t) s :=
    fun s hs => tamedRealUnc_deriv hW hc ht s hs
  have hvc : ContinuousOn v (Icc 0 t) := fun s hs => (hvd s hs).continuousWithinAt
  have hci : ContinuousOn (fun s => (2 : ℝ) / max c (tamedRealForward W c x s)) (Icc 0 t) :=
    continuousOn_const.div
      (continuous_max.comp_continuousOn (continuousOn_const.prodMk
        (continuousOn_tamedRealForward hW hc ht)))
      (fun _ _ => (hc.trans_le (le_max_left _ _)).ne')
  have hi : IntervalIntegrable (fun s => (2 : ℝ) / max c (tamedRealForward W c x s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le ht hvc
    (fun s hs => (hvd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hi
  change (∫ s in (0 : ℝ)..t, 2 / max c (tamedRealForward W c x s)) =
    v t - v 0 at hFTC
  rw [hv0] at hFTC
  change v t - W t = _
  linarith

/-- A truncated solution above the cutoff is a positive forward solution. -/
theorem isRealFwdSol_of_le_tamedRealForward {W : ℝ → ℝ} (hW : Continuous W)
    {c x T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    (hlow : ∀ t ∈ Icc 0 T, c ≤ tamedRealForward W c x t) :
    IsRealFwdSol W x T (tamedRealForward W c x) := by
  refine ⟨continuousOn_tamedRealForward hW hc hT, fun t ht => ⟨hc.trans_le (hlow t ht), ?_⟩⟩
  rw [tamedRealForward_integralEq hW hc ht.1]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  simp only [max_eq_right (hlow s (Icc_subset_Icc_right ht.2 hs))]

/-- A positive solution above the cutoff coincides with the truncated flow. -/
theorem IsRealFwdSol.eqOn_tamedRealForward {W : ℝ → ℝ} (hW : Continuous W)
    {c x T : ℝ} {u : ℝ → ℝ} (hc : 0 < c) (hT : 0 ≤ T) (hu : IsRealFwdSol W x T u)
    (hlow : ∀ t ∈ Icc 0 T, c ≤ u t) :
    EqOn (tamedRealForward W c x) u (Icc 0 T) := by
  have h0 := isRealFwdSol_zero hu hT
  have hv0 : u 0 + W 0 = x := by rw [h0]; ring
  have hvd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun t => u t + W t)
        (realFwdField W c s (u s + W s)) (Icc 0 T) s := by
    simpa only [realFwdField, add_sub_cancel_right, max_eq_right (hlow s hs)] using
      isRealFwdSol_hasDerivWithinAt hu hs
  intro t ht
  change tamedRealUnc W c x t - W t = u t
  rw [tamedRealUnc_eq hW hc hv0 hvd ht]
  exact add_sub_cancel_right _ _

/-- If the tamed coordinate falls below its cutoff, it first reaches the
cutoff on an interval where it is a positive real solution. -/
theorem exists_tamedRealForward_eq_cutoff {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {c x T : ℝ} (hc : 0 < c) (hcx : c < x) (hT : 0 ≤ T)
    (hsmall : ∃ t ∈ Icc 0 T, tamedRealForward W c x t < c) :
    ∃ t ∈ Icc 0 T, tamedRealForward W c x t = c ∧
      IsRealFwdSol W x t (tamedRealForward W c x) := by
  let u := tamedRealForward W c x
  have huc : ContinuousOn u (Icc 0 T) := continuousOn_tamedRealForward hW hc hT
  have hu0 : u 0 = x := tamedRealForward_zero hW hW0 hc
  have hcross (r : ℝ) (hr : r ∈ Icc 0 T) (hs : u r ≤ c) :
      ∃ t ∈ Icc 0 r, u t = c :=
    intermediate_value_Icc' hr.1 (huc.mono (Icc_subset_Icc_right hr.2))
      ⟨hs, by rw [hu0]; exact hcx.le⟩
  let S := {t ∈ Icc (0 : ℝ) T | u t = c}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq huc continuousOn_const) (fun _ ht => ht.1)
  obtain ⟨r, hr, hrsmall⟩ := hsmall
  obtain ⟨t, ht, htEq⟩ := hcross r hr hrsmall.le
  obtain ⟨s, hs, hmin⟩ := hS.exists_isLeast ⟨t, Icc_subset_Icc_right hr.2 ht, htEq⟩
  refine ⟨s, hs.1, hs.2, isRealFwdSol_of_le_tamedRealForward hW hc hs.1.1 ?_⟩
  intro q hq
  by_contra! hqsmall
  have hqlt : q < s := hq.2.lt_of_ne (fun h => hqsmall.ne (by simpa only [h] using hs.2))
  obtain ⟨r', hr', hrEq⟩ := hcross q (Icc_subset_Icc_right hs.1.2 hq) hqsmall.le
  exact (not_lt_of_ge (hmin ⟨Icc_subset_Icc_right (hq.2.trans hs.1.2) hr', hrEq⟩))
    (hr'.2.trans_lt hqlt)

/-- Existence through a time is preserved when the positive start increases. -/
theorem exists_isRealFwdSol_mono {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {x y T : ℝ} (hxy : x ≤ y) (hT : 0 ≤ T)
    (h : ∃ u, IsRealFwdSol W x T u) : ∃ v, IsRealFwdSol W y T v := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact h
  obtain ⟨u, hu⟩ := h
  obtain ⟨m, hm, hlow⟩ := exists_pos_le_isRealFwdSol hu hT
  let c := m / 2
  have hc : 0 < c := half_pos hm
  have hcx : c < x := (half_lt_self hm).trans_le (by
    have h0 := hlow 0 ⟨le_rfl, hT⟩
    rwa [isRealFwdSol_zero hu hT, hW0, sub_zero] at h0)
  refine ⟨_, isRealFwdSol_of_le_tamedRealForward hW hc hT ?_⟩
  intro t ht
  by_contra! hsmall
  obtain ⟨s, hs, hsEq, hsSol⟩ :=
    exists_tamedRealForward_eq_cutoff hW hW0 hc (hcx.trans hxy) hT ⟨t, ht, hsmall⟩
  have hlt := isRealFwdSol_lt hW hs.1 (isRealFwdSol_restrict hu hs.2) hsSol hxy
  rw [hsEq] at hlt
  exact (not_lt_of_ge ((half_le_self hm.le).trans (hlow s hs))) hlt

end QuantumZipper.Thm18Asm.LWFar
