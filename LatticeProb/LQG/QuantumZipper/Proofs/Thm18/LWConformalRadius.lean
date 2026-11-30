/- Adapted from Leonardo Bonanno's lean-formalizations
   (https://github.com/leobon12/lean-formalizations), modules
   QuantumZipper.Proofs.RS.GenerationBasic and QuantumZipper.Proofs.RS.OnePointFinalKoebe
   at commit fdb5cad. -/
import LatticeProb.LQG.QuantumZipper.Proofs.RS.KoebeLoewnerTime
import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.ForwardClock
import LatticeProb.LQG.QuantumZipper.Proofs.Complex.KoebeHalfPlane

/-!
# Forward conformal radius and the Loewner hull

Koebe's estimate bounds the forward conformal radius by the distance to the
complement of the unbounded Loewner domain. The result is deterministic and
applies before the marked point is swallowed.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.RS QuantumZipper.FwdClock

/-- The inverse forward map sends the upper half-plane into the Loewner domain. -/
theorem fwdMapInv_mem_domain {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ H) :
    fwdMapInv W t w ∈ H \ fwdHull W t := by
  refine ⟨fwdMapInv_mem_H hW hW0 ht hw, ?_⟩
  rw [UnzipInvariance.fwdMapInv_eq_revMap_timeRev W hW hW0 ht hw]
  set V : ℝ → ℝ := fun r => W (t - r) - W t with hVdef
  have hV : Continuous V := by fun_prop
  have hV0 : V 0 = 0 := by simp [hVdef]
  have hVV : (fun r => V (t - r) - V t) = W := by
    funext r
    simp only [hVdef, sub_sub_cancel, sub_self, hW0]
    ring
  have h1 := (UnzipInvariance.fwdMap_revMap_timeRev_of_nonneg V hV hV0 ht hw).1
  rw [hVV] at h1
  exact h1

/-- The inverse forward map is a left inverse on the Loewner domain. -/
theorem fwdMapInv_fwdMap_domain {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ H \ fwdHull W t) :
    fwdMapInv W t (fwdMap W t z) = z := by
  have hfz : fwdMap W t z ∈ H := FwdHolo.mapsTo_fwdMap hW ht hz
  exact FwdHolo.injOn_fwdMap hW ht (fwdMapInv_mem_domain hW hW0 ht hfz) hz
    (fwdMap_fwdMapInv hW hW0 ht hfz)

/-- The image of the upper half-plane under the inverse map is the Loewner domain. -/
theorem image_fwdMapInv_domain {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : fwdMapInv W t '' H = H \ fwdHull W t := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact fwdMapInv_mem_domain hW hW0 ht hw
  · intro hz
    exact ⟨_, FwdHolo.mapsTo_fwdMap hW ht hz, fwdMapInv_fwdMap_domain hW hW0 ht hz⟩

/-- Koebe's estimate for the forward conformal radius before swallowing. -/
theorem koebe_fwdLogCR_le_infDist {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ H \ fwdHull W s) :
    CA.Koebe.koebeCovConst * Real.exp (fwdLogCR W s z) ≤
      infDist z (H \ fwdHull W s)ᶜ := by
  have hgz : fwdMap W s z ∈ H := FwdHolo.mapsTo_fwdMap hW hs hz
  have hfg := fwdMapInv_fwdMap_domain hW hW0 hs hz
  have hg := FwdHolo.hasDerivAt_fwdMap hW hs hz
  have hf : HasDerivAt (fwdMapInv W s) (deriv (fwdMapInv W s) (fwdMap W s z))
      (fwdMap W s z) := (differentiableAt_fwdMapInv hW hW0 hs hgz).hasDerivAt
  have hopen : IsOpen (H \ fwdHull W s) := FwdHolo.isOpen_compl_fwdHull hW hs
  have hcomp : HasDerivAt (fwdMapInv W s ∘ fwdMap W s)
      (deriv (fwdMapInv W s) (fwdMap W s z) * Complex.exp (logDerivFwd W s z)) z :=
    hf.comp z hg
  have hid : HasDerivAt (fwdMapInv W s ∘ fwdMap W s) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact fwdMapInv_fwdMap_domain hW hW0 hs hw
  have hprod := hcomp.unique hid
  have hnorm : ‖deriv (fwdMapInv W s) (fwdMap W s z)‖ =
      Real.exp (-(logDerivFwd W s z).re) := by
    have h1 := congrArg norm hprod
    rw [norm_mul, Complex.norm_exp, norm_one] at h1
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left h1
  have hK := CA.Koebe.infDist_compl_image_ge (differentiableOn_fwdMapInv hW hW0 hs)
    (injOn_fwdMapInv hW hW0 hs) (z := fwdMap W s z) hgz
  have himg : fwdMapInv W s '' {z : ℂ | 0 < z.im} = H \ fwdHull W s :=
    image_fwdMapInv_domain hW hW0 hs
  rw [hfg, himg, hnorm] at hK
  have hexp : Real.exp (fwdLogCR W s z) =
      (fwdMap W s z).im * Real.exp (-(logDerivFwd W s z).re) := by
    rw [fwdLogCR, Real.exp_sub, Real.exp_log hgz, Real.exp_neg, div_eq_mul_inv]
  rw [hexp, ← mul_assoc]
  exact hK

/-- Any point outside the Loewner domain bounds the conformal radius from above. -/
theorem koebe_fwdLogCR_le_dist_of_mem_compl {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {s : ℝ} (hs : 0 ≤ s) {z p : ℂ} (hz : z ∈ H \ fwdHull W s)
    (hp : p ∈ (H \ fwdHull W s)ᶜ) :
    CA.Koebe.koebeCovConst * Real.exp (fwdLogCR W s z) ≤ dist z p :=
  (koebe_fwdLogCR_le_infDist hW hW0 hs hz).trans (infDist_le_dist_of_mem hp)

/-- A radial trace limit lies outside the Loewner domain. -/
theorem trace_mem_compl_fwdDomain {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {s : ℝ} (hs : 0 ≤ s)
    (hlim : Tendsto (fun y : ℝ => fwdMapInv W s (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace W s))) : trace W s ∈ (H \ fwdHull W s)ᶜ := by
  intro ht
  have hopen := FwdHolo.isOpen_compl_fwdHull hW hs
  have hc : ContinuousAt (fwdMap W s) (trace W s) :=
    ((FwdHolo.differentiableOn_fwdMap hW hs) _ ht).differentiableAt
      (hopen.mem_nhds ht) |>.continuousAt
  have hcomp : Tendsto (fun y : ℝ => fwdMap W s (fwdMapInv W s (y * Complex.I)))
      (𝓝[>] 0) (𝓝 (fwdMap W s (trace W s))) := hc.tendsto.comp hlim
  have heq : (fun y : ℝ => fwdMap W s (fwdMapInv W s (y * Complex.I)))
      =ᶠ[𝓝[>] (0 : ℝ)] fun y : ℝ => y * Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fwdMap_fwdMapInv hW hW0 hs (mul_I_mem_H hy)
  have hzero : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝 (0 : ℝ))
        (𝓝 ((0 : ℝ) * Complex.I)) :=
      Complex.continuous_ofReal.continuousAt.mul continuousAt_const
    simpa using h.mono_left nhdsWithin_le_nhds
  have he : fwdMap W s (trace W s) = 0 := tendsto_nhds_unique (hcomp.congr' heq) hzero
  have hp : 0 < (fwdMap W s (trace W s)).im := FwdHolo.mapsTo_fwdMap hW hs ht
  rw [he] at hp
  exact lt_irrefl 0 hp

/-- Koebe's estimate against a trace point, when the radial trace limit exists. -/
theorem koebe_fwdLogCR_le_dist_trace {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {s : ℝ} (hs : 0 ≤ s)
    (hlim : Tendsto (fun y : ℝ => fwdMapInv W s (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace W s))) {z : ℂ} (hz : z ∈ H \ fwdHull W s) :
    CA.Koebe.koebeCovConst * Real.exp (fwdLogCR W s z) ≤ dist z (trace W s) :=
  koebe_fwdLogCR_le_dist_of_mem_compl hW hW0 hs hz (trace_mem_compl_fwdDomain hW hW0 hs hlim)

/-- A trace point within `ε` forces the conformal radius below `ε / c` before swallowing. -/
theorem exp_fwdLogCR_lt_of_trace_dist_lt {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {s ε : ℝ} (hs : 0 ≤ s)
    (hlim : Tendsto (fun y : ℝ => fwdMapInv W s (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace W s))) {z : ℂ} (hz : z ∈ H \ fwdHull W s)
    (hclose : dist z (trace W s) < ε) :
    Real.exp (fwdLogCR W s z) < ε / CA.Koebe.koebeCovConst := by
  apply (lt_div_iff₀ CA.Koebe.koebeCovConst_pos).2
  simpa only [mul_comm] using (koebe_fwdLogCR_le_dist_trace hW hW0 hs hlim hz).trans_lt hclose

/-- A close trace hit either yields the radius threshold or the point has been swallowed. -/
theorem exp_fwdLogCR_lt_or_mem_fwdHull_of_trace_dist_lt {W : ℝ → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) {s ε : ℝ} (hs : 0 ≤ s)
    (hlim : Tendsto (fun y : ℝ => fwdMapInv W s (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace W s))) {z : ℂ} (hz : z ∈ H) (hclose : dist z (trace W s) < ε) :
    (z ∈ H \ fwdHull W s ∧
      Real.exp (fwdLogCR W s z) < ε / CA.Koebe.koebeCovConst) ∨ z ∈ fwdHull W s := by
  by_cases hmem : z ∈ fwdHull W s
  · exact Or.inr hmem
  · exact Or.inl ⟨⟨hz, hmem⟩, exp_fwdLogCR_lt_of_trace_dist_lt hW hW0 hs hlim ⟨hz, hmem⟩ hclose⟩

/-- Before a point is swallowed, its forward image reaches arbitrarily small height. -/
theorem exists_pre_swallow_time_with_small_im {W : ℝ → ℝ} (hW : Continuous W)
    {s : ℝ} {z : ℂ} (hz : z ∈ fwdHull W s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < s ∧ z ∈ H \ fwdHull W t ∧ (fwdMap W t z).im < δ := by
  obtain ⟨σ, hσs, hσ⟩ := swallowTime_eq_of_mem_fwdHull hW hz
  obtain ⟨t, ht, htσ, him⟩ := exists_im_fwdMap_lt_of_swallowTime hW hz.1 hσ hδ
  refine ⟨t, ht, htσ.trans_le hσs, ⟨hz.1, ?_⟩, him⟩
  intro hmem
  have hle := hmem.2
  rw [hσ, ENNReal.ofReal_le_ofReal_iff ht] at hle
  exact (not_le_of_gt htσ) hle

end QuantumZipper.Thm18Asm.LWFar
