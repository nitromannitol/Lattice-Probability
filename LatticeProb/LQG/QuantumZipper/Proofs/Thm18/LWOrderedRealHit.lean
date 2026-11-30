import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWForwardBoundaryLimit
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWTamedRealForward

/-!
# A real trace hit separates positive real Loewner lifetimes

The inverse map approaches the future trace through the domain of every
earlier hull. At the first hit of a positive real point, a larger positive
point still has a real forward solution.
-/

noncomputable section

open Set Filter Complex MeasureTheory intervalIntegral
open scoped Topology

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.RS

/-- A positive real forward solution also solves the complex forward equation. -/
theorem IsRealFwdSol.ofReal {W : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℝ}
    (h : IsRealFwdSol W x T u) : IsForwardSol W (x : ℂ) T (fun t => (u t : ℂ)) := by
  refine ⟨continuous_ofReal.comp_continuousOn h.1, fun t ht => ⟨?_, ?_⟩⟩
  · exact ofReal_ne_zero.2 (h.2 t ht).1.ne'
  · change (u t : ℂ) = (x : ℂ) - (W t : ℂ) +
      ∫ r in (0 : ℝ)..t, (2 : ℂ) / (u r : ℂ)
    rw [show (∫ r in (0 : ℝ)..t, (2 : ℂ) / (u r : ℂ)) =
        (Complex.ofReal (∫ r in (0 : ℝ)..t, (2 : ℝ) / u r)) by
        rw [← intervalIntegral.integral_ofReal]
        simp only [ofReal_div, ofReal_ofNat]]
    exact_mod_cast (h.2 t ht).2

private theorem isRealFwdSol_re_of_isForwardSol {W : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℂ}
    (h : IsForwardSol W (x : ℂ) T u)
    (hpos : ∀ t ∈ Icc 0 T, (u t).im = 0 ∧ 0 < (u t).re) :
    IsRealFwdSol W x T (fun t => (u t).re) := by
  refine ⟨continuous_re.comp_continuousOn h.1, fun t ht => ⟨(hpos t ht).2, ?_⟩⟩
  have heq : (∫ r in (0 : ℝ)..t, (2 : ℂ) / u r) =
      (Complex.ofReal (∫ r in (0 : ℝ)..t, (2 : ℝ) / (u r).re)) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' : r ∈ Icc 0 T := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hr)
    have hu : u r = ((u r).re : ℂ) := Complex.ext (by simp) (by simp [ (hpos r hr').1])
    simp only [ofReal_div, ofReal_ofNat]
    rw [← hu]
  have h' := (h.2 t ht).2
  rw [heq] at h'
  simpa only [add_re, sub_re, ofReal_re] using congrArg Complex.re h'

/-- The radial limit at a later time lies in the closure of the earlier
Loewner domain. -/
theorem trace_mem_closure_fwdDomain_of_le {W : ℝ → ℝ} (hW : Continuous W)
    (hW0 : W 0 = 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hlim : Tendsto (fun y : ℝ => fwdMapInv W t (y * I)) (𝓝[>] 0) (𝓝 (trace W t))) :
    trace W t ∈ closure (H \ fwdHull W s) := by
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyH : (y : ℂ) * I ∈ H := by simpa [H, mul_im] using (show 0 < y from hy)
  have hz := fwdMapInv_mem_domain hW hW0 (hs.trans hst) hyH
  exact ⟨hz.1, fun h => hz.2 (fwdHull_mono.1 hst h)⟩

/-- At the first trace hit of `x > 0`, the real flow at `x` ceases to survive,
while the real flow at every fixed `y > x` survives through that time. -/
theorem exists_realFwdSol_separation_of_trace_hit {W : ℝ → ℝ} (hW : Continuous W)
    (hW0 : W 0 = 0) {T x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (htrace0 : trace W 0 = 0) (hcont : ContinuousOn (trace W) (Icc 0 T))
    (hunif : TendstoUniformlyOn (fun (v : ℝ) (s : ℝ) => fwdMapInv W s (v * I)) (trace W)
      (𝓝[>] 0) (Icc 0 T))
    (hgen : ∀ s ∈ Icc 0 T, ∀ q ∈ H \ fwdHull W s,
      H \ fwdHull W s = connectedComponentIn (H \ trace W '' Icc 0 s) q)
    (hHit : (x : ℂ) ∈ trace W '' Icc 0 T) :
    ∃ t ∈ Ioc 0 T, (∀ s ∈ Ico 0 t, ∃ u, IsRealFwdSol W x s u) ∧
      (¬ ∃ u, IsRealFwdSol W x t u) ∧ ∃ v, IsRealFwdSol W y t v := by
  let A := {s ∈ Icc (0 : ℝ) T | trace W s = (x : ℂ)}
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hcont continuousOn_const) (fun _ hs => hs.1)
  have hAne : A.Nonempty := by
    obtain ⟨s, hs, he⟩ := hHit
    exact ⟨s, hs, he⟩
  obtain ⟨t, ht, hfirst⟩ := hA.exists_isLeast hAne
  have htpos : 0 < t := by
    rcases ht.1.1.eq_or_lt with he | h
    · have hf := ht.2
      rw [← he, htrace0] at hf
      exact (hx.ne' (ofReal_eq_zero.1 hf.symm)).elim
    · exact h
  have hsT (s : ℝ) (hs : s ∈ Icc 0 T) :
      Icc (0 : ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hget (s : ℝ) (hs : s ∈ Icc 0 T) (a : ℝ) (ha : 0 < a)
      (haK : (a : ℂ) ∉ closure (fwdHull W s)) : ∃ u, IsRealFwdSol W a s u := by
    obtain ⟨u, hu, hpos⟩ := exists_real_forwardSol_of_not_mem_closure_fwdHull
      hW hW0 hs.1 ha htrace0 (hcont.mono (hsT s hs)) (hunif.mono (hsT s hs))
      (fun v hv => hgen v (hsT s hs hv)) haK
    exact ⟨_, isRealFwdSol_re_of_isForwardSol hu hpos⟩
  have hsurvive (s : ℝ) (hs : s ∈ Ico 0 t) : ∃ u, IsRealFwdSol W x s u := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht.1.2⟩
    apply hget s hs' x hx
    intro hsK
    have hsD := trace_mem_closure_fwdDomain_of_le hW hW0 hs.1 hs.2.le
      (hunif.tendsto_at ht.1)
    rw [ht.2] at hsD
    obtain ⟨u, hu, he⟩ :=
      mem_trace_image_of_mem_closure_fwdHull_of_mem_closure_fwdDomain
        (hcont.mono (hsT s hs')) (hgen s hs') hsK hsD
    exact (not_lt_of_ge (hfirst ⟨hsT s hs' hu, he⟩)) (hu.2.trans_lt hs.2)
  have htK := trace_mem_closure_fwdHull hW hW0 htpos (hcont.mono (hsT t ht.1))
    (fun s hs => hunif.tendsto_at (hsT t ht.1 hs)) (fun s hs => hgen s (hsT t ht.1 hs))
  have hnot : ¬ ∃ u, IsRealFwdSol W x t u := by
    rintro ⟨u, hu⟩
    apply not_mem_closure_fwdHull_of_isForwardSol hW htpos.le hu.ofReal
    rwa [← ht.2]
  refine ⟨t, ⟨htpos, ht.1.2⟩, hsurvive, hnot, hget t ht.1 y (hx.trans hxy) ?_⟩
  apply not_mem_closure_fwdHull_of_real_ray_disjoint_trace hW htpos
    (hcont.mono (hsT t ht.1)) (hgen t ht.1)
  rw [Set.disjoint_left]
  rintro z ⟨s, hs, rfl⟩ hz
  have hz0 : (trace W s).im = 0 := hz.1
  have hzy : y ≤ (trace W s).re := hz.2
  have hslt : s < t := by
    refine lt_of_le_of_ne hs.2 ?_
    rintro rfl
    rw [ht.2, ofReal_re] at hzy
    linarith
  have hsp : 0 < s := by
    rcases hs.1.eq_or_lt with he | h
    · rw [← he, htrace0, zero_re] at hzy
      linarith
    · exact h
  have hs' : s ∈ Icc 0 T := hsT t ht.1 hs
  have hsK := trace_mem_closure_fwdHull hW hW0 hsp (hcont.mono (hsT s hs'))
    (fun r hr => hunif.tendsto_at (hsT s hs' hr)) (fun r hr => hgen r (hsT s hs' hr))
  obtain ⟨u, hu⟩ := exists_isRealFwdSol_mono hW hW0 (hxy.le.trans hzy) hs.1
    (hsurvive s ⟨hs.1, hslt⟩)
  apply not_mem_closure_fwdHull_of_isForwardSol hW hs.1 hu.ofReal
  have he : ((trace W s).re : ℂ) = trace W s :=
    Complex.ext (by simp) (by simp [hz0])
  rwa [he]

end QuantumZipper.Thm18Asm.LWFar
