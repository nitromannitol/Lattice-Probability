import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWConformalRadius
import LatticeProb.LQG.QuantumZipper.Proofs.RS.HullBasics
import LatticeProb.LQG.QuantumZipper.Proofs.Loewner.CaraRZ

/-!
# The trace lies in the closure of the Loewner hull

When the trace generates the hull, strict hull growth gives interior trace
points in every positive-length time interval. The continuous trace at any
positive time is consequently in the closure of the hull at that time.
-/

noncomputable section

open Set Filter Metric Topology

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.RS

/-- The strictly growing Loewner hull must gain a positive-height trace point
during every positive-length interval of generation by the trace. -/
theorem exists_trace_im_pos_of_lt {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hgen : ∀ u ∈ Icc 0 t, ∀ q ∈ H \ fwdHull W u,
      H \ fwdHull W u = connectedComponentIn (H \ trace W '' Icc 0 u) q) :
    ∃ u ∈ Ioc s t, 0 < (trace W u).im := by
  by_contra! h
  have ht : 0 ≤ t := hs.trans hst.le
  have heq : H \ trace W '' Icc 0 s = H \ trace W '' Icc 0 t := by
    refine subset_antisymm ?_ (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hst.le)))
    intro p hp
    refine ⟨hp.1, ?_⟩
    rintro ⟨u, hu, rfl⟩
    rcases le_or_gt u s with hus | hus
    · exact hp.2 ⟨u, ⟨hu.1, hus⟩, rfl⟩
    · exact not_lt_of_ge (h u ⟨hus, hu.2⟩) hp.1
  let q := fwdMapInv W t Complex.I
  have hqt : q ∈ H \ fwdHull W t :=
    fwdMapInv_mem_domain hW hW0 ht (by simp [H])
  have hqs : q ∈ H \ fwdHull W s :=
    ⟨hqt.1, fun hK => hqt.2 (fwdHull_mono.1 hst.le hK)⟩
  have hg := hgen s ⟨hs, hst.le⟩ q hqs
  rw [heq, ← hgen t ⟨ht, le_rfl⟩ q hqt] at hg
  have hsub : fwdHull W t ⊆ fwdHull W s := by
    intro p hp
    by_contra hps
    have hD : p ∈ H \ fwdHull W s := ⟨hp.1, hps⟩
    rw [hg] at hD
    exact hD.2 hp
  exact (fwdHull_ssubset hW hW0 hs hst).2 hsub

/-- At a positive time, every radial trace point belongs to the closure of
that time's hull when the trace generates the hulls. -/
theorem trace_mem_closure_fwdHull {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {t : ℝ} (ht : 0 < t) (hcont : ContinuousOn (trace W) (Icc 0 t))
    (hlim : ∀ u ∈ Icc 0 t,
      Tendsto (fun y : ℝ => fwdMapInv W u (y * Complex.I)) (𝓝[>] 0) (𝓝 (trace W u)))
    (hgen : ∀ u ∈ Icc 0 t, ∀ q ∈ H \ fwdHull W u,
      H \ fwdHull W u = connectedComponentIn (H \ trace W '' Icc 0 u) q) :
    trace W t ∈ closure (fwdHull W t) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have htI : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.1 (hcont t htI) ε hε
  let s := t - min (t / 2) (δ / 2)
  have hs : 0 ≤ s := by dsimp [s]; linarith [min_le_left (t / 2) (δ / 2)]
  have hst : s < t := sub_lt_self t (lt_min (by positivity) (by positivity))
  obtain ⟨u, hu, him⟩ := exists_trace_im_pos_of_lt hW hW0 hs hst hgen
  have huI : u ∈ Icc 0 t := ⟨hs.trans hu.1.le, hu.2⟩
  have huclose : dist u t < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
    have hlu := hu.1
    dsimp [s] at hlu
    linarith [min_le_right (t / 2) (δ / 2)]
  have huK : trace W u ∈ fwdHull W u := by
    by_contra hn
    exact trace_mem_compl_fwdDomain hW hW0 huI.1 (hlim u huI) ⟨him, hn⟩
  exact ⟨trace W u, fwdHull_mono.1 hu.2 huK, by
    rw [dist_comm]
    exact hc huI huclose⟩


/-- A point in the closures of both the hull and its domain is on the past
trace, including when the point lies on the real boundary. -/
theorem mem_trace_image_of_mem_closure_fwdHull_of_mem_closure_fwdDomain
    {W : ℝ → ℝ} {t : ℝ} (hcont : ContinuousOn (trace W) (Icc 0 t))
    (hgen : ∀ q ∈ H \ fwdHull W t,
      H \ fwdHull W t = connectedComponentIn (H \ trace W '' Icc 0 t) q)
    {z : ℂ} (hzK : z ∈ closure (fwdHull W t)) (hzD : z ∈ closure (H \ fwdHull W t)) :
    z ∈ trace W '' Icc 0 t := by
  by_contra hn
  have hclosed : IsClosed (trace W '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hcont).isClosed
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (hclosed.isOpen_compl.mem_nhds hn)
  obtain ⟨p, hpK, hp⟩ := Metric.mem_closure_iff.1 hzK ρ hρ
  obtain ⟨q, hqD, hq⟩ := Metric.mem_closure_iff.1 hzD ρ hρ
  have hpB : p ∈ ball z ρ ∩ H := ⟨by simpa only [mem_ball, dist_comm] using hp, hpK.1⟩
  have hqB : q ∈ ball z ρ ∩ H := ⟨by simpa only [mem_ball, dist_comm] using hq, hqD.1⟩
  have hsub : ball z ρ ∩ H ⊆ H \ trace W '' Icc 0 t :=
    fun _ hw => ⟨hw.2, hball hw.1⟩
  have hconv : Convex ℝ H :=
    convex_halfSpace_gt (f := Complex.im) Complex.imLm.isLinear (0 : ℝ)
  have hpre := ((convex_ball z ρ).inter hconv).isPreconnected
  have hcomp := hpre.subset_connectedComponentIn hqB hsub hpB
  rw [← hgen q hqD] at hcomp
  exact hcomp.2 hpK


/-- If the past trace avoids the real ray to the right of `x`, then `x`
lies outside the closure of the hull. -/
theorem not_mem_closure_fwdHull_of_real_ray_disjoint_trace {W : ℝ → ℝ}
    (hW : Continuous W) {t : ℝ} (ht : 0 < t) {x : ℝ}
    (hcont : ContinuousOn (trace W) (Icc 0 t))
    (hgen : ∀ q ∈ H \ fwdHull W t,
      H \ fwdHull W t = connectedComponentIn (H \ trace W '' Icc 0 t) q)
    (havoid : Disjoint (trace W '' Icc 0 t) {z : ℂ | z.im = 0 ∧ x ≤ z.re}) :
    (x : ℂ) ∉ closure (fwdHull W t) := by
  let A := trace W '' Icc 0 t
  let R : Set ℂ := {z | z.im = 0 ∧ x ≤ z.re}
  have hRclosed : IsClosed R := (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)
  have hRne : R.Nonempty := ⟨(x : ℂ), by simp [R]⟩
  obtain ⟨a, ha, hmin⟩ := (isCompact_Icc.image_of_continuousOn hcont).exists_isMinOn
    ⟨trace W 0, 0, ⟨le_rfl, ht.le⟩, rfl⟩ (continuous_infDist_pt R).continuousOn
  let δ := infDist a R
  have hδ : 0 < δ :=
    (hRclosed.notMem_iff_infDist_pos hRne).1 (fun hr => (Set.disjoint_left.1 havoid) ha hr)
  let U : Set ℂ := {z | x - δ / 2 < z.re} ∩ {z | z.im < δ / 2} ∩ H
  have hU : U ⊆ H \ A := by
    rintro z ⟨⟨hre, him⟩, hz⟩
    refine ⟨hz, fun hA => ?_⟩
    let p : ℂ := ⟨max x z.re, 0⟩
    have hp : p ∈ R := ⟨rfl, le_max_left _ _⟩
    have hδle : δ ≤ dist z p := (hmin hA).trans (infDist_le_dist_of_mem hp)
    rw [dist_eq_norm] at hδle
    have hnorm := (Complex.norm_le_abs_re_add_abs_im (z - p))
    simp only [Complex.sub_re, Complex.sub_im, p, sub_zero,
      abs_of_nonpos (sub_nonpos.mpr (le_max_right x z.re)),
      abs_of_pos (show 0 < z.im from hz)] at hnorm
    have hr : max x z.re - z.re < δ / 2 := by
      rcases le_or_gt x z.re with h | h
      · rw [max_eq_right h, sub_self]
        positivity
      · rw [max_eq_left h.le]
        have h' : x - δ / 2 < z.re := hre
        linarith
    have h' : z.im < δ / 2 := him
    linarith
  have hconv : Convex ℝ U :=
    ((convex_halfSpace_gt (f := Complex.re) Complex.reLm.isLinear (x - δ / 2)).inter
      (convex_halfSpace_lt (f := Complex.im) Complex.imLm.isLinear (δ / 2))).inter
      (convex_halfSpace_gt (f := Complex.im) Complex.imLm.isLinear (0 : ℝ))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hW.continuousOn (s := Icc 0 t))
  have hK := CaraR.fwdHull_subset_closedBall hW ht
    (fun r hr => by simpa only [Real.norm_eq_abs] using hM r hr)
  let q : ℂ := ⟨max (M + 3 * Real.sqrt t) x + 1, δ / 4⟩
  have hq : q ∈ U := ⟨⟨by dsimp [q]; linarith [le_max_right (M + 3 * Real.sqrt t) x],
    by dsimp [q]; linarith⟩, by change 0 < δ / 4; positivity⟩
  have hqD : q ∈ H \ fwdHull W t := ⟨hq.2, fun h => by
    have hn := mem_closedBall_zero_iff.1 (hK h)
    have hre := Complex.re_le_norm q
    dsimp [q] at hre
    linarith [le_max_left (M + 3 * Real.sqrt t) x]⟩
  have hUD : U ⊆ H \ fwdHull W t := by
    rw [hgen q hqD]
    exact hconv.isPreconnected.subset_connectedComponentIn hq hU
  intro hx
  obtain ⟨z, hzK, hz⟩ := Metric.mem_closure_iff.1 hx (δ / 2) (by positivity)
  rw [dist_eq_norm] at hz
  have hre := Complex.abs_re_le_norm ((x : ℂ) - z)
  have him := Complex.abs_im_le_norm ((x : ℂ) - z)
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_sub, abs_neg] at hre him
  have hzU : z ∈ U := ⟨⟨by change x - δ / 2 < z.re; linarith [le_abs_self (x - z.re)],
    by change z.im < δ / 2; linarith [le_abs_self z.im]⟩, hzK.1⟩
  exact (hUD hzU).2 hzK

end QuantumZipper.Thm18Asm.LWFar
