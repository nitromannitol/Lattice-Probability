/- The inverse-map identity is adapted from Leonardo Bonanno's lean-formalizations
   (https://github.com/leobon12/lean-formalizations), module
   QuantumZipper.Proofs.RS.GenerationBasic at commit fdb5cad. -/
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWConformalRadius
import LatticeProb.LQG.QuantumZipper.Proofs.RS.HullBasics

/-!
# Close trace points before swallowing

A local hull-generation premise lets a trace-free ball meeting the Loewner
component remain in that component. Future radial trace limits lie in the
closure of every earlier Loewner domain.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.RS

private theorem inverse_mem_fwdDomain {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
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
  rwa [hVV] at h1

/-- A later radial trace limit is in the closure of every earlier Loewner domain. -/
theorem trace_mem_closure_fwdDomain {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hlim : Tendsto (fun y : ℝ => fwdMapInv W t (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace W t))) : trace W t ∈ closure (H \ fwdHull W s) := by
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hp := inverse_mem_fwdDomain hW hW0 (hs.trans hst) (mul_I_mem_H hy)
  exact ⟨hp.1, fun h => hp.2 (fwdHull_mono.1 hst h)⟩

/-- A trace-free ball meeting a generated Loewner component lies in that component. -/
theorem ball_subset_fwdDomain_of_generation {W : ℝ → ℝ} {s : ℝ} {z p : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hH : ball z ρ ⊆ H)
    (havoid : Disjoint (ball z ρ) (trace W '' Icc 0 s))
    (hgen : ∀ q ∈ H \ fwdHull W s,
      H \ fwdHull W s = connectedComponentIn (H \ trace W '' Icc 0 s) q)
    (hp : p ∈ ball z ρ) (hpcl : p ∈ closure (H \ fwdHull W s)) :
    z ∈ H \ fwdHull W s := by
  obtain ⟨q, hqb, hqU⟩ := (mem_closure_iff_nhds.1 hpcl) (ball z ρ) (isOpen_ball.mem_nhds hp)
  have hsub : ball z ρ ⊆ H \ trace W '' Icc 0 s := by
    intro a ha
    exact ⟨hH ha, fun hm => (Set.disjoint_left.1 havoid) ha hm⟩
  have hc : ball z ρ ⊆ connectedComponentIn (H \ trace W '' Icc 0 s) q :=
    (convex_ball z ρ).isPreconnected.subset_connectedComponentIn hqb hsub
  rw [hgen q hqU]
  exact hc (mem_ball_self hρ)

/-- Before the first closed-ball hit, continuity provides a strictly close point. -/
theorem exists_close_before_first_closedBall_hit {γ : ℝ → ℂ} {z : ℂ} {T ρ ε : ℝ}
    (hT : 0 ≤ T) (hγ : ContinuousOn γ (Icc 0 T)) (hρε : ρ < ε)
    (hstart : ρ < dist (γ 0) z) (hend : dist (γ T) z < ρ) :
    ∃ s ∈ Icc 0 T, s < T ∧ dist (γ s) z < ε ∧
      ∀ u ∈ Icc 0 s, ρ < dist (γ u) z := by
  let A : Set ℝ := {u | u ∈ Icc 0 T ∧ dist (γ u) z ≤ ρ}
  have hdist : ContinuousOn (fun u => dist (γ u) z) (Icc 0 T) := by
    simpa only [dist_eq_norm, Pi.sub_apply] using (hγ.sub continuousOn_const).norm
  have hclosed : IsClosed A :=
    isClosed_Icc.isClosed_le hdist continuousOn_const
  have hcompact : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed (fun _ h => h.1)
  obtain ⟨τ, hτ, hmin⟩ := hcompact.exists_isLeast ⟨T, ⟨⟨hT, le_rfl⟩, hend.le⟩⟩
  have hτpos : 0 < τ := by
    by_contra h
    have hτzero : τ = 0 := by linarith [hτ.1.1]
    rw [hτzero] at hτ
    exact (not_le_of_gt hstart) hτ.2
  obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousWithinAt_iff.1 (hγ τ hτ.1)
    (ε - ρ) (by linarith)
  let s := τ - min (τ / 2) (δ / 2)
  have hminpos : 0 < min (τ / 2) (δ / 2) := lt_min (by linarith) (by linarith)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [min_le_left (τ / 2) (δ / 2)]
  have hsτ : s < τ := by dsimp [s]; linarith
  have hsT : s ∈ Icc 0 T := ⟨hs0, (le_of_lt hsτ).trans hτ.1.2⟩
  have hsd : dist s τ < δ := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith : s - τ ≤ 0)]
    dsimp [s]
    linarith [min_le_right (τ / 2) (δ / 2)]
  have hclose := hδprop hsT hsd
  refine ⟨s, hsT, hsτ.trans_le hτ.1.2, ?_, ?_⟩
  · linarith [dist_triangle (γ s) (γ τ) z, hτ.2]
  · intro u hu
    by_contra hn
    have huA : u ∈ A := ⟨⟨hu.1, hu.2.trans hsT.2⟩, le_of_not_gt hn⟩
    exact (not_le_of_gt (hu.2.trans_lt hsτ)) (hmin huA)

/-- Under local hull generation, a close trace hit has an earlier close point before swallowing. -/
theorem exists_close_trace_before_swallowing {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {T ε : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z ∈ H) (hε : ε < z.im)
    (hcont : ContinuousOn (trace W) (Icc 0 T))
    (hlim : Tendsto (fun y : ℝ => fwdMapInv W T (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace W T)))
    (hgen : ∀ s ∈ Icc 0 T, ∀ q ∈ H \ fwdHull W s,
      H \ fwdHull W s = connectedComponentIn (H \ trace W '' Icc 0 s) q)
    (hhit : dist z (trace W T) < ε) :
    ∃ s ∈ Icc 0 T, (s < T ∨ T = 0) ∧
      z ∈ H \ fwdHull W s ∧ dist z (trace W s) < ε := by
  have hh : dist (trace W T) z < ε := by rwa [dist_comm]
  obtain ⟨ρ, hρhit, hρε⟩ := exists_between hh
  have hρ : 0 < ρ := (dist_nonneg.trans_lt hρhit)
  by_cases hstart : dist (trace W 0) z ≤ ρ
  · refine ⟨0, ⟨le_rfl, hT⟩, ?_, ⟨hz, ?_⟩, ?_⟩
    · rcases hT.eq_or_lt with h | h
      · exact Or.inr h.symm
      · exact Or.inl h
    · rw [fwdHull_zero_eq_empty hW]
      simp
    · rw [dist_comm]
      exact hstart.trans_lt hρε
  · have hstart' : ρ < dist (trace W 0) z := lt_of_not_ge hstart
    obtain ⟨s, hs, hslt, hclose, hbefore⟩ :=
      exists_close_before_first_closedBall_hit hT hcont hρε hstart' hρhit
    have hballH : ball z ρ ⊆ H := by
      apply (ball_subset_ball (le_of_lt (hρε.trans hε))).trans
      exact CA.Koebe.ball_im_subset_upperHalfPlane
    have havoid : Disjoint (ball z ρ) (trace W '' Icc 0 s) := by
      apply Set.disjoint_left.2
      intro p hp hpTrace
      obtain ⟨u, hu, rfl⟩ := hpTrace
      have hdist : dist (trace W u) z < ρ := hp
      exact (not_lt_of_ge (hbefore u hu).le) hdist
    have hfuture : trace W T ∈ closure (H \ fwdHull W s) :=
      trace_mem_closure_fwdDomain hW hW0 hs.1 hs.2 hlim
    have hball : trace W T ∈ ball z ρ := hρhit
    have halive : z ∈ H \ fwdHull W s :=
      ball_subset_fwdDomain_of_generation hρ hballH havoid (hgen s hs) hball hfuture
    exact ⟨s, hs, Or.inl hslt, halive, by rwa [dist_comm]⟩

/-- A close trace hit gives a conformal-radius threshold under local hull generation. -/
theorem exists_small_fwdLogCR_of_close_trace {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {T ε : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z ∈ H) (hε : ε < z.im)
    (hcont : ContinuousOn (trace W) (Icc 0 T))
    (hlim : ∀ s ∈ Icc 0 T,
      Tendsto (fun y : ℝ => fwdMapInv W s (y * Complex.I)) (𝓝[>] 0) (𝓝 (trace W s)))
    (hgen : ∀ s ∈ Icc 0 T, ∀ q ∈ H \ fwdHull W s,
      H \ fwdHull W s = connectedComponentIn (H \ trace W '' Icc 0 s) q)
    (hhit : dist z (trace W T) < ε) :
    ∃ s ∈ Icc 0 T, (s < T ∨ T = 0) ∧ z ∈ H \ fwdHull W s ∧
      Real.exp (FwdClock.fwdLogCR W s z) < ε / CA.Koebe.koebeCovConst := by
  obtain ⟨s, hs, hearly, halive, hclose⟩ :=
    exists_close_trace_before_swallowing hW hW0 hT hz hε hcont (hlim T ⟨hT, le_rfl⟩) hgen hhit
  exact ⟨s, hs, hearly, halive,
    exp_fwdLogCR_lt_of_trace_dist_lt hW hW0 hs.1 (hlim s hs) halive hclose⟩

end QuantumZipper.Thm18Asm.LWFar
