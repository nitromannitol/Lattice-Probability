import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWOrderedRealHit
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWRealGapProcess
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWBoundaryNullTransfer
import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction

/-!
# The chordal SLE trace avoids any fixed nonzero real point

At a first positive real hit, the real flow at the point ends while the
flow at a larger real point survives. The real gap supermartingale gives
a bound that tends to zero as the two starting points coalesce.
-/

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.RS

private theorem exists_realFwdSol_gap_half {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {x y T : ℝ} (hx : 0 < x) (hT : 0 ≤ T)
    (hX : ¬ ∃ u, IsRealFwdSol W x T u) {v : ℝ → ℝ} (hY : IsRealFwdSol W y T v) :
    ∃ t ∈ Icc 0 T, ∃ u, IsRealFwdSol W x t u ∧ u t ≤ (1 / 2) * v t := by
  obtain ⟨m, hm, hv⟩ := exists_pos_le_isRealFwdSol hY hT
  let c := min (x / 2) (m / 4)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcx : c < x := (min_le_left _ _).trans_lt (half_lt_self hx)
  have hsmall : ∃ t ∈ Icc 0 T, tamedRealForward W c x t < c := by
    by_contra! h
    exact hX ⟨_, isRealFwdSol_of_le_tamedRealForward hW hc hT h⟩
  obtain ⟨t, ht, hu, hsol⟩ := exists_tamedRealForward_eq_cutoff hW hW0 hc hcx hT hsmall
  refine ⟨t, ht, _, hsol, ?_⟩
  rw [hu]
  have hcm : c ≤ m / 4 := min_le_right _ _
  linarith [hv t ht]

private theorem measure_pos_real_trace_hit_le_good {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0)
    {κ x y : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hx : 0 < x) (hxy : x < y) :
    P {ω | ∃ t : ℝ, 0 ≤ t ∧ sleTrace κ B ω t = (x : ℂ)} ≤
      ENNReal.ofReal (realGapPower κ (x, y) / (1 / 2 : ℝ) ^ (8 / κ - 1)) := by
  let c (n : ℕ) : ℝ := x / ((n : ℝ) + 2)
  let g (n : ℕ) : ℝ := (y - x) / ((n : ℝ) + 2)
  let Hn (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1
  let M (n : ℕ) : ℝ := y + ((n : ℝ) + 1)
  let U (n : ℕ) := realGapProcess κ B (c n) x y
  let A (n : ℕ) : Set Ω := {ω | let z := U n (hittingBtwn (U n)
      (realGapStop (c n) (g n) (M n) (1 / 2)) 0 (Hn n) ω) ω
    z.1 ≤ (1 - (1 / 2 : ℝ)) * z.2}
  have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hg (n : ℕ) : 0 < g n := div_pos (sub_pos.2 hxy) (by positivity)
  have hK (n : ℕ) : (x, y) ∈ realGapBox (c n) (g n) (M n) := by
    have hn : 1 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨div_le_self hx.le hn, ?_, by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have h := div_le_self (sub_nonneg.mpr hxy.le) hn
    dsimp [g]
    linarith
  have hU (n : ℕ) := realGapProcess_integralEq (κ := κ) (x := x) (y := y) hBc (hc n)
  apply measure_le_of_ae_eventually_mem (A := A)
  · intro n
    exact measure_gap_threshold_at_stop_le hB.toIsPreBrownianReal hBc hBm hκ hκ8
      (hc n) (hg n) (by norm_num) (hK n) (lipschitz_realGapDrift (hc n))
      (norm_realGapDrift_le (hc n)) (fun _ hz => realGapDrift_eq_of_mem_box (hg n) hz)
      (fun ω => realGapProcess_zero (hBc ω) (hB0 ω) (hc n)) (hU n) (Hn n)
  obtain ⟨δ, hδ, hgood⟩ := ae_sleTrace_good hB hκ hκ8
  filter_upwards [hgood] with ω hgoodω hHit
  obtain ⟨T, hT, hTtrace⟩ := hHit
  let W := drive κ B ω
  have hW : Continuous W := drive_continuous (hBc ω)
  have hW0 : W 0 = 0 := drive_zero (hB0 ω)
  let N := ⌈T⌉₊
  have hTN : T ∈ Icc (0 : ℝ) N := ⟨hT, Nat.le_ceil T⟩
  obtain ⟨C, hC⟩ := hgoodω.2.2 N
  have hunif := tendstoUniformlyOn_fwdMapInv_mul_I_of_bound hδ hC
  have hcont : ContinuousOn (trace W) (Icc 0 (N : ℝ)) := hgoodω.2.1.mono Icc_subset_Ici_self
  have hgen (s : ℝ) (hs : s ∈ Icc (0 : ℝ) N) (q : ℂ) (hq : q ∈ H \ fwdHull W s) :=
    compl_fwdHull_eq_connectedComponentIn hW hW0 hs.1
      (hunif.mono (Icc_subset_Icc_right hs.2)) (hcont.mono (Icc_subset_Icc_right hs.2)) hq
  obtain ⟨T', hT', _, hX, v, hv⟩ := exists_realFwdSol_separation_of_trace_hit hW hW0 hx hxy
    hgoodω.1 hcont hunif hgen ⟨T, hTN, hTtrace⟩
  obtain ⟨t, ht, u, hu, hhit⟩ := exists_realFwdSol_gap_half hW hW0 hx hT'.1.le hX hv
  have hv' := isRealFwdSol_restrict hv ht.2
  have huv (s : ℝ) (hs : s ∈ Icc 0 t) : u s < v s :=
    isRealFwdSol_lt hW hs.1 (isRealFwdSol_restrict hu hs.2)
      (isRealFwdSol_restrict hv' hs.2) hxy
  obtain ⟨m, hm, hmin⟩ := exists_pos_le_isRealFwdSol hu ht.1
  obtain ⟨s₀, hs₀, hminGap⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht.1) (hv'.1.sub hu.1)
  let mGap := v s₀ - u s₀
  have hmGap : 0 < mGap := sub_pos.2 (huv s₀ hs₀)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv'.1
  have hNlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 hNlim
  have hcLim : Tendsto c atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  have hgLim : Tendsto g atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  have hHlim : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hNlim
  have hMlim : Tendsto M atTop atTop := by
    simpa only [M, add_comm] using tendsto_atTop_add_const_right atTop y hHlim
  filter_upwards [hcLim.eventually (Iio_mem_nhds hm), hgLim.eventually (Iio_mem_nhds hmGap),
    hMlim.eventually_gt_atTop M₀, hHlim.eventually_gt_atTop t] with n hcn hgn hMn hHn
  have huEq := IsRealFwdSol.eqOn_tamedRealForward hW (hc n) ht.1 hu
    (fun s hs => hcn.le.trans (hmin s hs))
  have hvEq := IsRealFwdSol.eqOn_tamedRealForward hW (hc n) ht.1 hv'
    (fun s hs => (hcn.le.trans (hmin s hs)).trans (huv s hs).le)
  have hcu : ∀ η, Continuous (U n · η) :=
    Dynkin.continuous_of_integralEq hBc (lipschitz_realGapDrift (hc n)).continuous
      (norm_realGapDrift_le (hc n)) (hU n)
  have he (s : ℝ≥0) (hs : s ≤ t.toNNReal) : U n s ω = (u s, v s) := by
    have hs' : (s : ℝ) ∈ Icc 0 t := ⟨s.coe_nonneg, by
      have hh := NNReal.coe_le_coe.2 hs
      rwa [Real.coe_toNNReal _ ht.1] at hh⟩
    exact Prod.ext (huEq hs') (hvEq hs')
  have htH : t.toNNReal ≤ Hn n := by
    apply NNReal.coe_le_coe.1
    rw [Real.coe_toNNReal _ ht.1]
    exact hHn.le
  apply gap_threshold_at_stop_of_exists hcu htH
  · intro s hs
    have hs' : (s : ℝ) ∈ Icc 0 t := ⟨s.coe_nonneg, by
      have hh := NNReal.coe_le_coe.2 hs
      rwa [Real.coe_toNNReal _ ht.1] at hh⟩
    rw [he s hs]
    refine ⟨hcn.trans_le (hmin _ hs'), ?_, (le_abs_self (v s)).trans_lt ?_⟩
    · have hh := hminGap hs'
      change mGap ≤ v s - u s at hh
      linarith
    · have h := hM₀ _ hs'
      rw [Real.norm_eq_abs] at h
      exact h.trans_lt hMn
  · rw [he _ le_rfl, Real.coe_toNNReal _ ht.1]
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    exact hhit

/-- Chordal SLE with `0 < κ < 8` hits a fixed positive real point with probability zero. -/
theorem measure_pos_real_trace_hit_eq_zero {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) {κ x : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hx : 0 < x) :
    P {ω | ∃ t : ℝ, 0 ≤ t ∧ sleTrace κ B ω t = (x : ℂ)} = 0 := by
  obtain ⟨B', hB'm, hB'c, hB'eq⟩ := WedgeRes.exists_good_version hB
  let B'' : ℝ≥0 → Ω → ℝ := fun t ω => B' t ω - B' 0 ω
  have hBeq : ∀ᵐ ω ∂P, ∀ t, B'' t ω = B t ω := by
    filter_upwards [hB'eq, hB.eval_zero_ae_eq_zero] with ω he h0
    intro t
    simp only [B'', he, h0, sub_zero]
  have hBm : ∀ t, Measurable (B'' t) := fun t =>
    (hB'm.comp measurable_prodMk_left).sub (hB'm.comp measurable_prodMk_left)
  have hBc : ∀ ω, Continuous (B'' · ω) := fun ω => (hB'c ω).sub continuous_const
  have hB0 : ∀ ω, B'' 0 ω = 0 := fun _ => sub_self _
  have hB'' : IsBrownianReal B'' P :=
    ⟨hB.toIsPreBrownianReal.congr (fun t => hBeq.mono fun ω hw => (hw t).symm),
      ae_of_all P hBc⟩
  have hagree : ∀ᵐ ω ∂P, sleTrace κ B ω = sleTrace κ B'' ω := by
    filter_upwards [hBeq] with ω hω
    have hdrive : drive κ B ω = drive κ B'' ω := funext fun t => by simp only [drive, hω]
    simp only [sleTrace, hdrive]
  have hle : P {ω | ∃ t : ℝ, 0 ≤ t ∧ sleTrace κ B ω t = (x : ℂ)} ≤
      P {ω | ∃ t : ℝ, 0 ≤ t ∧ sleTrace κ B'' ω t = (x : ℂ)} := by
    apply measure_mono_ae
    filter_upwards [hagree] with ω hω hw
    simpa only [mem_ofPred_eq, hω] using hw
  let y (n : ℕ) : ℝ := x + 1 / ((n : ℝ) + 1)
  have hxy (n : ℕ) : x < y n := lt_add_of_pos_right _ (by positivity)
  have hy : Tendsto y atTop (𝓝 x) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa only [y, add_zero] using
      (tendsto_const_nhds (x := x)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn)
  let p := 8 / κ - 1
  have hp : 0 < p := by dsimp [p]; rw [sub_pos, lt_div_iff₀ hκ]; linarith
  have hratio : Tendsto (fun n => 1 - x / y n) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ => 1 - x / z) x :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id hx.ne')
    simpa only [Function.comp_def, div_self hx.ne', sub_self] using hc.tendsto.comp hy
  have hpower : Tendsto (fun n => realGapPower κ (x, y n)) atTop (𝓝 0) := by
    simpa only [realGapPower, Function.comp_def, p, Real.zero_rpow hp.ne'] using
      ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hratio)
  have hlim : Tendsto (fun n =>
      ENNReal.ofReal (realGapPower κ (x, y n) / (1 / 2 : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_div, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (hpower.div_const ((1 / 2 : ℝ) ^ p))
  apply le_antisymm _ bot_le
  exact hle.trans (ge_of_tendsto hlim (Eventually.of_forall fun n =>
    measure_pos_real_trace_hit_le_good hB'' hBc hBm hB0 hκ hκ8 hx (hxy n)))

/-- The fixed real point provider for the boundary hitting estimate. -/
theorem fixedRealTraceNull_holds {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) :
    FixedRealTraceNull κ :=
  fixedRealTraceNull_of_pos hκ hκ8 (by
    intro Ω _ P _ B hB x hx
    exact measure_pos_real_trace_hit_eq_zero P B hB hκ hκ8 hx)

end QuantumZipper.Thm18Asm.LWFar
