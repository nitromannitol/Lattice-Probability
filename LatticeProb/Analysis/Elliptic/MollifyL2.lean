import Mathlib

/-!
# Mollification in `L²`

For a kernel `k` (a nonnegative smooth function of integral one with compact support) the
mollification `mollify k f x = ∫ f(t) k(x - t) dt` of a function `f ∈ L²(ℝᵈ)` is smooth, does not
increase the `L²` norm, and converges to `f` in `L²` as the support of `k` shrinks to the origin
(Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., Springer
1983, §7.2, p. 148, Lemma 7.2).

The norm bound is Jensen's inequality for the probability density `k(x - ·)`: it is proved by
expanding the square of `f - ∫ f k`. The convergence is proved first for continuous functions with
compact support, which are dense in `L²` (`MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le`).
-/

namespace LatticeProb.Elliptic.WeakDirichlet

open MeasureTheory Filter Topology
open scoped Convolution ENNReal Pointwise

variable {d : ℕ}

/-- The mollification `∫ f(t) k(x - t) dt` of `f` by the kernel `k`. -/
noncomputable def mollify (k f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ t, f t * k (x - t)

/-- The mollification is the convolution of `f` with `k`. -/
theorem mollify_eq_convolution (k f : (Fin d → ℝ) → ℝ) :
    mollify k f = fun x => (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x := by
  funext x
  simp [mollify, convolution_def]

/-- The translated kernel `t ↦ k (x - t)` is integrable. -/
theorem integrable_kernel {k : (Fin d → ℝ) → ℝ} (hkc : Continuous k) (hks : HasCompactSupport k)
    (x : Fin d → ℝ) : Integrable (fun t => k (x - t)) :=
  (hkc.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (hks.comp_homeomorph (Homeomorph.subLeft x))

/-- `f(t) k(x - t)` is integrable for `f ∈ L²`. -/
theorem integrable_mul_kernel {k f : (Fin d → ℝ) → ℝ} (hkc : Continuous k)
    (hks : HasCompactSupport k) (hf : MemLp f 2 volume) (x : Fin d → ℝ) :
    Integrable (fun t => f t * k (x - t)) := by
  have hk' : Continuous fun t => k (x - t) := hkc.comp (continuous_const.sub continuous_id)
  have hks' : HasCompactSupport fun t => k (x - t) :=
    hks.comp_homeomorph (Homeomorph.subLeft x)
  exact hf.integrable_mul (hk'.memLp_of_hasCompactSupport (p := 2) hks')

/-- `f(t)² k(x - t)` is integrable for `f ∈ L²`. -/
theorem integrable_sq_mul_kernel {k f : (Fin d → ℝ) → ℝ} (hkc : Continuous k)
    (hks : HasCompactSupport k) (hf : MemLp f 2 volume) (x : Fin d → ℝ) :
    Integrable (fun t => f t ^ 2 * k (x - t)) := by
  obtain ⟨B, hB⟩ := hkc.bounded_above_of_compact_support hks
  have hk' : Continuous fun t => k (x - t) := hkc.comp (continuous_const.sub continuous_id)
  refine (hf.integrable_sq.const_mul B).mono'
    (hf.integrable_sq.aestronglyMeasurable.mul hk'.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f t))]
  have := hB (x - t)
  rw [Real.norm_eq_abs] at this
  nlinarith [sq_nonneg (f t)]

/-- Mollification is additive in the function. -/
theorem mollify_sub {k f g : (Fin d → ℝ) → ℝ} (hkc : Continuous k) (hks : HasCompactSupport k)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : Fin d → ℝ) :
    mollify k (fun t => f t - g t) x = mollify k f x - mollify k g x := by
  simp only [mollify, sub_mul]
  exact integral_sub (integrable_mul_kernel hkc hks hf x) (integrable_mul_kernel hkc hks hg x)

/-- **Jensen's inequality for the mollifier**: `(k ⋆ f)² ≤ k ⋆ f²`. -/
theorem mollify_sq_le {k h : (Fin d → ℝ) → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∫ x, k x = 1)
    (hkc : Continuous k) (hks : HasCompactSupport k) (hh : MemLp h 2 volume)
    (x : Fin d → ℝ) : (mollify k h x) ^ 2 ≤ mollify k (fun t => h t ^ 2) x := by
  have ha := integrable_mul_kernel hkc hks hh x
  have hb := integrable_sq_mul_kernel hkc hks hh x
  have hc := integrable_kernel hkc hks x
  have hc1 : ∫ t, k (x - t) = 1 := by
    rw [integral_sub_left_eq_self k volume x]
    exact hk1
  obtain ⟨m, hm⟩ : ∃ m, mollify k h x = m := ⟨_, rfl⟩
  have hmi : ∫ t, h t * k (x - t) = m := hm
  have h0 : 0 ≤ ∫ t, (h t - m) ^ 2 * k (x - t) :=
    integral_nonneg fun t => mul_nonneg (sq_nonneg _) (hk0 _)
  have heq : (fun t => (h t - m) ^ 2 * k (x - t)) =
      fun t => (h t ^ 2 * k (x - t) - 2 * m * (h t * k (x - t))) + m ^ 2 * k (x - t) := by
    funext t
    ring
  have hint1 : Integrable (fun t => h t ^ 2 * k (x - t) - 2 * m * (h t * k (x - t))) :=
    hb.sub (ha.const_mul _)
  have hint2 : Integrable (fun t => m ^ 2 * k (x - t)) := hc.const_mul _
  have hint3 : Integrable (fun t => 2 * m * (h t * k (x - t))) := ha.const_mul _
  have h1 : ∫ t, (h t - m) ^ 2 * k (x - t) =
      (∫ t, h t ^ 2 * k (x - t)) - 2 * m * m + m ^ 2 := by
    rw [heq, integral_add hint1 hint2, integral_sub hb hint3, integral_const_mul,
      integral_const_mul, hmi, hc1]
    ring
  rw [hm]
  change m ^ 2 ≤ ∫ t, h t ^ 2 * k (x - t)
  nlinarith [h0, h1]

/-- **The mollifier is a contraction on `L²`.** -/
theorem integral_sq_mollify_le {k h : (Fin d → ℝ) → ℝ} (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∫ x, k x = 1) (hkd : ContDiff ℝ (⊤ : ℕ∞) k) (hks : HasCompactSupport k)
    (hh : MemLp h 2 volume) :
    Integrable (fun x => (mollify k h x) ^ 2) ∧
      ∫ x, (mollify k h x) ^ 2 ≤ ∫ x, h x ^ 2 := by
  have hkc : Continuous k := hkd.continuous
  have hkint : Integrable k := hkc.integrable_of_hasCompactSupport hks
  have hH2 : Integrable (fun t => h t ^ 2) := hh.integrable_sq
  have hconv : Integrable (fun x => mollify k (fun t => h t ^ 2) x) := by
    rw [mollify_eq_convolution]
    exact hH2.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hkint
  have hcont : Continuous (mollify k h) := by
    rw [mollify_eq_convolution]
    exact (hks.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (hh.locallyIntegrable one_le_two) hkd).continuous
  have hint : Integrable (fun x => (mollify k h x) ^ 2) :=
    hconv.mono' (hcont.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mollify_sq_le hk0 hk1 hkc hks hh x)
  refine ⟨hint, ?_⟩
  calc ∫ x, (mollify k h x) ^ 2 ≤ ∫ x, mollify k (fun t => h t ^ 2) x :=
        integral_mono hint hconv (fun x => mollify_sq_le hk0 hk1 hkc hks hh x)
    _ = ∫ x, h x ^ 2 := by
        have := integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hH2 hkint
        rw [mollify_eq_convolution]
        simpa [hk1] using this

/-- The square of the `L²` norm in terms of the integral of the square. -/
theorem integral_sq_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h 2 μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : eLpNorm h 2 μ ≤ ENNReal.ofReal δ) : ∫ x, h x ^ 2 ∂μ ≤ δ ^ 2 := by
  have hF : ‖hh.toLp h‖ ^ 2 = ∫ x, h x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp] with x hx
    change (hh.toLp h) x * (hh.toLp h) x = h x ^ 2
    rw [hx]
    ring
  have hn : ‖hh.toLp h‖ = (eLpNorm h 2 μ).toReal := Lp.norm_toLp h hh
  rw [← hF, hn]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hδ hle) 2

/-- A uniformly continuous function is uniformly approximated by its mollification. -/
theorem abs_mollify_sub_le {k g : (Fin d → ℝ) → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∫ x, k x = 1)
    (hkc : Continuous k) (hks : HasCompactSupport k) {r : ℝ}
    (hr : ∀ x, k x ≠ 0 → ‖x‖ < r) (hg : MemLp g 2 volume) {ε : ℝ}
    (hgε : ∀ x t, ‖x - t‖ < r → |g t - g x| ≤ ε) (x : Fin d → ℝ) :
    |mollify k g x - g x| ≤ ε := by
  have ha := integrable_mul_kernel hkc hks hg x
  have hc := integrable_kernel hkc hks x
  have hc1 : ∫ t, k (x - t) = 1 := by
    rw [integral_sub_left_eq_self k volume x]
    exact hk1
  have hdiff : mollify k g x - g x = ∫ t, (g t - g x) * k (x - t) := by
    have : ∫ t, (g t - g x) * k (x - t) =
        (∫ t, g t * k (x - t)) - g x * ∫ t, k (x - t) := by
      rw [← integral_const_mul, ← integral_sub ha (hc.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun t => by beta_reduce; ring)
    rw [this, hc1]
    simp [mollify]
  rw [hdiff]
  have hbound : ‖∫ t, (g t - g x) * k (x - t)‖ ≤ ∫ t, ε * k (x - t) := by
    refine norm_integral_le_of_norm_le (hc.const_mul ε) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 _)]
    by_cases hk : k (x - t) = 0
    · simp [hk]
    · exact mul_le_mul_of_nonneg_right (hgε x t (hr (x - t) hk)) (hk0 _)
  rw [integral_const_mul, hc1, mul_one] at hbound
  simpa using hbound

/-- Mollification vanishes away from the support of the function thickened by the kernel radius. -/
theorem mollify_eq_zero_of_notMem {k g : (Fin d → ℝ) → ℝ} {R : ℝ}
    (hkR : ∀ y, k y ≠ 0 → ‖y‖ ≤ R) {x : Fin d → ℝ}
    (hx : x ∉ tsupport g + Metric.closedBall (0 : Fin d → ℝ) R) : mollify k g x = 0 := by
  unfold mollify
  have h0 : ∀ t, g t * k (x - t) = 0 := by
    intro t
    by_contra hne
    have hg : g t ≠ 0 := left_ne_zero_of_mul hne
    have hk : k (x - t) ≠ 0 := right_ne_zero_of_mul hne
    have hmem : t + (x - t) ∈ tsupport g + Metric.closedBall (0 : Fin d → ℝ) R :=
      Set.add_mem_add (subset_tsupport g hg) (by simpa [Metric.mem_closedBall] using hkR _ hk)
    exact hx (by simpa using hmem)
  simp [h0]

/-- The normalised bump functions are admissible mollifier kernels. -/
theorem bump_normed_facts (ρ : ContDiffBump (0 : Fin d → ℝ)) :
    (∀ x, 0 ≤ ρ.normed volume x) ∧ (∫ x, ρ.normed volume x = 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ρ.normed volume) ∧ HasCompactSupport (ρ.normed volume) ∧
      (∀ x, ρ.normed volume x ≠ 0 → ‖x‖ < ρ.rOut) :=
  ⟨fun x => ρ.nonneg_normed (μ := volume) x, ρ.integral_normed (μ := volume),
    ρ.contDiff_normed (μ := volume), ρ.hasCompactSupport_normed (μ := volume),
    fun x hx => by
      have : x ∈ Metric.ball (0 : Fin d → ℝ) ρ.rOut := by
        rw [← ρ.support_normed_eq (μ := volume)]
        exact hx
      simpa using this⟩

/-- **Mollifications converge in `L²`** (Gilbarg–Trudinger, 2nd ed., §7.2, p. 148, Lemma 7.2):
if the radii of the bump functions tend to `0`, then `∫ (k_n ⋆ f - f)² → 0` for `f ∈ L²`. -/
theorem tendsto_integral_sq_mollify_sub {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 volume)
    {φ : ℕ → ContDiffBump (0 : Fin d → ℝ)} (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (mollify ((φ n).normed volume) f x - f x) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (η / 100) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_left _ _
  have hδη : δ ≤ η / 100 := by rw [hδdef]; exact min_le_right _ _
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  obtain ⟨g, hgc, hfg, hgcont, hgmem⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ).ne'
  have hfg2 : MemLp (fun x => f x - g x) 2 volume := hf.sub hgmem
  have hfgint : ∫ x, (f x - g x) ^ 2 ≤ δ ^ 2 := integral_sq_le_of_eLpNorm_le hfg2 hδ.le hfg
  -- the compact set carrying the approximation error
  obtain ⟨S, hSdef⟩ : ∃ S : Set (Fin d → ℝ),
      S = tsupport g + Metric.closedBall (0 : Fin d → ℝ) 1 := ⟨_, rfl⟩
  have hScomp : IsCompact S := by
    rw [hSdef]
    exact hgc.isCompact.add (isCompact_closedBall 0 1)
  have hSmeas : MeasurableSet S := hScomp.isClosed.measurableSet
  have hSfin : volume S < ⊤ := hScomp.measure_lt_top
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = volume.real S := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hVdef]; exact measureReal_nonneg
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min 1 (η / (100 * (V + 1))) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact min_le_left _ _
  have hεη : ε ≤ η / (100 * (V + 1)) := by rw [hεdef]; exact min_le_right _ _
  have hVε : V * ε ^ 2 ≤ η / 100 := by
    have h1 : ε ^ 2 ≤ ε := by nlinarith
    have h2 : (V + 1) * ε ≤ η / 100 := by
      calc (V + 1) * ε ≤ (V + 1) * (η / (100 * (V + 1))) := by gcongr
        _ = η / 100 := by field_simp
    nlinarith
  obtain ⟨δ', hδ'pos, hδ'⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hgcont) ε hε
  have hr0 : 0 < min δ' 1 := lt_min hδ'pos one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.eventually (gt_mem_nhds hr0))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  obtain ⟨hk0, hk1, hkd, hks, hksupp⟩ := bump_normed_facts (φ n)
  have hkc : Continuous ((φ n).normed volume) := hkd.continuous
  have hrn : (φ n).rOut < min δ' 1 := hN n hn
  have hr : ∀ x, (φ n).normed volume x ≠ 0 → ‖x‖ < min δ' 1 := fun x hx =>
    (hksupp x hx).trans hrn
  have hkR : ∀ x, (φ n).normed volume x ≠ 0 → ‖x‖ ≤ 1 := fun x hx =>
    ((hr x hx).trans_le (min_le_right _ _)).le
  set k := (φ n).normed volume
  -- uniform estimate for the continuous part
  have hunif : ∀ x, |mollify k g x - g x| ≤ ε := by
    refine abs_mollify_sub_le hk0 hk1 hkc hks hr hgmem (fun x t hxt => ?_)
    have h1 : dist t x < δ' := by
      rw [dist_comm, dist_eq_norm]
      exact hxt.trans_le (min_le_left _ _)
    have h2 := (hδ' h1).le
    rwa [Real.dist_eq] at h2
  -- the three pieces
  have hT1 := integral_sq_mollify_le hk0 hk1 hkd hks hfg2
  have hT3 : Integrable (fun x => (f x - g x) ^ 2) := hfg2.integrable_sq
  have : Fact (volume S < ⊤) := ⟨hSfin⟩
  have hU : Integrable (S.indicator fun _ => ε ^ 2) :=
    (integrable_indicator_iff hSmeas).2 (integrable_const _)
  have hUint : ∫ x, S.indicator (fun _ => ε ^ 2) x = V * ε ^ 2 := by
    rw [integral_indicator_const _ hSmeas, hVdef, smul_eq_mul]
  have hpt : ∀ x, (mollify k f x - f x) ^ 2 ≤
      3 * ((mollify k (fun t => f t - g t) x) ^ 2 + S.indicator (fun _ => ε ^ 2) x +
        (f x - g x) ^ 2) := by
    intro x
    have hsub := mollify_sub hkc hks hf hgmem x
    have hB : (mollify k g x - g x) ^ 2 ≤ S.indicator (fun _ => ε ^ 2) x := by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        have := abs_le.1 (hunif x)
        nlinarith
      · rw [Set.indicator_of_notMem hx]
        have hg0 : g x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hxg
          apply hx
          rw [hSdef]
          have h0 : (0 : Fin d → ℝ) ∈ Metric.closedBall (0 : Fin d → ℝ) 1 :=
            Metric.mem_closedBall_self zero_le_one
          have := Set.add_mem_add hxg h0
          rwa [add_zero] at this
        have hm0 : mollify k g x = 0 :=
          mollify_eq_zero_of_notMem hkR (by rw [← hSdef]; exact hx)
        simp [hg0, hm0]
    have hid : mollify k f x - f x =
        mollify k (fun t => f t - g t) x + (mollify k g x - g x) - (f x - g x) := by
      rw [hsub]; ring
    rw [hid]
    nlinarith [sq_nonneg (mollify k (fun t => f t - g t) x - (mollify k g x - g x)),
      sq_nonneg (mollify k (fun t => f t - g t) x + (f x - g x)),
      sq_nonneg ((mollify k g x - g x) + (f x - g x)), hB]
  have hab : Integrable (fun x => (mollify k (fun t => f t - g t) x) ^ 2 +
      S.indicator (fun _ => ε ^ 2) x) := hT1.1.add hU
  have hRint : Integrable (fun x => 3 * ((mollify k (fun t => f t - g t) x) ^ 2 +
      S.indicator (fun _ => ε ^ 2) x + (f x - g x) ^ 2)) :=
    (hab.add hT3).const_mul 3
  calc ∫ x, (mollify k f x - f x) ^ 2
      ≤ ∫ x, 3 * ((mollify k (fun t => f t - g t) x) ^ 2 + S.indicator (fun _ => ε ^ 2) x +
        (f x - g x) ^ 2) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hRint (ae_of_all _ hpt)
    _ = 3 * ((∫ x, (mollify k (fun t => f t - g t) x) ^ 2) +
        (∫ x, S.indicator (fun _ => ε ^ 2) x) + ∫ x, (f x - g x) ^ 2) := by
        rw [integral_const_mul, integral_add hab hT3, integral_add hT1.1 hU]
    _ ≤ 3 * (δ ^ 2 + V * ε ^ 2 + δ ^ 2) := by
        rw [hUint]
        have h1 : ∫ x, (mollify k (fun t => f t - g t) x) ^ 2 ≤ δ ^ 2 := hT1.2.trans hfgint
        linarith
    _ < η := by linarith

end LatticeProb.Elliptic.WeakDirichlet
