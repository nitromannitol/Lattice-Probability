import LatticeProb.Analysis.Schauder.HeatAverageDecay
import LatticeProb.Analysis.Schauder.SmoothKernelIntegral

/-!
# Joint regularity of heat averages at positive times

A compact forcing support is a fixed compact parameter space. Joint
smoothness provides the measurability of all spatial derivatives in time.
-/

namespace LatticeProb.Analysis.Schauder

open Set MeasureTheory

variable {d : ℕ}

private theorem contDiffOn_heatKernel_comp_sub :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × Euc d) × Euc d => heatKernel d p.1.1 (p.1.2 - p.2))
      {p | 0 < p.1.1} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have ht : 0 < p.1.1 := hp
  have hb : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × Euc d) × Euc d => 4 * Real.pi * q.1.1) p :=
    by fun_prop
  have hsub : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × Euc d) × Euc d => q.1.2 - q.2) p :=
    contDiffAt_fst.snd.sub contDiffAt_snd
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × Euc d) × Euc d => ‖q.1.2 - q.2‖ ^ 2) p :=
    (contDiff_norm_sq ℝ).contDiffAt.comp p hsub
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × Euc d) × Euc d =>
      -(‖q.1.2 - q.2‖ ^ 2) / (4 * q.1.1)) p :=
    hnorm.neg.div (by fun_prop) (by positivity)
  unfold heatKernel
  exact (hb.rpow_const_of_ne (by positivity)).mul (Real.contDiff_exp.contDiffAt.comp p hq)

/-- Heat averages of continuous compactly supported data are jointly smooth in positive time and space. -/
theorem contDiffOn_heatAverage_pos {f : Euc d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc d => heatAverage p.1 f p.2)
      {p | 0 < p.1} := by
  let S := tsupport f
  let μ : Measure S := (volume : Measure (Euc d)).comap Subtype.val
  have hS : MeasurableSet S := (isClosed_tsupport f).measurableSet
  have : CompactSpace S := isCompact_iff_compactSpace.mp hfc.isCompact
  have : IsFiniteMeasure μ := ⟨by
    change (volume : Measure (Euc d)).comap (Subtype.val : S → Euc d) univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hS).comap_apply, image_univ, Subtype.range_coe_subtype]
    exact hfc.isCompact.measure_lt_top⟩
  let K (p : (ℝ × Euc d) × Euc d) := heatKernel d p.1.1 (p.1.2 - p.2)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K {p | 0 < p.1.1} := contDiffOn_heatKernel_comp_sub
  have hKopen : IsOpen {p : (ℝ × Euc d) × Euc d | 0 < p.1.1} :=
    isOpen_lt continuous_const continuous_fst.fst
  have hU : IsOpen {p : ℝ × Euc d | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h := contDiffOn_integral_smul_kernel (ν := μ) hKopen hK hU
    (continuous_subtype_val : Continuous (Subtype.val : S → Euc d))
    (fun _ hp _ => hp) (hf.comp continuous_subtype_val)
  have he : (fun p : ℝ × Euc d => heatAverage p.1 f p.2) =
      fun p => ∫ y : S, f y • K (p, y) ∂μ := by
    funext p
    have he₀ : heatAverage p.1 f p.2 = ∫ y, f y • K (p, y) := by
      unfold heatAverage
      rw [← integral_sub_left_eq_self (fun y => f y • K (p, y)) volume p.2]
      simp only [K, sub_sub_cancel, smul_eq_mul, mul_comm (f _)]
    rw [he₀]
    change (∫ y, f y • K (p, y)) =
      ∫ y : S, f y • K (p, y) ∂((volume : Measure (Euc d)).comap Subtype.val)
    rw [integral_subtype_comap hS (fun y : Euc d => f y • K (p, y)), ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
    · have hy₀ : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [indicator_of_notMem hy, hy₀, zero_smul]
  rw [he]
  exact h

/-- The spatial derivative fields depend continuously on the positive time and the spatial point. -/
theorem contDiffOn_iteratedFDeriv_heatAverage_pos {f : Euc d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Euc d => iteratedFDeriv ℝ k (heatAverage p.1 f) p.2)
      {p | 0 < p.1} := by
  let W : Set (Euc d × ℝ) := {p | 0 < p.2}
  let K (p : Euc d × ℝ) := heatAverage p.2 f p.1
  have hW : IsOpen W := isOpen_lt continuous_const continuous_snd
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K W :=
    (contDiffOn_heatAverage_pos hf hfc).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun _ hp => hp)
  exact (contDiffOn_iteratedFDeriv_kernel hW hK k).comp
    (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hp => hp)

/-- The first and second spatial derivative fields are jointly smooth at positive times. -/
theorem contDiffOn_fderiv_heatAverage_pos {f : Euc d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc d => fderiv ℝ (heatAverage p.1 f) p.2)
      {p | 0 < p.1} ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc d => fderiv ℝ (fderiv ℝ (heatAverage p.1 f)) p.2)
      {p | 0 < p.1} := by
  let W : Set (Euc d × ℝ) := {p | 0 < p.2}
  let K (p : Euc d × ℝ) := heatAverage p.2 f p.1
  have hW : IsOpen W := isOpen_lt continuous_const continuous_snd
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K W :=
    (contDiffOn_heatAverage_pos hf hfc).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun _ hp => hp)
  have h1 := contDiffOn_fderiv_kernel hW hK
  have h2 := contDiffOn_fderiv_kernel hW h1
  exact ⟨h1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hp => hp),
    h2.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hp => hp)⟩

end LatticeProb.Analysis.Schauder
