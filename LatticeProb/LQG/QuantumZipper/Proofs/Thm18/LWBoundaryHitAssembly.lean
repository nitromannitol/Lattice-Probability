import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWTraceGeneration
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWCloseTraceAlive
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWSemicircleProbability
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWBoundaryHit

/-!
# Boundary hitting from conformal-radius estimates

The uniform conformal-radius estimate and nullity of fixed nonzero real trace
points imply the boundary disk estimate through trace generation and a dyadic
semicircle cover.
-/

noncomputable section

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.RS QuantumZipper.FwdClock

/-- The full-range conformal-radius probability input. -/
def UniformRadiusBound (κ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∀ z ∈ H, ∀ r : ℝ, 0 < r → r ≤ z.im / 2 →
      P {ω | ∃ t ≥ (0 : ℝ), z ∉ fwdHull (drive κ B ω) t ∧
        Real.exp (fwdLogCR (drive κ B ω) t z) < r} ≤
        ENNReal.ofReal (C * (r / z.im) ^ (1 - κ / 8) *
          (z.im / ‖z‖) ^ (8 / κ - 1))

/-- The trace does not hit any specified nonzero real point. -/
def FixedRealTraceNull (κ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ x : ℝ, x ≠ 0 →
      P {ω | ∃ t : ℝ, 0 ≤ t ∧ sleTrace κ B ω t = (x : ℂ)} = 0

/-- The uniform-radius input yields the interior ball estimate used in the semicircle cover. -/
theorem exists_measure_trace_hits_small_ball_le {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8)
    (hR : UniformRadiusBound κ) :
    ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z ∈ H,
        P {ω | ∃ t : ℝ, 0 ≤ t ∧ dist (sleTrace κ B ω t) z < c * z.im} ≤
          ENNReal.ofReal (A * (z.im / ‖z‖) ^ (8 / κ - 1)) := by
  obtain ⟨C, hbound⟩ := hR
  let A := max C 0
  have hA : 0 ≤ A := le_max_right C 0
  let k := CA.Koebe.koebeCovConst
  have hk : 0 < k := CA.Koebe.koebeCovConst_pos
  let c := min 1 k / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c < 1 := by dsimp [c]; linarith [min_le_left (1 : ℝ) k]
  have hck : 4 * c ≤ k := by dsimp [c]; linarith [min_le_right (1 : ℝ) k]
  refine ⟨c, A, hc, hA, ?_⟩
  intro Ω _ P _ B hB z hz
  have hy : 0 < z.im := hz
  have hr : 0 < c * z.im / k := div_pos (mul_pos hc hy) hk
  have hrhalf : c * z.im / k ≤ z.im / 2 := by
    rw [div_le_iff₀ hk]
    have hm := mul_le_mul_of_nonneg_right hck hy.le
    nlinarith
  have hq : (c * z.im / k) / z.im ≤ 1 := by
    apply (div_le_one hy).2
    linarith
  have hα : 0 ≤ 1 - κ / 8 := by linarith
  have hfactor : ((c * z.im / k) / z.im) ^ (1 - κ / 8) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hr.le hy.le) hq hα
  have hβ0 : 0 ≤ (z.im / ‖z‖) ^ (8 / κ - 1) := Real.rpow_nonneg (by positivity) _
  obtain ⟨δ, hδ, hgood⟩ := ae_sleTrace_good hB hκ hκ8
  have hevent : ∀ᵐ ω ∂P,
      ω ∈ {ω | ∃ t : ℝ, 0 ≤ t ∧ dist (sleTrace κ B ω t) z < c * z.im} →
      ω ∈ {ω | ∃ t ≥ (0 : ℝ), z ∉ fwdHull (drive κ B ω) t ∧
        Real.exp (fwdLogCR (drive κ B ω) t z) < c * z.im / k} := by
    filter_upwards [hgood, hB.cont, hB.eval_zero_ae_eq_zero] with ω hgoodω hBc hB0
    rintro ⟨T, hT, hclose⟩
    have hW : Continuous (drive κ B ω) := drive_continuous hBc
    have hW0 : drive κ B ω 0 = 0 := drive_zero hB0
    have hcont : ContinuousOn (trace (drive κ B ω)) (Icc 0 T) :=
      hgoodω.2.1.mono Icc_subset_Ici_self
    obtain ⟨D, hD⟩ := hgoodω.2.2 ⌈T⌉₊
    have hD' : ∀ s ∈ Icc (0 : ℝ) T, ∀ y ∈ Ioc (0 : ℝ) 1,
        ‖fwdMapInv (drive κ B ω) s (y * Complex.I) - trace (drive κ B ω) s‖ ≤ D * y ^ δ := by
      intro s hs y hy'
      exact hD s ⟨hs.1, hs.2.trans (Nat.le_ceil T)⟩ y hy'
    have hunif := tendstoUniformlyOn_fwdMapInv_mul_I_of_bound hδ hD'
    have hlim : ∀ s ∈ Icc (0 : ℝ) T,
        Tendsto (fun y : ℝ => fwdMapInv (drive κ B ω) s (y * Complex.I)) (𝓝[>] 0)
          (𝓝 (trace (drive κ B ω) s)) := fun s hs => hunif.tendsto_at hs
    have hgen : ∀ s ∈ Icc (0 : ℝ) T, ∀ q ∈ H \ fwdHull (drive κ B ω) s,
        H \ fwdHull (drive κ B ω) s =
          connectedComponentIn (H \ trace (drive κ B ω) '' Icc 0 s) q := by
      intro s hs q hq'
      have hsub : Icc (0 : ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
      exact compl_fwdHull_eq_connectedComponentIn hW hW0 hs.1 (hunif.mono hsub)
        (hcont.mono hsub) hq'
    have hε : c * z.im < z.im := by nlinarith
    have hclose' : dist z (trace (drive κ B ω) T) < c * z.im := by
      simpa only [sleTrace, dist_comm] using hclose
    obtain ⟨s, hs, _, halive, hsmall⟩ :=
      exists_small_fwdLogCR_of_close_trace hW hW0 hT hz hε hcont hlim hgen hclose'
    exact ⟨s, hs.1, halive.2, hsmall⟩
  refine (measure_mono_ae hevent).trans ((hbound P B hB z hz _ hr hrhalf).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have : C * ((c * z.im / k) / z.im) ^ (1 - κ / 8) ≤ A := by
    calc
      _ ≤ A * ((c * z.im / k) / z.im) ^ (1 - κ / 8) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ ≤ A := mul_le_of_le_one_right hA hfactor
  exact mul_le_mul_of_nonneg_right this hβ0

/-- The uniform-radius and fixed-real-point inputs imply the boundary hitting statement. -/
theorem bdryHitStmt_of_uniformRadiusBound_of_fixedRealTraceNull {κ : ℝ}
    (hκ : 0 < κ) (hκ8 : κ < 8) (hR : UniformRadiusBound κ)
    (hreal : FixedRealTraceNull κ) : BdryHitStmt κ := by
  have hβ : 0 < 8 / κ - 1 := by rw [sub_pos, lt_div_iff₀ hκ]; linarith
  obtain ⟨c, A, hc, hA, hball⟩ := exists_measure_trace_hits_small_ball_le hκ hκ8 hR
  obtain ⟨C, hC, hsem⟩ := exists_measure_trace_hits_open_semicircle_le hc hβ hA
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ B hB x r hr hrx
  have hplus : x + r ≠ 0 := by
    intro h
    have hx : x = -r := by linarith
    rw [hx, abs_neg, abs_of_pos hr] at hrx
    linarith
  have hminus : x - r ≠ 0 := by
    intro h
    have hx : x = r := by linarith
    rw [hx, abs_of_pos hr] at hrx
    linarith
  have hnullplus := measure_eq_zero_iff_ae_notMem.1 (hreal P B hB (x + r) hplus)
  have hnullminus := measure_eq_zero_iff_ae_notMem.1 (hreal P B hB (x - r) hminus)
  obtain ⟨δ, hδ, hgood⟩ := ae_sleTrace_good hB hκ hκ8
  have hevent : ∀ᵐ ω ∂P,
      ω ∈ {ω | ∃ t : ℝ, 0 ≤ t ∧ ‖sleTrace κ B ω t - (x : ℂ)‖ < r} →
      ω ∈ {ω | ∃ t : ℝ, 0 ≤ t ∧ ‖sleTrace κ B ω t - (x : ℂ)‖ = r ∧
        0 < (sleTrace κ B ω t).im} := by
    filter_upwards [hgood, hB.cont, hB.eval_zero_ae_eq_zero, hnullplus, hnullminus]
      with ω hgoodω hBc hB0 hnp hnm
    rintro ⟨t, ht, hhit⟩
    have hW : Continuous (drive κ B ω) := drive_continuous hBc
    have hW0 : drive κ B ω 0 = 0 := drive_zero hB0
    have him : ∀ s ∈ Icc 0 t, 0 ≤ (sleTrace κ B ω s).im := by
      intro s hs
      obtain ⟨D, hD⟩ := hgoodω.2.2 ⌈s⌉₊
      have hsN : s ∈ Icc (0 : ℝ) ⌈s⌉₊ := ⟨hs.1, Nat.le_ceil s⟩
      have hunif := tendstoUniformlyOn_fwdMapInv_mul_I_of_bound hδ hD
      have hl := hunif.tendsto_at hsN
      refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp hl) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (fwdMapInv_mem_H hW hW0 hs.1 (mul_I_mem_H hy)).le
    have hcont : ContinuousOn (sleTrace κ B ω) (Icc 0 t) :=
      hgoodω.2.1.mono Icc_subset_Ici_self
    obtain ⟨s, hs, heq, hsIm⟩ := exists_closed_semicircle_crossing ht hcont
      hgoodω.1 him (by linarith) hhit.le
    by_cases hpositive : 0 < (sleTrace κ B ω s).im
    · exact ⟨s, hs.1, heq, hpositive⟩
    · have himzero : (sleTrace κ B ω s).im = 0 := by linarith
      have hrealpoint : ((sleTrace κ B ω s).re : ℂ) = sleTrace κ B ω s := by
        apply Complex.ext <;> simp [himzero]
      have hre : |(sleTrace κ B ω s).re - x| = r := by
        rw [← hrealpoint, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at heq
        exact heq
      rcases (abs_eq hr.le).1 hre with h | h
      · have he : sleTrace κ B ω s = ((x + r : ℝ) : ℂ) := by
          rw [← hrealpoint]
          congr 1
          linarith
        exact False.elim (hnp ⟨s, hs.1, he⟩)
      · have he : sleTrace κ B ω s = ((x - r : ℝ) : ℂ) := by
          rw [← hrealpoint]
          congr 1
          linarith
        exact False.elim (hnm ⟨s, hs.1, he⟩)
  refine (measure_mono_ae hevent).trans ?_
  exact hsem P (sleTrace κ B) (fun z hz => hball P B hB z hz) x r hr hrx

end QuantumZipper.Thm18Asm.LWFar
