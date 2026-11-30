import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWTamedRealForward
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWBoundaryGapStop
import LatticeProb.LQG.QuantumZipper.SLE.Defs

/-!
# The truncated real two-point Loewner process

The two real coordinates solve the same Brownian-driven integral equation
with a bounded Lipschitz drift as long as their common cutoff is in force.
-/

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped NNReal

namespace QuantumZipper.Thm18Asm.LWFar

/-- The bounded drift of the pair of positive coordinates. -/
def realGapDrift (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 / max c z.1, 2 / max c z.2)

/-- The real pair driven by a common Brownian sample path. -/
def realGapProcess {Ω : Type*} (κ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (c x y : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  (tamedRealForward (drive κ B ω) c x t, tamedRealForward (drive κ B ω) c y t)

/-- The truncated drift is globally Lipschitz with the scalar cutoff bound. -/
theorem lipschitz_realGapDrift {c : ℝ} (hc : 0 < c) :
    LipschitzWith (Real.toNNReal (2 / c ^ 2)) (realGapDrift c) := by
  have h : LipschitzWith (Real.toNNReal (2 / c ^ 2))
      (fun x : ℝ => 2 / max c x) := by
    have h₀ := lipschitz_realFwdField (W := fun _ => 0) hc 0
    change LipschitzWith (Real.toNNReal (2 / c ^ 2))
      (fun x : ℝ => 2 / max c (x - 0)) at h₀
    simpa only [sub_zero] using h₀
  change LipschitzWith (Real.toNNReal (2 / c ^ 2))
    (fun z : ℝ × ℝ => (2 / max c z.1, 2 / max c z.2))
  simpa only [Function.comp_def, mul_one, max_self] using
    (h.comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))).prodMk
      (h.comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)))

/-- The uniform bound on the truncated drift of the pair. -/
theorem norm_realGapDrift_le {c : ℝ} (hc : 0 < c) (z : ℝ × ℝ) :
    ‖realGapDrift c z‖ ≤ 2 / c := by
  simp only [realGapDrift, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨by simpa only [realFwdField, sub_zero] using
    abs_realFwdField_le (W := fun _ => 0) hc 0 z.1,
    by simpa only [realFwdField, sub_zero] using
      abs_realFwdField_le (W := fun _ => 0) hc 0 z.2⟩

/-- The drift truncation is inactive throughout the localization box. -/
theorem realGapDrift_eq_of_mem_box {c g M : ℝ} (hg : 0 < g) {z : ℝ × ℝ}
    (hz : z ∈ realGapBox c g M) : realGapDrift c z = (2 / z.1, 2 / z.2) := by
  have hcz : c ≤ z.2 := hz.1.trans ((le_add_of_nonneg_right hg.le).trans hz.2.1)
  simp only [realGapDrift, max_eq_right hz.1, max_eq_right hcz]

/-- Both coordinates start at the specified real points. -/
theorem realGapProcess_zero {Ω : Type*} {κ c x y : ℝ} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : Continuous (B · ω)) (hB0 : B 0 ω = 0) (hc : 0 < c) :
    realGapProcess κ B c x y 0 ω = (x, y) :=
  Prod.ext (tamedRealForward_zero (drive_continuous hBc) (drive_zero hB0) hc)
    (tamedRealForward_zero (drive_continuous hBc) (drive_zero hB0) hc)

/-- The real pair has additive noise in the common negative direction. -/
theorem realGapProcess_integralEq {Ω : Type*} {κ c x y : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hBc : ∀ ω, Continuous (B · ω)) (hc : 0 < c) (ω : Ω) (t : ℝ≥0) :
    realGapProcess κ B c x y t ω = (x, y) +
      (∫ r in (0 : ℝ)..t, realGapDrift c (realGapProcess κ B c x y r.toNNReal ω)) +
      B t ω • (-Real.sqrt κ, -Real.sqrt κ) := by
  let W := drive κ B ω
  have hW := drive_continuous (κ := κ) (hBc ω)
  let f : ℝ → ℝ × ℝ := fun r => realGapDrift c (realGapProcess κ B c x y r.toNNReal ω)
  let g : ℝ → ℝ × ℝ := fun r =>
    (2 / max c (tamedRealForward W c x r), 2 / max c (tamedRealForward W c y r))
  have heq : EqOn f g (uIcc 0 (t : ℝ)) := by
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [f, g, realGapDrift, realGapProcess, W, Real.coe_toNNReal _ hr.1]
  have hg : ContinuousOn g (Icc 0 (t : ℝ)) := by
    have h (a : ℝ) : ContinuousOn (fun r => (2 : ℝ) / max c (tamedRealForward W c a r))
        (Icc 0 (t : ℝ)) :=
      continuousOn_const.div
        (continuous_max.comp_continuousOn (continuousOn_const.prodMk
          (continuousOn_tamedRealForward hW hc t.coe_nonneg)))
        (fun _ _ => (hc.trans_le (le_max_left _ _)).ne')
    exact (h x).prodMk (h y)
  have hi : IntervalIntegrable g volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le t.coe_nonneg]
  have hI : (∫ r in (0 : ℝ)..t, f r) = ∫ r in (0 : ℝ)..t, g r :=
    intervalIntegral.integral_congr heq
  change _ = (x, y) + (∫ r in (0 : ℝ)..t, f r) + _
  rw [hI]
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hi
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi
  apply Prod.ext
  · change tamedRealForward W c x t = x + (∫ r in (0 : ℝ)..t, g r).1 + B t ω * -Real.sqrt κ
    change (∫ r in (0 : ℝ)..t, (g r).1) = (∫ r in (0 : ℝ)..t, g r).1 at h1
    rw [← h1, tamedRealForward_integralEq hW hc t.coe_nonneg]
    dsimp only [g, W, drive]
    rw [Real.toNNReal_coe]
    ring
  · change tamedRealForward W c y t = y + (∫ r in (0 : ℝ)..t, g r).2 + B t ω * -Real.sqrt κ
    change (∫ r in (0 : ℝ)..t, (g r).2) = (∫ r in (0 : ℝ)..t, g r).2 at h2
    rw [← h2, tamedRealForward_integralEq hW hc t.coe_nonneg]
    dsimp only [g, W, drive]
    rw [Real.toNNReal_coe]
    ring

end QuantumZipper.Thm18Asm.LWFar
