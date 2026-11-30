import LatticeProb.Analysis.Elliptic.BoundaryLiftMass
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Derivatives of the boundary lift

Local compact support permits differentiation of the boundary lift under the integral.
-/

open MeasureTheory Filter Set Topology
open scoped Convolution

namespace LatticeProb.Elliptic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (ν : Measure V) [Measure.IsAddHaarMeasure ν]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem contDiffOn_iteratedFDeriv_boundaryLiftKernel {η : V → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k (boundaryLiftKernel η))
      {p : ℝ × V | 0 < p.1} := by
  let U : Set (ℝ × V) := {p | 0 < p.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  induction k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ (ℝ × V) ℝ).symm :
      ℝ →L[ℝ] (ℝ × V) [×0]→L[ℝ] ℝ).contDiff.comp_contDiffOn
        (contDiffOn_boundaryLiftKernel hη)
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × V) ℝ).symm :
      ((ℝ × V) →L[ℝ] (ℝ × V) [×k]→L[ℝ] ℝ) →L[ℝ]
        (ℝ × V) [×(k + 1)]→L[ℝ] ℝ).contDiff.comp_contDiffOn
          (ih.fderiv_of_isOpen (m := (⊤ : ℕ∞)) hU (by simp))

/-- The lift of a continuous datum is smooth on the positive half-space. -/
theorem contDiffOn_integral_boundaryLiftKernel_comp_sub_mul {η g : V → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hSupport : tsupport η ⊆ Metric.closedBall (0 : V) 1) (hg : Continuous g) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V => ∫ z, boundaryLiftKernel η (p.1, p.2 - z) * g z ∂ν)
      {p : ℝ × V | 0 < p.1} := by
  rintro ⟨s, x⟩ hs
  change 0 < s at hs
  apply ContDiffAt.contDiffWithinAt
  let U : Set ℝ := Set.Ioo (s / 2) (2 * s)
  let K : Set V := Metric.closedBall 0 (2 * s)
  let Φ : ℝ → V → ℝ := fun t y => boundaryLiftKernel η (t, y)
  have hU : IsOpen U := isOpen_Ioo
  have hK : IsCompact K := isCompact_closedBall 0 (2 * s)
  have hsU : s ∈ U := by simp only [U, Set.mem_Ioo]; constructor <;> linarith
  have hgs : ∀ t y, t ∈ U → y ∉ K → Φ t y = 0 := by
    intro t y ht hy
    have ht0 : 0 < t := by
      change s / 2 < t ∧ t < 2 * s at ht
      linarith [ht.1]
    have hy' : 2 * s < ‖y‖ := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hy
    have hty : t < ‖y‖ := (show t < 2 * s from ht.2).trans hy'
    have hz := iteratedFDeriv_boundaryLiftKernel_eq_zero_of_lt_norm hSupport 0 ht0 hty
    have hn : ‖boundaryLiftKernel η (t, y)‖ = 0 := by
      simpa only [norm_iteratedFDeriv_zero, norm_zero] using congrArg norm hz
    exact norm_eq_zero.mp hn
  have hreg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) (U ×ˢ Set.univ) := by
    apply (contDiffOn_boundaryLiftKernel hη).mono
    rintro ⟨t, y⟩ ht
    change (s / 2 < t ∧ t < 2 * s) ∧ y ∈ Set.univ at ht
    change 0 < t
    linarith [ht.1.1]
  have h := MeasureTheory.contDiffOn_convolution_right_with_param
    (μ := ν) (f := g) (g := Φ) (ContinuousLinearMap.mul ℝ ℝ)
    hU hK hgs hg.locallyIntegrable hreg
  have hn : U ×ˢ Set.univ ∈ 𝓝 (s, x) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hsU, Set.mem_univ x⟩
  have hlocal := h.contDiffAt hn
  simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', mul_comm, Φ]
    using hlocal

/-- Each differentiated translated kernel times a continuous datum is integrable. -/
theorem integrable_iteratedFDeriv_boundaryLiftKernel_comp_sub_smul {η g : V → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hSupport : tsupport η ⊆ Metric.closedBall (0 : V) 1) (hg : Continuous g)
    (k : ℕ) {s : ℝ} (hs : 0 < s) (x : V) :
    Integrable (fun z => g z • iteratedFDeriv ℝ k (boundaryLiftKernel η) (s, x - z)) ν := by
  have hcont : Continuous (fun y : V => iteratedFDeriv ℝ k (boundaryLiftKernel η) (s, y)) := by
    apply (contDiffOn_iteratedFDeriv_boundaryLiftKernel hη k).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id)
    intro y
    exact hs
  have hks : HasCompactSupport (fun z : V =>
      iteratedFDeriv ℝ k (boundaryLiftKernel η) (s, x - z)) := by
    refine HasCompactSupport.intro (isCompact_closedBall x s) fun z hz => ?_
    have hz' : s < ‖x - z‖ := by
      simpa only [Metric.mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] using hz
    exact iteratedFDeriv_boundaryLiftKernel_eq_zero_of_lt_norm hSupport k hs hz'
  exact (hg.smul (hcont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hks.smul_left

/-- The integral of any derivative kernel has the expected Fréchet derivative. -/
theorem hasFDerivAt_integral_iteratedFDeriv_boundaryLiftKernel_comp_sub_smul
    {η g : V → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hSupport : tsupport η ⊆ Metric.closedBall (0 : V) 1) (hg : Continuous g)
    (k : ℕ) {s : ℝ} (hs : 0 < s) (x : V) :
    HasFDerivAt (fun p : ℝ × V => ∫ z,
      g z • iteratedFDeriv ℝ k (boundaryLiftKernel η) (p.1, p.2 - z) ∂ν)
      (∫ z, g z • fderiv ℝ (iteratedFDeriv ℝ k (boundaryLiftKernel η)) (s, x - z) ∂ν)
      (s, x) := by
  let U : Set ℝ := Set.Ioo (s / 2) (2 * s)
  let K : Set V := Metric.closedBall 0 (2 * s)
  let Φ : ℝ → V → (ℝ × V) [×k]→L[ℝ] ℝ := fun t y =>
    iteratedFDeriv ℝ k (boundaryLiftKernel η) (t, y)
  have hU : IsOpen U := isOpen_Ioo
  have hK : IsCompact K := isCompact_closedBall 0 (2 * s)
  have hsU : s ∈ U := by simp only [U, Set.mem_Ioo]; constructor <;> linarith
  have hgs : ∀ t y, t ∈ U → y ∉ K → Φ t y = 0 := by
    intro t y ht hy
    have ht0 : 0 < t := by
      change s / 2 < t ∧ t < 2 * s at ht
      linarith [ht.1]
    have hy' : 2 * s < ‖y‖ := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hy
    exact iteratedFDeriv_boundaryLiftKernel_eq_zero_of_lt_norm hSupport k ht0
      ((show t < 2 * s from ht.2).trans hy')
  have hreg : ContDiffOn ℝ 1 (Function.uncurry Φ) (U ×ˢ Set.univ) := by
    apply ((contDiffOn_iteratedFDeriv_boundaryLiftKernel hη k).of_le (by simp)).mono
    rintro ⟨t, y⟩ ht
    change (s / 2 < t ∧ t < 2 * s) ∧ y ∈ Set.univ at ht
    change 0 < t
    linarith [ht.1.1]
  let L : ℝ →L[ℝ] ((ℝ × V) [×k]→L[ℝ] ℝ) →L[ℝ] ((ℝ × V) [×k]→L[ℝ] ℝ) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  have h := MeasureTheory.hasFDerivAt_convolution_right_with_param
    (μ := ν) (f := g) (g := Φ) L hU hK hgs hg.locallyIntegrable hreg (s, x) hsU
  have hL (c : ℝ) (A : (ℝ × V) →L[ℝ] (ℝ × V) [×k]→L[ℝ] ℝ) :
      L.precompR (ℝ × V) c A = c • A := by
    apply ContinuousLinearMap.ext
    intro v
    simp [L]
  have hΦ : (↿Φ : ℝ × V → (ℝ × V) [×k]→L[ℝ] ℝ) =
      iteratedFDeriv ℝ k (boundaryLiftKernel η) := by
    funext p
    rfl
  rw [hΦ] at h
  simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, hL, Φ, L]
    using h

/-- Every derivative of the lift is the integral of the corresponding derivative kernel. -/
theorem iteratedFDeriv_integral_boundaryLiftKernel_comp_sub_mul {η g : V → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hSupport : tsupport η ⊆ Metric.closedBall (0 : V) 1) (hg : Continuous g)
    (k : ℕ) {s : ℝ} (hs : 0 < s) (x : V) :
    iteratedFDeriv ℝ k
      (fun p : ℝ × V => ∫ z, boundaryLiftKernel η (p.1, p.2 - z) * g z ∂ν) (s, x) =
      ∫ z, g z • iteratedFDeriv ℝ k (boundaryLiftKernel η) (s, x - z) ∂ν := by
  induction k generalizing s x with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let e := (continuousMultilinearCurryFin0 ℝ (ℝ × V) ℝ).symm.toContinuousLinearEquiv
    change e (∫ z, boundaryLiftKernel η (s, x - z) * g z ∂ν) = _
    rw [← e.integral_comp_comm (fun z => boundaryLiftKernel η (s, x - z) * g z)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    change e (boundaryLiftKernel η (s, x - z) * g z) =
      g z • e (boundaryLiftKernel η (s, x - z))
    rw [mul_comm]
    exact e.map_smul (g z) _
  | succ k ih =>
    have hpositive : IsOpen {p : ℝ × V | 0 < p.1} :=
      isOpen_lt continuous_const continuous_fst
    have heq : iteratedFDeriv ℝ k
        (fun p : ℝ × V => ∫ z, boundaryLiftKernel η (p.1, p.2 - z) * g z ∂ν) =ᶠ[𝓝 (s, x)]
        (fun p : ℝ × V => ∫ z, g z •
          iteratedFDeriv ℝ k (boundaryLiftKernel η) (p.1, p.2 - z) ∂ν) := by
      filter_upwards [hpositive.mem_nhds hs] with p hp
      exact ih hp p.2
    have hd := hasFDerivAt_integral_iteratedFDeriv_boundaryLiftKernel_comp_sub_smul
      ν hη hSupport hg k hs x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq.fderiv_eq, hd.fderiv]
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => ℝ × V) ℝ).symm.toContinuousLinearEquiv
    change e (∫ z, g z • fderiv ℝ (iteratedFDeriv ℝ k (boundaryLiftKernel η))
      (s, x - z) ∂ν) = _
    rw [← ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := ν) e
      (fun z => g z • fderiv ℝ (iteratedFDeriv ℝ k (boundaryLiftKernel η)) (s, x - z))]
    apply integral_congr_ae
    filter_upwards with z
    rw [map_smul]
    rfl

/-- A Hölder datum gives the expected homogeneous bound after removing the quadratic trace. -/
theorem exists_norm_iteratedFDeriv_boundaryLift_sub_quadratic_le
    {η : V → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hSupport : tsupport η ⊆ Metric.closedBall (0 : V) 1)
    (hMass : ∫ z, η z ∂ν = 1)
    {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : V → ℝ} (_ : Continuous g) {H : ℝ} (_ : 0 ≤ H),
      (∀ x y, |g x - g y| ≤ H * ‖x - y‖ ^ σ) →
      ∀ (s : ℝ), 0 < s → ∀ x : V,
        ‖iteratedFDeriv ℝ k
          (fun p : ℝ × V => (∫ z, boundaryLiftKernel η (p.1, p.2 - z) * g z ∂ν)
            - p.1 ^ 2 / 2 * g x) (s, x)‖ ≤ C * H * s ^ (2 + σ - k) := by
  obtain ⟨C₀, hC₀, hkernel⟩ := exists_norm_iteratedFDeriv_boundaryLiftKernel_le hη hSupport k
  let U₁ : Set V := Metric.closedBall 0 1
  refine ⟨C₀ * ν.real U₁, mul_nonneg hC₀ measureReal_nonneg, ?_⟩
  intro g hg H hH hHolder s hs x
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall (0 : V) 1).of_isClosed_subset (isClosed_tsupport η) hSupport
  let w : V → ℝ := fun z => g z - g x
  have hw : Continuous w := hg.sub continuous_const
  have hpositive : IsOpen {p : ℝ × V | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have heq : (fun p : ℝ × V => (∫ z, boundaryLiftKernel η (p.1, p.2 - z) * g z ∂ν)
      - p.1 ^ 2 / 2 * g x) =ᶠ[𝓝 (s, x)]
      (fun p : ℝ × V => ∫ z, boundaryLiftKernel η (p.1, p.2 - z) * w z ∂ν) := by
    filter_upwards [hpositive.mem_nhds hs] with p hp
    have hkg : Integrable (fun z => boundaryLiftKernel η (p.1, p.2 - z) * g z) ν :=
      integrable_boundaryLiftKernel_comp_sub_mul ν hη.continuous hηc hg hp p.2
    have hk : Integrable (fun z => boundaryLiftKernel η (p.1, p.2 - z)) ν := by
      simpa only [mul_one] using
        (integrable_boundaryLiftKernel_comp_sub_mul (g := fun _ => 1)
          ν hη.continuous hηc continuous_const hp p.2)
    have hconst : (∫ z, boundaryLiftKernel η (p.1, p.2 - z) * g x ∂ν) =
        p.1 ^ 2 / 2 * g x := by
      rw [integral_mul_const, integral_boundaryLiftKernel_comp_sub ν hMass p.1 hp p.2]
    rw [← hconst, ← integral_sub hkg (hk.mul_const (g x))]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [w]
    ring
  rw [(heq.iteratedFDeriv ℝ k).self_of_nhds,
    iteratedFDeriv_integral_boundaryLiftKernel_comp_sub_mul ν hη hSupport hw k hs x]
  let B : Set V := Metric.closedBall x s
  let A : ℝ := H * s ^ σ * (C₀ * s ^ (2 - (Module.finrank ℝ V : ℝ) - (k : ℝ)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hboundInt : Integrable (B.indicator (fun _ => A)) ν := by
    rw [integrable_indicator_iff hB]
    exact integrableOn_const ((isCompact_closedBall x s).measure_ne_top)
  have hpoint : ∀ z, ‖w z • iteratedFDeriv ℝ k (boundaryLiftKernel η) (s, x - z)‖ ≤
      B.indicator (fun _ => A) z := by
    intro z
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_eq_abs]
      have hdist : ‖z - x‖ ≤ s := by
        simpa only [B, Metric.mem_closedBall, dist_eq_norm] using hz
      have hpow : ‖z - x‖ ^ σ ≤ s ^ σ :=
        Real.rpow_le_rpow (norm_nonneg _) hdist hσ.le
      have hwz : |w z| ≤ H * s ^ σ := by
        calc
          _ ≤ H * ‖z - x‖ ^ σ := hHolder z x
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow hH
      have hkz := hkernel s hs (x - z)
      dsimp [A]
      exact mul_le_mul hwz hkz (norm_nonneg _) (mul_nonneg hH (Real.rpow_nonneg hs.le σ))
    · have hz' : s < ‖x - z‖ := by
        simpa only [B, Metric.mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] using hz
      rw [Set.indicator_of_notMem hz,
        iteratedFDeriv_boundaryLiftKernel_eq_zero_of_lt_norm hSupport k hs hz', smul_zero,
        norm_zero]
  have hpow : s ^ (2 - (Module.finrank ℝ V : ℝ) - (k : ℝ)) * s ^ σ *
      s ^ (Module.finrank ℝ V) = s ^ (2 + σ - (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    ring
  calc
    _ ≤ ∫ z, B.indicator (fun _ => A) z ∂ν :=
      norm_integral_le_of_norm_le hboundInt (Eventually.of_forall hpoint)
    _ = ν.real B * A := by rw [integral_indicator_const A hB, smul_eq_mul]
    _ = _ := by
      rw [show ν.real B = s ^ (Module.finrank ℝ V) * ν.real U₁ from
        Measure.addHaar_real_closedBall' ν x hs.le]
      dsimp [A]
      rw [← hpow]
      ring

end LatticeProb.Elliptic
