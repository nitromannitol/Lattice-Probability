import LatticeProb.Analysis.Elliptic.BoundaryLiftKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Mass of the boundary lift kernel

The tangential mass of the scaled kernel equals one half of the square of the normal coordinate.
-/

open MeasureTheory Filter Set Topology
open scoped Convolution

namespace LatticeProb.Elliptic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (ν : Measure V) [Measure.IsAddHaarMeasure ν]

/-- The tangential integral of the translated kernel is its quadratic mass. -/
theorem integral_boundaryLiftKernel_comp_sub {η : V → ℝ}
    (hη : ∫ z, η z ∂ν = 1) (s : ℝ) (hs : 0 < s) (x : V) :
    ∫ z, boundaryLiftKernel η (s, x - z) ∂ν = s ^ 2 / 2 := by
  have htranslate : (∫ z, boundaryLiftKernel η (s, x - z) ∂ν) =
      ∫ z, boundaryLiftKernel η (s, -z) ∂ν := by
    simpa only [neg_sub] using (integral_sub_right_eq_self (μ := ν)
      (fun y => boundaryLiftKernel η (s, -y)) x)
  have hneg : (∫ z, boundaryLiftKernel η (s, -z) ∂ν) =
      ∫ z, boundaryLiftKernel η (s, z) ∂ν := by
    simpa [abs_inv, abs_pow] using
      (Measure.integral_comp_smul ν (fun y => boundaryLiftKernel η (s, y)) (-1))
  rw [htranslate, hneg]
  simp only [boundaryLiftKernel, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg ν η hs.le, hη, smul_eq_mul, mul_one]
  rw [← Real.rpow_natCast]
  have hp : s ^ (2 - (Module.finrank ℝ V : ℝ)) *
      s ^ (Module.finrank ℝ V : ℝ) = s ^ (2 : ℕ) := by
    rw [← Real.rpow_add hs]
    have h : 2 - (Module.finrank ℝ V : ℝ) + (Module.finrank ℝ V : ℝ) = 2 := by ring
    rw [h, Real.rpow_two]
  calc
    _ = (s ^ (2 - (Module.finrank ℝ V : ℝ)) *
        s ^ (Module.finrank ℝ V : ℝ)) / 2 := by ring
    _ = _ := by rw [hp]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A spatial slice of the kernel has compact support. -/
theorem hasCompactSupport_boundaryLiftKernel {η : V → ℝ} (hη : HasCompactSupport η)
    {s : ℝ} (hs : 0 < s) : HasCompactSupport (fun x : V => boundaryLiftKernel η (s, x)) := by
  have h := hη.comp_smul (inv_ne_zero hs.ne')
  exact h.mul_left

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Multiplying the translated kernel by any continuous datum preserves compact support. -/
theorem hasCompactSupport_boundaryLiftKernel_comp_sub_mul {η g : V → ℝ}
    (hη : HasCompactSupport η) {s : ℝ} (hs : 0 < s) (x : V) :
    HasCompactSupport (fun z => boundaryLiftKernel η (s, x - z) * g z) := by
  have hk := (hasCompactSupport_boundaryLiftKernel hη hs).comp_homeomorph (Homeomorph.subLeft x)
  exact hk.mul_right

omit [FiniteDimensional ℝ V] in
/-- The translated kernel times a continuous datum is integrable. -/
theorem integrable_boundaryLiftKernel_comp_sub_mul {η g : V → ℝ}
    (hη : Continuous η) (hηc : HasCompactSupport η) (hg : Continuous g)
    {s : ℝ} (hs : 0 < s) (x : V) :
    Integrable (fun z => boundaryLiftKernel η (s, x - z) * g z) ν := by
  have hk : Continuous (fun z : V => boundaryLiftKernel η (s, x - z)) := by
    change Continuous (fun z : V => (s ^ (2 - (Module.finrank ℝ V : ℝ)) / 2) *
      η (s⁻¹ • (x - z)))
    have harg : Continuous (fun z : V => s⁻¹ • (x - z)) :=
      (continuous_const.sub continuous_id).const_smul (s⁻¹ : ℝ)
    exact continuous_const.mul (hη.comp harg)
  exact (hk.mul hg).integrable_of_hasCompactSupport
    (hasCompactSupport_boundaryLiftKernel_comp_sub_mul hηc hs x)

/-- Differentiating the lift integral differentiates the kernel in both variables. -/
theorem hasFDerivAt_integral_boundaryLiftKernel_comp_sub_mul {η g : V → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hSupport : tsupport η ⊆ Metric.closedBall (0 : V) 1) (hg : Continuous g)
    {s : ℝ} (hs : 0 < s) (x : V) :
    HasFDerivAt (fun p : ℝ × V => ∫ z, boundaryLiftKernel η (p.1, p.2 - z) * g z ∂ν)
      (∫ z, g z • fderiv ℝ (boundaryLiftKernel η) (s, x - z) ∂ν) (s, x) := by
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
  have hreg : ContDiffOn ℝ 1 (Function.uncurry Φ) (U ×ˢ Set.univ) := by
    apply ((contDiffOn_boundaryLiftKernel hη).of_le (by simp)).mono
    rintro ⟨t, y⟩ ht
    change (s / 2 < t ∧ t < 2 * s) ∧ y ∈ Set.univ at ht
    change 0 < t
    linarith [ht.1.1]
  have h := MeasureTheory.hasFDerivAt_convolution_right_with_param
    (μ := ν) (f := g) (g := Φ) (ContinuousLinearMap.mul ℝ ℝ)
    hU hK hgs hg.locallyIntegrable hreg (s, x) hsU
  have hL (c : ℝ) (A : (ℝ × V) →L[ℝ] ℝ) :
      (ContinuousLinearMap.mul ℝ ℝ).precompR (ℝ × V) c A = c • A := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hΦ : (↿Φ : ℝ × V → ℝ) = boundaryLiftKernel η := by
    funext p
    rfl
  rw [hΦ] at h
  simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', hL, mul_comm,
    Φ] using h

end LatticeProb.Elliptic
