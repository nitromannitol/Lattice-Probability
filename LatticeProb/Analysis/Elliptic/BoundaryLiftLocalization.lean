import LatticeProb.Analysis.Elliptic.BoundaryLiftDerivatives
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Localization of the boundary lift

A fixed height cutoff and the cone support of the kernel localize the boundary lift.
-/

open MeasureTheory Filter Set Topology
open scoped BigOperators

namespace LatticeProb.Elliptic

/-- Removing one coordinate does not increase the product norm. -/
theorem norm_update_zero_le {d : ℕ} (n : Fin d) (x : Fin d → ℝ) :
    ‖Function.update x n 0‖ ≤ ‖x‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro j
  by_cases h : j = n
  · subst j
    simp
  · simpa [Function.update_of_ne h] using norm_le_pi_norm x j

/-- The full norm is bounded by the tangential norm plus the normal coordinate. -/
theorem norm_le_norm_update_zero_add {d : ℕ} (n : Fin d) (x : Fin d → ℝ) :
    ‖x‖ ≤ ‖Function.update x n 0‖ + |x n| := by
  classical
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))).2
  intro j
  by_cases hj : j = n
  · subst j
    have h : |x n| ≤ ‖Function.update x n 0‖ + |x n| :=
      le_add_of_nonneg_left (norm_nonneg (Function.update x n 0))
    simpa only [Real.norm_eq_abs] using h
  · have h := norm_le_pi_norm (Function.update x n 0) j
    rw [Function.update_of_ne hj] at h
    exact h.trans (le_add_of_nonneg_right (abs_nonneg _))

/-- The lift vanishes outside the boundary support enlarged by its height. -/
theorem integral_boundaryLiftKernel_eq_zero_of_tangential_support {d : ℕ} (n : Fin d)
    {η g : (Fin d → ℝ) → ℝ} (hη : tsupport η ⊆ Metric.closedBall 0 1)
    {R : ℝ} (hg : ∀ z, R < ‖Function.update z n 0‖ → g z = 0)
    {x : Fin d → ℝ} (hx : 0 < x n)
    (hfar : R + x n < ‖Function.update x n 0‖) :
    ∫ z, boundaryLiftKernel η (x n, x - z) * g z = 0 := by
  classical
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases hz : R < ‖Function.update z n 0‖
  · simp [hg z hz]
  · have hsub : Function.update x n 0 - Function.update z n 0 =
        Function.update (x - z) n 0 := by
      ext j
      by_cases hj : j = n
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    have htri : ‖Function.update x n 0‖ ≤
        ‖Function.update (x - z) n 0‖ + ‖Function.update z n 0‖ := by
      calc
        ‖Function.update x n 0‖ = ‖(Function.update x n 0 -
            Function.update z n 0) + Function.update z n 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖Function.update x n 0 - Function.update z n 0‖ +
            ‖Function.update z n 0‖ := norm_add_le _ _
        _ = _ := by rw [hsub]
    have hcone : x n < ‖x - z‖ := by
      have hp := norm_update_zero_le n (x - z)
      have hz' : ‖Function.update z n 0‖ ≤ R := le_of_not_gt hz
      linarith
    have hd := iteratedFDeriv_boundaryLiftKernel_eq_zero_of_lt_norm hη 0 hx hcone
    have hk : boundaryLiftKernel η (x n, x - z) = 0 := by
      have hn : ‖boundaryLiftKernel η (x n, x - z)‖ = 0 := by
        simpa only [norm_iteratedFDeriv_zero, norm_zero] using congrArg norm hd
      exact norm_eq_zero.mp hn
    simp [hk]

/-- A height cutoff localizes the lift in the full coordinate norm. -/
theorem cutoff_boundaryLiftKernel_eq_zero_of_norm {d : ℕ} (n : Fin d)
    {η g : (Fin d → ℝ) → ℝ} (hη : tsupport η ⊆ Metric.closedBall 0 1)
    {R : ℝ} (hg : ∀ z, R < ‖Function.update z n 0‖ → g z = 0)
    {χ : ℝ → ℝ} (hχ : ∀ t, 2 ≤ t → χ t = 0)
    {x : Fin d → ℝ} (hx : 0 < x n) (hfar : R + 4 < ‖x‖) :
    χ (x n) * (∫ z, boundaryLiftKernel η (x n, x - z) * g z) = 0 := by
  by_cases hs : 2 ≤ x n
  · rw [hχ _ hs, zero_mul]
  · have hs2 : x n < 2 := lt_of_not_ge hs
    have hnorm := norm_le_norm_update_zero_add n x
    rw [abs_of_pos hx] at hnorm
    have ht : R + x n < ‖Function.update x n 0‖ := by linarith
    rw [integral_boundaryLiftKernel_eq_zero_of_tangential_support n hη hg hx ht, mul_zero]

/-- A fixed smooth height cutoff has bounded derivatives of orders at most three. -/
theorem exists_boundaryLift_height_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ t, |t| < 3 / 2 → χ t = 1) ∧
      (∀ t, 2 ≤ t → χ t = 0) ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ k ≤ 3, ∀ t,
        ‖iteratedFDeriv ℝ k χ t‖ ≤ A := by
  classical
  let χ : ContDiffBump (0 : ℝ) :=
    { rIn := 3 / 2
      rOut := 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hbound (k : Fin 4) : ∃ C : ℝ, ∀ t,
      ‖iteratedFDeriv ℝ k (fun t => χ t) t‖ ≤ C :=
    ((χ.contDiff : ContDiff ℝ (⊤ : ℕ∞) χ).continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv k)
  choose C hC using hbound
  let A : ℝ := ∑ i : Fin 4, max (C i) 0
  refine ⟨χ, χ.contDiff, ?_, ?_, fun t => ⟨χ.nonneg, χ.le_one⟩, A, ?_, ?_⟩
  · intro t ht
    apply χ.one_of_mem_closedBall
    change dist t 0 ≤ 3 / 2
    simpa only [dist_zero_right, Real.norm_eq_abs] using ht.le
  · intro t ht
    apply χ.zero_of_le_dist
    change (2 : ℝ) ≤ dist t 0
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t)] using ht
  · exact Finset.sum_nonneg fun i _ => le_max_right _ _
  · intro k hk t
    let i : Fin 4 := ⟨k, by omega⟩
    calc
      ‖iteratedFDeriv ℝ k (fun t => χ t) t‖ ≤ C i := hC i t
      _ ≤ max (C i) 0 := le_max_left _ _
      _ ≤ A := Finset.single_le_sum (fun j _ => le_max_right (C j) 0) (Finset.mem_univ i)

/-- The first four derivative norms of a product obey a uniform slab Leibniz bound. -/
theorem norm_iteratedFDeriv_mul_le_of_slab_bounds {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {χ F : (Fin d → ℝ) → ℝ}
    (hχ : ContDiffOn ℝ 3 χ U) (hF : ContDiffOn ℝ 3 F U)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {x : Fin d → ℝ} (hx : x ∈ U)
    (hχb : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i χ x‖ ≤ A)
    (hFb : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i F x‖ ≤ B)
    {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y => χ y * F y) x‖ ≤ 8 * A * B := by
  have hle := norm_iteratedFDerivWithin_mul_le hχ hF hU.uniqueDiffOn hx (n := k) (by exact_mod_cast hk)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at hle
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (k - i) F x‖ := hle
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact hχb i (hik.trans hk)
      · exact hFb (k - i) ((Nat.sub_le _ _).trans hk)
    _ ≤ 8 * A * B := by
      interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.choose] <;>
        nlinarith [mul_nonneg hA hB]

/-- The natural lift bounds give uniform control of its first four jets on the unit slab. -/
theorem norm_iteratedFDeriv_le_on_height_slab {d : ℕ} (n : Fin d)
    {F : (Fin d → ℝ) → ℝ} {B σ : ℝ} (hB : 0 ≤ B) (hσ : σ < 1)
    {x : Fin d → ℝ} (hlo : 1 ≤ x n) (hhi : x n ≤ 2)
    (h0 : |F x| ≤ B * (x n) ^ 2) (h1 : ‖fderiv ℝ F x‖ ≤ B * x n)
    (h2 : ‖iteratedFDeriv ℝ 2 F x‖ ≤ B)
    (h3 : ‖iteratedFDeriv ℝ 3 F x‖ ≤ B * (x n) ^ (σ - 1)) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k F x‖ ≤ 4 * B := by
  have hsq : (x n) ^ 2 ≤ 4 := by nlinarith
  have hp : (x n) ^ (σ - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlo (by linarith)
  intro k hk
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hsq hB]
  · rw [norm_iteratedFDeriv_one]
    nlinarith [mul_le_mul_of_nonneg_left hhi hB]
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hp hB]

/-- The height cutoff inherits the derivative bounds of its one-dimensional profile. -/
theorem norm_iteratedFDeriv_comp_coordinate_le {d : ℕ} (n : Fin d)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (k : ℕ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ k (fun y : Fin d → ℝ => χ (y n)) x‖ ≤
      ‖iteratedFDeriv ℝ k χ (x n)‖ := by
  let P : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj n
  have hP : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simpa [P] using norm_le_pi_norm y n
  have he := P.iteratedFDeriv_comp_right hχ x (i := k) (by simp)
  change iteratedFDeriv ℝ k (fun y : Fin d → ℝ => χ (y n)) x = _ at he
  rw [he]
  have hb := (iteratedFDeriv ℝ k χ (x n)).norm_compContinuousLinearMap_le (fun _ => P)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  calc
    _ ≤ ‖iteratedFDeriv ℝ k χ (x n)‖ * ‖P‖ ^ k := hb
    _ ≤ ‖iteratedFDeriv ℝ k χ (x n)‖ * 1 := by
      gcongr
      exact pow_le_one₀ (norm_nonneg _) hP
    _ = _ := mul_one _

/-- On the transition slab, the cutoff product has uniformly bounded derivatives through order three. -/
theorem norm_iteratedFDeriv_height_cutoff_mul_le_on_slab {d : ℕ} (n : Fin d)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {F : (Fin d → ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F {x | 0 < x n})
    {A B σ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hσ : σ < 1)
    (hχb : ∀ k ≤ 3, ∀ t, ‖iteratedFDeriv ℝ k χ t‖ ≤ A)
    {x : Fin d → ℝ} (hlo : 1 ≤ x n) (hhi : x n ≤ 2)
    (h0 : |F x| ≤ B * (x n) ^ 2) (h1 : ‖fderiv ℝ F x‖ ≤ B * x n)
    (h2 : ‖iteratedFDeriv ℝ 2 F x‖ ≤ B)
    (h3 : ‖iteratedFDeriv ℝ 3 F x‖ ≤ B * (x n) ^ (σ - 1))
    {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y => χ (y n) * F y) x‖ ≤ 32 * A * B := by
  let U : Set (Fin d → ℝ) := {y | 0 < y n}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply n)
  have hx : x ∈ U := by change 0 < x n; linarith
  have hc : ContDiffOn ℝ 3 (fun y : Fin d → ℝ => χ (y n)) U :=
    (hχ.of_le (by simp)).comp_contDiffOn (contDiff_apply ℝ ℝ n).contDiffOn
  have hcb : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun y : Fin d → ℝ => χ (y n)) x‖ ≤ A :=
    fun i hi => (norm_iteratedFDeriv_comp_coordinate_le n hχ i x).trans (hχb i hi (x n))
  have hFb : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i F x‖ ≤ 4 * B :=
    norm_iteratedFDeriv_le_on_height_slab n hB hσ hlo hhi h0 h1 h2 h3
  have hb := norm_iteratedFDeriv_mul_le_of_slab_bounds hU hc hF hA
    (show 0 ≤ 4 * B by positivity) hx hcb hFb hk
  calc
    _ ≤ 8 * A * (4 * B) := hb
    _ = 32 * A * B := by ring

/-- Multiplication by a smooth height cutoff preserves C³ regularity on the half-space. -/
theorem contDiffOn_height_cutoff_mul {d : ℕ} (n : Fin d)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiffOn ℝ 3 F {x | 0 < x n}) :
    ContDiffOn ℝ 3 (fun x => χ (x n) * F x) {x | 0 < x n} := by
  exact (hχ.comp (contDiff_apply ℝ ℝ n)).contDiffOn.mul hF

/-- Below the transition slab, the cutoff product has the same jets as the original function. -/
theorem iteratedFDeriv_height_cutoff_mul_eq_self {d : ℕ} (n : Fin d)
    {χ : ℝ → ℝ} (hχ : ∀ t, |t| < 3 / 2 → χ t = 1)
    (F : (Fin d → ℝ) → ℝ) (k : ℕ) {x : Fin d → ℝ} (hx : |x n| < 3 / 2) :
    iteratedFDeriv ℝ k (fun y => χ (y n) * F y) x = iteratedFDeriv ℝ k F x := by
  have hopen : IsOpen {y : Fin d → ℝ | |y n| < 3 / 2} :=
    isOpen_lt (continuous_apply n).abs continuous_const
  have heq : (fun y : Fin d → ℝ => χ (y n) * F y) =ᶠ[𝓝 x] F := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp only [hχ _ hy, one_mul]
  exact (heq.iteratedFDeriv ℝ k).self_of_nhds

/-- Above the transition slab, the cutoff product and all its jets vanish. -/
theorem iteratedFDeriv_height_cutoff_mul_eq_zero {d : ℕ} (n : Fin d)
    {χ : ℝ → ℝ} (hχ : ∀ t, 2 ≤ t → χ t = 0)
    (F : (Fin d → ℝ) → ℝ) (k : ℕ) {x : Fin d → ℝ} (hx : 2 < x n) :
    iteratedFDeriv ℝ k (fun y => χ (y n) * F y) x = 0 := by
  have hopen : IsOpen {y : Fin d → ℝ | 2 < y n} :=
    isOpen_lt continuous_const (continuous_apply n)
  have heq : (fun y : Fin d → ℝ => χ (y n) * F y) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp only [hχ _ (le_of_lt hy), zero_mul]
  have h := (heq.iteratedFDeriv ℝ k).self_of_nhds
  simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using h

end LatticeProb.Elliptic
