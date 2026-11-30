import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The quadratic Taylor remainder with a Hölder Hessian

Integrating the increment of the Hessian along the segment gives the
power needed to bound the differentiated Poisson integral.
-/

namespace LatticeProb.Analysis.Schauder

open Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic Taylor polynomial with the actual first and second derivatives at its center. -/
noncomputable def quadraticTaylor (f : E → ℝ) (p x : E) : ℝ :=
  f p + fderiv ℝ f p (x - p) +
    (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p (fun _ => x - p)

/-- A Hölder bound for the second derivative yields a Taylor remainder of order (2 + σ). -/
theorem abs_sub_quadraticTaylor_le {S : Set E} (hS : Convex ℝ S)
    {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    {H σ : ℝ} (hH : 0 ≤ H) (hσ : 0 ≤ σ)
    (hinc : ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤ H * ‖x - y‖ ^ σ)
    {p x : E} (hp : p ∈ S) (hx : x ∈ S) :
    |f x - quadraticTaylor f p x| ≤ H * ‖x - p‖ ^ (2 + σ) := by
  let w := x - p
  have harg (t : ℝ) (ht : t ∈ Icc 0 1) : p + t • w ∈ S := by
    have he : p + t • w = (1 - t) • p + t • x := by
      dsimp only [w]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [he]
    exact hS hp hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let D (t : ℝ) := iteratedFDeriv ℝ 2 f (p + t • w) (fun _ => w)
  have he := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (x := p) (y := w)
    (fun t ht => hf _ (harg t ht))
  have hpx : p + w = x := by dsimp [w]; abel
  rw [hpx] at he
  have hTaylor : f x = f p + fderiv ℝ f p w + ∫ t in (0 : ℝ)..1, (1 - t) * D t := by
    simpa only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, pow_one, smul_eq_mul, one_mul, D] using he
  have hD : ContinuousOn D (Icc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have he := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
      (fun _ => w)).continuous.continuousAt (x := iteratedFDeriv ℝ 2 f (p + t • w))
    have hd := (hf _ (harg t ht)).continuousAt_iteratedFDeriv (k := 2) (by norm_num)
    have hE : ContinuousAt (fun z : E => iteratedFDeriv ℝ 2 f z (fun _ => w)) (p + t • w) :=
      he.comp hd
    have hpath : ContinuousAt (fun t : ℝ => p + t • w) t := by fun_prop
    have hcomp : ContinuousAt
        ((fun z : E => iteratedFDeriv ℝ 2 f z (fun _ => w)) ∘ (fun t : ℝ => p + t • w)) t :=
      ContinuousAt.comp (f := fun t : ℝ => p + t • w) hE hpath
    exact hcomp
  let D₀ := iteratedFDeriv ℝ 2 f p (fun _ => w)
  have hpull : ∫ t in (0 : ℝ)..1, (1 - t) * D₀ = (1 / 2 : ℝ) * D₀ := by
    rw [intervalIntegral.integral_mul_const]
    change (∫ t in (0 : ℝ)..1, (fun _ : ℝ => (1 : ℝ)) t - id t) * D₀ = _
    rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const]
    simp only [id_eq, integral_id]
    norm_num
  have hDcont : ContinuousOn (fun t : ℝ => (1 - t) * D t) (Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.mul hD
  have hconstcont : Continuous (fun t : ℝ => (1 - t) * D₀) := by fun_prop
  have hdifference : f x - quadraticTaylor f p x =
      ∫ t in (0 : ℝ)..1, (1 - t) * (D t - D₀) := by
    rw [hTaylor, quadraticTaylor]
    change f p + fderiv ℝ f p w + _ - (f p + fderiv ℝ f p w + (1 / 2 : ℝ) * D₀) = _
    simp_rw [mul_sub]
    have hcont : ContinuousOn (fun t : ℝ => (1 - t) * D t) (uIcc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using hDcont
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable (hconstcont.intervalIntegrable 0 1), hpull]
    ring
  rw [hdifference, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm (show (0 : ℝ) ≤ 1 by norm_num)).trans ?_
  have hfd : IntervalIntegrable (fun t : ℝ => ‖(1 - t) * (D t - D₀)‖) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ((continuous_const.sub continuous_id).continuousOn.mul (hD.sub continuousOn_const)).norm
  calc
    _ ≤ ∫ _ in (0 : ℝ)..1, H * ‖w‖ ^ (2 + σ) := by
      apply intervalIntegral.integral_mono_on zero_le_one hfd intervalIntegrable_const
      intro t ht
      have ht₀ : 0 ≤ t := ht.1
      have ht₁ : t ≤ 1 := ht.2
      have hpow : ‖p + t • w - p‖ ^ σ ≤ ‖w‖ ^ σ := by
        apply Real.rpow_le_rpow (norm_nonneg _) _ hσ
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
        exact mul_le_of_le_one_left (norm_nonneg _) ht₁
      have hDv : ‖D t - D₀‖ ≤ H * ‖w‖ ^ (2 + σ) := by
        have h := (iteratedFDeriv ℝ 2 f (p + t • w) - iteratedFDeriv ℝ 2 f p).le_opNorm
          (fun _ => w)
        change ‖D t - D₀‖ ≤ _ at h
        rw [Fin.prod_univ_two, ← pow_two] at h
        refine h.trans ?_
        calc
          _ ≤ (H * ‖w‖ ^ σ) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((hinc _ (harg t ht) p hp).trans
              (mul_le_mul_of_nonneg_left hpow hH)) (sq_nonneg _)
          _ = _ := by
            rw [add_comm (2 : ℝ) σ,
              Real.rpow_add' (norm_nonneg w) (by linarith), Real.rpow_two]
            ring
      rw [norm_mul, Real.norm_eq_abs (1 - t), abs_of_nonneg (sub_nonneg.mpr ht₁)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hDv
    _ = _ := by simp [intervalIntegral.integral_const, w]

end LatticeProb.Analysis.Schauder
