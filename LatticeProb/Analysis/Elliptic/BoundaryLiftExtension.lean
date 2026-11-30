import LatticeProb.Analysis.Elliptic.HolderDataBounds
import LatticeProb.Analysis.Elliptic.HolderFromBoundaryTrace
import LatticeProb.Analysis.Elliptic.HolderReflection
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Extending a flat lift from its half-space jets

The bounds on the jets of a lift give the half-space Hölder estimate.
Reflection and a compact cutoff then give a global (C^2) function
with the desired Laplacian trace.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set Metric Filter LatticeProb.Euclidean.Lattice
open scoped ENNReal Topology

variable {d : ℕ}

/-- A lift with bounded jets and the prescribed normal Hessian limits
has a compactly supported extension with the required Laplacian trace. -/
theorem exists_boundaryLift_of_halfSpace_jets (n : Fin d) {σ B R : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hB : 0 ≤ B) (hR : 0 < R)
    {v g : E d → ℝ} (hv : ContDiffOn ℝ 3 v (halfSpace n)) (hg : Continuous g)
    (hgH : ∀ x ∈ halfSpace n, ∀ y ∈ halfSpace n, |g x - g y| ≤ B * ‖x - y‖ ^ σ)
    (hv0 : ∀ x ∈ halfSpace n, |v x| ≤ B)
    (hv1 : ∀ i x, x ∈ halfSpace n → |partialDeriv i v x| ≤ B)
    (hv2 : ∀ i j x, x ∈ halfSpace n → |secondPartial i j v x| ≤ B)
    (hnear : ∀ i j x, x ∈ halfSpace n →
      |secondPartial i j v x - (if i = n ∧ j = n then g x else 0)| ≤ B * (x n) ^ σ)
    (hgrad : ∀ i j x, x ∈ halfSpace n →
      ‖fderiv ℝ (secondPartial i j v) x‖ ≤ B * (x n) ^ (σ - 1))
    (hvanish : ∀ x ∈ halfSpace n, |v x| ≤ B * (x n) ^ 2)
    (hsupp : ∀ x ∈ halfSpace n, R < ‖x‖ → v x = 0) :
    ∃ w : E d → ℝ, ContDiff ℝ 2 w ∧ HasCompactSupport w ∧
      (∀ x, x n = 0 → w x = 0 ∧ laplacian w x = g x) ∧
      c2HolderNorm σ (halfSpace n) w ≤
        ENNReal.ofReal ((1 + d + (d : ℝ) ^ 2 + (d : ℝ) ^ 2 * (2 * 2 ^ σ + 1)) * B) := by
  let S := halfSpace n
  let Q : ℝ := 2 * 2 ^ σ + 1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_apply n)
  have hHH (i j : Fin d) (x : E d) (hx : x ∈ S) (y : E d) (hy : y ∈ S) :
      |secondPartial i j v x - secondPartial i j v y| ≤ Q * B * radius (x - y) ^ σ := by
    let a (z : E d) := if i = n ∧ j = n then g z else 0
    have ha (x : E d) (hx : x ∈ S) (y : E d) (hy : y ∈ S) :
        |a x - a y| ≤ B * ‖x - y‖ ^ σ := by
      by_cases hij : i = n ∧ j = n
      · simpa only [a, ite_eq_left hij] using hgH x hx y hy
      · simpa only [a, ite_eq_right hij, sub_self, abs_zero] using
          (mul_nonneg hB (Real.rpow_nonneg (norm_nonneg (x - y)) σ))
    have hd (z : E d) (hz : z ∈ S) :
        DifferentiableAt ℝ (secondPartial i j v) z := by
      have hf := hv.contDiffAt (hS.mem_nhds hz)
      exact (hf.differentiableAt_iteratedFDeriv (m := 2) (by norm_num)).continuousMultilinear_apply_const _
    have h := abs_sub_le_rpow_of_boundary_trace n hσ hσ' hB hB
      (hnear i j) ha hd (hgrad i j) hx hy
    have hk : max (2 * B * 2 ^ σ + B) B = Q * B := by
      rw [max_eq_left (le_add_of_nonneg_left (by positivity))]
      dsimp [Q]
      ring
    rw [hk] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (pi_norm_le_radius _) hσ.le) (mul_nonneg hQ hB))
  have hvN : c2HolderNorm σ S v ≤
      ENNReal.ofReal ((1 + d + (d : ℝ) ^ 2 + (d : ℝ) ^ 2 * Q) * B) := by
    have h := c2HolderNorm_le_of_bounds hv0 hv1 hv2 hHH
    have hsum : (1 + d + (d : ℝ) ^ 2 + (d : ℝ) ^ 2 * Q) * B = B +
        (∑ _ : Fin d, B) + (∑ _ : Fin d, ∑ _ : Fin d, B) +
        (∑ _ : Fin d, ∑ _ : Fin d, Q * B) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hB (by positivity)]
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hQ hB),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hB),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hQ hB)] using h
  obtain ⟨u, hu, heq, _⟩ := halfSpace_reflection_C2 n hσ hσ' v (hv.of_le (by norm_num))
    (hvN.trans_lt ENNReal.ofReal_lt_top)
  let χ : ContDiffBump (0 : E d) := ⟨R, 2 * R, hR, by linarith⟩
  let w : E d → ℝ := fun x => χ x * u x
  have hw : ContDiff ℝ 2 w := χ.contDiff.mul hu
  have hwc : HasCompactSupport w := χ.hasCompactSupport.mul_right
  have he : EqOn w v S := by
    intro x hx
    change χ x * u x = v x
    by_cases hxr : ‖x‖ ≤ R
    · rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hxr), one_mul, heq hx]
    · rw [heq hx, hsupp x hx (lt_of_not_ge hxr), mul_zero]
  have hclosure : closure S = {x : E d | 0 ≤ x n} := by
    change closure ((fun x : E d => x n) ⁻¹' Ioi (0 : ℝ)) = _
    rw [← (isOpenMap_eval n).preimage_closure_eq_closure_preimage (continuous_apply n), closure_Ioi]
    rfl
  refine ⟨w, hw, hwc, ?_, ?_⟩
  · intro x hx
    have hxc : x ∈ closure S := by rw [hclosure]; exact hx.ge
    have hcont₀ : Continuous (fun y : E d => B * (y n) ^ 2) :=
      continuous_const.mul ((continuous_apply n).pow 2)
    have hxw := ContinuousWithinAt.closure_le hxc hw.continuous.continuousWithinAt.abs
      hcont₀.continuousWithinAt (fun y hy => by rw [he hy]; exact hvanish y hy)
    have hw0 : w x = 0 := by
      apply abs_nonpos_iff.mp
      simpa only [hx, zero_pow (by decide : 2 ≠ 0), mul_zero] using hxw
    refine ⟨hw0, ?_⟩
    have hess (i j : Fin d) : secondPartial i j w x =
        if i = n ∧ j = n then g x else 0 := by
      let a (z : E d) := if i = n ∧ j = n then g z else 0
      have ha : Continuous a := by
        by_cases hij : i = n ∧ j = n
        · simpa only [a, ite_eq_left hij] using hg
        · simpa only [a, ite_eq_right hij] using (continuous_const (y := (0 : ℝ)))
      have hc : Continuous (secondPartial i j w) := hw.continuous_iteratedFDeriv'.eval continuous_const
      have hk : Continuous (fun y : E d => B * (y n) ^ σ) :=
        continuous_const.mul ((Real.continuous_rpow_const hσ.le).comp (continuous_apply n))
      have heval := ContinuousWithinAt.closure_le hxc
        ((hc.sub ha).abs.continuousWithinAt) hk.continuousWithinAt (by
          intro y hy
          have h : w =ᶠ[𝓝 y] v := eventually_of_mem (hS.mem_nhds hy) he
          have h₂ : secondPartial i j w y = secondPartial i j v y :=
            congrArg (fun A => A ![Pi.single i 1, Pi.single j 1]) ((h.iteratedFDeriv ℝ 2).eq_of_nhds)
          change |secondPartial i j w y - a y| ≤ B * (y n) ^ σ
          rw [h₂]
          exact hnear i j y hy)
      have heval₀ : |secondPartial i j w x - a x| ≤ 0 := by
        simpa only [Pi.sub_apply, hx, Real.zero_rpow hσ.ne', mul_zero] using heval
      exact sub_eq_zero.mp (abs_nonpos_iff.mp heval₀)
    simp [laplacian, hess]
  · rw [c2HolderNorm_congr_on_open hS σ he]
    exact hvN

end LatticeProb.Elliptic.HolderExtension
