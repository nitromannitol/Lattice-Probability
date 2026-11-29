import LatticeProb.Analysis.Elliptic.HolderTrace

/-!
# Hölder estimates from boundary traces

A power bound on the deviation from the boundary values, together with
the corresponding bound on the interior derivative, controls Hölder increments
throughout the half-space.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set LatticeProb.Euclidean.Lattice

variable {d : ℕ}

/-- Hölder control of a boundary field, a bound on the approach to that field,
and the matching derivative bound give an interior Hölder estimate. -/
theorem abs_sub_le_rpow_of_boundary_trace (i : Fin d) {σ A B H : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f g : E d → ℝ}
    (hfg : ∀ x ∈ halfSpace i, |f x - g x| ≤ A * (x i) ^ σ)
    (hg : ∀ x ∈ halfSpace i, ∀ y ∈ halfSpace i, |g x - g y| ≤ H * ‖x - y‖ ^ σ)
    (hf : ∀ x ∈ halfSpace i, DifferentiableAt ℝ f x)
    (hDf : ∀ x ∈ halfSpace i, ‖fderiv ℝ f x‖ ≤ B * (x i) ^ (σ - 1))
    {x y : E d} (hx : x ∈ halfSpace i) (hy : y ∈ halfSpace i) :
    |f x - f y| ≤ max (2 * A * (2 : ℝ) ^ σ + H) B * ‖x - y‖ ^ σ := by
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hσ.ne']
  let δ := ‖x - y‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hxi : 0 < x i := hx
  have hyi : 0 < y i := hy
  have hdiff : |x i - y i| ≤ δ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  by_cases hnear : x i ≤ δ ∨ y i ≤ δ
  · have hx' : x i ≤ 2 * δ := by rcases hnear with h | h <;> linarith [(abs_le.mp hdiff).2]
    have hy' : y i ≤ 2 * δ := by rcases hnear with h | h <;> linarith [(abs_le.mp hdiff).1]
    have hxp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxi.le hx' hσ.le) hA
    have hyp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hyi.le hy' hσ.le) hA
    have htri : |f x - f y| ≤ |f x - g x| + |g x - g y| + |f y - g y| := by
      have h := (abs_sub_le (f x) (g y) (f y)).trans
        (add_le_add (abs_sub_le (f x) (g x) (g y)) le_rfl)
      simpa only [abs_sub_comm (g y) (f y)] using h
    calc
      |f x - f y| ≤ A * (2 * δ) ^ σ + H * δ ^ σ + A * (2 * δ) ^ σ :=
        htri.trans (add_le_add (add_le_add ((hfg x hx).trans hxp) (hg x hx y hy)) ((hfg y hy).trans hyp))
      _ = (2 * A * (2 : ℝ) ^ σ + H) * δ ^ σ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)
  · push Not at hnear
    let S : Set (E d) := {z | δ ≤ z i}
    have hc : Convex ℝ S :=
      (convex_Ici δ).linear_preimage (LinearMap.proj i : E d →ₗ[ℝ] ℝ)
    have hsub : S ⊆ halfSpace i := fun _ hz => hδ.trans_le hz
    have hgrad : ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ B * δ ^ (σ - 1) := by
      intro z hz
      exact (hDf z (hsub hz)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ hz (sub_nonpos.mpr hσ'.le)) hB)
    have h := hc.norm_image_sub_le_of_norm_fderiv_le (fun z hz => hf z (hsub hz))
      hgrad hnear.2.le hnear.1.le
    rw [Real.norm_eq_abs] at h
    calc
      |f x - f y| ≤ B * δ ^ (σ - 1) * δ := h
      _ = B * δ ^ σ := by rw [mul_assoc, Real.rpow_sub_one hδ.ne', div_mul_cancel₀ _ hδ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)

end LatticeProb.Elliptic.HolderExtension
