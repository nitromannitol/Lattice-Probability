import LatticeProb.Analysis.Schauder.RadialPowerDerivatives
import LatticeProb.Analysis.HessianAndViscosityEstimates.PoissonBallKernel

/-!
# Derivative bounds for the unit-ball Poisson kernel

The quadratic numerator and the translated radial factor have quantitative
bounds near a boundary point of the unit ball.
-/

namespace LatticeProb.Analysis.Schauder

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem fderiv_one_sub_norm_sq :
    fderiv ℝ (fun y : E => 1 - ‖y‖ ^ 2) =
      fun y => (-2 : ℝ) • innerSL ℝ y := by
  funext y
  rw [fderiv_const_sub, fderiv_norm_sq_apply]
  ext v
  simp only [neg_apply, smul_apply, nsmul_eq_mul, smul_eq_mul]
  ring

private theorem fderiv_fderiv_one_sub_norm_sq :
    fderiv ℝ (fderiv ℝ (fun y : E => 1 - ‖y‖ ^ 2)) =
      fun _ => (-2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
  rw [fderiv_one_sub_norm_sq]
  funext y
  rw [fderiv_fun_const_smul (innerSL ℝ).differentiableAt, ContinuousLinearMap.fderiv]

omit [InnerProductSpace ℝ E] in
/-- The quadratic numerator is controlled by the distance to a unit vector. -/
theorem norm_one_sub_norm_sq_le {x ζ : E} (hx : ‖x‖ ≤ 1) (hζ : ‖ζ‖ = 1) :
    ‖1 - ‖x‖ ^ 2‖ ≤ 2 * ‖x - ζ‖ := by
  have hr := norm_sub_norm_le ζ x
  rw [hζ, norm_sub_rev] at hr
  have hx0 := norm_nonneg x
  have hr0 := norm_nonneg (x - ζ)
  have hsq : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ hx0 hx
  rw [Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- The first derivative of the quadratic numerator is bounded by `2 ‖x‖`. -/
theorem norm_iteratedFDeriv_one_one_sub_norm_sq_le (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y : E => 1 - ‖y‖ ^ 2) x‖ ≤ 2 * ‖x‖ := by
  rw [norm_iteratedFDeriv_one, fderiv_const_sub, fderiv_norm_sq_apply, norm_neg]
  calc
    ‖(2 : ℕ) • innerSL ℝ x‖ ≤ (2 : ℕ) * ‖innerSL ℝ x‖ := norm_nsmul_le
    _ = _ := by simp [innerSL_apply_norm]

/-- The second derivative of the quadratic numerator has norm at most two. -/
theorem norm_iteratedFDeriv_two_one_sub_norm_sq_le (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y : E => 1 - ‖y‖ ^ 2) x‖ ≤ 2 := by
  have hinner : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [innerSL_apply_norm, one_mul]
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one,
    fderiv_fderiv_one_sub_norm_sq]
  simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

/-- The third derivative of the quadratic numerator vanishes. -/
theorem norm_iteratedFDeriv_three_one_sub_norm_sq (x : E) :
    ‖iteratedFDeriv ℝ 3 (fun y : E => 1 - ‖y‖ ^ 2) x‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
    fderiv_fderiv_one_sub_norm_sq, iteratedFDeriv_succ_const]
  simp

/-- Derivative bounds for a radial power translated to an arbitrary center. -/
theorem exists_norm_iteratedFDeriv_norm_sub_rpow_le [FiniteDimensional ℝ E] (p : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ζ : E, x ≠ ζ →
      ‖iteratedFDeriv ℝ k (fun y : E => ‖y - ζ‖ ^ p) x‖ ≤
        C * ‖x - ζ‖ ^ (p - (k : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_norm_rpow_le (E := E) p k
  refine ⟨C, hC, fun x ζ hx => ?_⟩
  rw [iteratedFDeriv_comp_sub (f := fun z : E => ‖z‖ ^ p) k ζ x]
  exact h (x - ζ) (sub_ne_zero.mpr hx)

/-- Derivatives through order three obey the sharp distance bound. -/
theorem exists_norm_iteratedFDeriv_poissonKernel_le {d : ℕ} (k : ℕ) (hk : k ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x ζ : EuclideanSpace ℝ (Fin d)},
      ‖x‖ < 1 → ‖ζ‖ = 1 →
      ‖iteratedFDeriv ℝ k (fun y => LatticeProb.Ishii.poissonKernel y ζ) x‖ ≤
        C * ‖x - ζ‖ ^ (1 - (d : ℝ) - (k : ℝ)) := by
  classical
  let F := EuclideanSpace ℝ (Fin d)
  choose B hB hrad using (fun n : ℕ =>
    exists_norm_iteratedFDeriv_norm_sub_rpow_le (E := F) (-(d : ℝ)) n)
  let C : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (4 * B (k - j))
  have hC : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hB (k - j)))
  refine ⟨C, hC, ?_⟩
  intro x ζ hx hζ
  have hne : x ≠ ζ := by
    intro h
    subst x
    linarith
  let r : ℝ := ‖x - ζ‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hr2 : r ≤ 2 := by
    have h := norm_sub_le x ζ
    dsimp [r]
    linarith
  let q : F → ℝ := fun y => 1 - ‖y‖ ^ 2
  let g : F → ℝ := fun y => ‖y - ζ‖ ^ (-(d : ℝ))
  let S : Set F := {ζ}ᶜ
  have hopen : IsOpen S := isClosed_singleton.isOpen_compl
  have hxS : x ∈ S := by simpa [S] using hne
  have hq : ContDiff ℝ 3 q := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hg : ContDiffOn ℝ 3 g S := by
    intro y hy
    have hyne : y ≠ ζ := by simpa [S] using hy
    have hy0 : y - ζ ≠ 0 := sub_ne_zero.mpr hyne
    change ContDiffWithinAt ℝ 3 (fun z : F => ‖z - ζ‖ ^ (-(d : ℝ))) S y
    exact ((Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hy0)).comp y
      ((contDiffAt_norm ℝ hy0).comp y (contDiffAt_id.sub contDiffAt_const))).contDiffWithinAt
  have hfun : (fun y => LatticeProb.Ishii.poissonKernel y ζ) = fun y => q y * g y := by
    funext y
    dsimp only [LatticeProb.Ishii.poissonKernel, q, g]
    rw [Real.rpow_neg (norm_nonneg _) (d : ℝ), Real.rpow_natCast]
    rfl
  have hnum (j : ℕ) (hj : j ≤ 3) :
      ‖iteratedFDeriv ℝ j q x‖ ≤ 4 * r ^ (1 - (j : ℝ)) := by
    interval_cases j
    · have hh : 2 * ‖x - ζ‖ ≤ 4 * ‖x - ζ‖ := by nlinarith [norm_nonneg (x - ζ)]
      simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_one, q, r] using
        (norm_one_sub_norm_sq_le hx.le hζ).trans hh
    · have h := norm_iteratedFDeriv_one_one_sub_norm_sq_le x
      norm_num only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
      nlinarith [norm_nonneg x]
    · have h := norm_iteratedFDeriv_two_one_sub_norm_sq_le x
      have hdiv : 2 ≤ 4 * r⁻¹ := by
        have hh : 2 ≤ 4 / r := (le_div_iff₀ hr).2 (by linarith)
        simpa [div_eq_mul_inv] using hh
      norm_num only [Nat.cast_ofNat, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      exact h.trans hdiv
    · dsimp only [q]
      rw [norm_iteratedFDeriv_three_one_sub_norm_sq]
      positivity
  have hprod := norm_iteratedFDerivWithin_mul_le hq.contDiffOn hg hopen.uniqueDiffOn hxS
    (n := k) (by exact_mod_cast hk)
  simp only [iteratedFDerivWithin_of_isOpen _ hopen hxS] at hprod
  rw [hfun]
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j q x‖ * ‖iteratedFDeriv ℝ (k-j) g x‖ := hprod
    _ ≤ ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (4 * B (k-j))) *
        r ^ (1 - (d : ℝ) - (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj3 : j ≤ 3 := hjk.trans hk
      have ha := hnum j hj3
      have hb := hrad (k-j) x ζ hne
      have hm := mul_le_mul ha hb (norm_nonneg _) (by positivity : 0 ≤ 4 * r ^ (1 - (j : ℝ)))
      have hm' := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (k.choose j) : (0 : ℝ) ≤ _)
      have hpow : r ^ (1 - (j : ℝ)) * r ^ (-(d : ℝ) - ((k-j : ℕ) : ℝ)) =
          r ^ (1 - (d : ℝ) - (k : ℝ)) := by
        rw [← Real.rpow_add hr, Nat.cast_sub hjk]
        congr 1
        ring
      calc
        _ ≤ (k.choose j : ℝ) * ((4 * r ^ (1 - (j : ℝ))) *
            (B (k-j) * r ^ (-(d : ℝ) - ((k-j : ℕ) : ℝ)))) := by
          simpa only [mul_assoc, g, r] using hm'
        _ = _ := by rw [← hpow]; ring
    _ = C * ‖x - ζ‖ ^ (1 - (d : ℝ) - (k : ℝ)) := by
      simp only [C, Finset.sum_mul, r]

end
end LatticeProb.Analysis.Schauder
