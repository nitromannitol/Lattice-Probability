import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# The linear method of continuity

A uniform a priori estimate for a linear homotopy transfers surjectivity from one endpoint to the
other. At each step the a priori estimate bounds the inverse, and a Neumann-series argument
preserves invertibility under a sufficiently small perturbation.
-/

namespace LatticeProb.Elliptic

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A surjective operator with an a priori bound remains surjective under a small perturbation. -/
theorem surjective_add_of_norm_lt {L E : X →L[ℝ] Y} (hL : Function.Surjective L)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ x, ‖x‖ ≤ C * ‖L x‖)
    (hsmall : C * ‖E‖ < 1) : Function.Surjective (L + E) := by
  have hinj : Function.Injective L := by
    intro a b hab
    have h := hbound (a - b)
    rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let e : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hL)
  have he : ∀ y, L (e.symm y) = y := by
    intro y
    exact e.apply_symm_apply y
  have hnorm : ‖(e.symm : Y →L[ℝ] X)‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC.le
    intro y
    simpa only [ContinuousLinearEquiv.coe_coe, he y] using hbound (e.symm y)
  let P : X →L[ℝ] X := (e.symm : Y →L[ℝ] X).comp E
  have hP : ‖P‖ < 1 := by
    calc ‖P‖ ≤ ‖(e.symm : Y →L[ℝ] X)‖ * ‖E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * ‖E‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ < 1 := hsmall
  have hu : IsUnit (1 + P) := by
    simpa only [sub_neg_eq_add] using
      (isUnit_one_sub_of_norm_lt_one (x := -P) (by simpa only [norm_neg] using hP))
  have hsurj : Function.Surjective (1 + P : X →L[ℝ] X) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2
  intro y
  obtain ⟨x, hx⟩ := hsurj (e.symm y)
  refine ⟨x, ?_⟩
  have hx' : x + e.symm (E x) = e.symm y := by
    simpa only [add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, P] using hx
  have hh := congrArg e hx'
  simp only [map_add, e.apply_symm_apply] at hh
  change L x + E x = y at hh
  simpa only [add_apply] using hh

/-- A uniform a priori estimate transfers surjectivity along a linear homotopy. -/
theorem surjective_of_linear_homotopy
    (L₀ D : X →L[ℝ] Y) (h₀ : Function.Surjective L₀)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ C * ‖(L₀ + t • D) x‖) :
    Function.Surjective (L₀ + D) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (C * ‖D‖) 1)
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_of_lt ((le_max_right _ _).trans_lt hN))
  have hND : C * ‖D‖ < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hsmall : C * ‖(1 / (N : ℝ)) • D‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
    have hdiv : (C * ‖D‖) / (N : ℝ) < 1 := (div_lt_one hNpos).2 hND
    calc C * (1 / (N : ℝ) * ‖D‖) = (C * ‖D‖) / (N : ℝ) := by ring
      _ < 1 := hdiv
  have hind : ∀ n : ℕ, n ≤ N → Function.Surjective (L₀ + ((n : ℝ) / (N : ℝ)) • D) := by
    intro n hn
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have hnr : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn'
      have ht : (n : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by positivity) hNpos.le, (div_le_one hNpos).2 hnr⟩
      have hs := surjective_add_of_norm_lt (ih hn') hC (hbound _ ht) hsmall
      have heq : L₀ + (((n + 1 : ℕ) : ℝ) / (N : ℝ)) • D =
          (L₀ + ((n : ℝ) / (N : ℝ)) • D) + (1 / (N : ℝ)) • D := by
        have hr : (((n + 1 : ℕ) : ℝ) / (N : ℝ)) =
            (n : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by push_cast; ring
        rw [hr, add_smul, add_assoc]
      rw [heq]
      exact hs
  have h := hind N le_rfl
  simpa [hNpos.ne'] using h

end
end LatticeProb.Elliptic
