import LatticeProb.Analysis.Elliptic.BoundaryLiftJets

/-!
# Jets estimated from a quadratic boundary remainder

The second derivative of the normal quadratic gives the limiting Hessian
on the flat face. Its constant Hessian contributes no third derivative.
-/

namespace LatticeProb.Elliptic

variable {d : ℕ}
private abbrev E := Fin d → ℝ

private theorem iteratedFDeriv_sub_normalQuadratic {f : E (d := d) → ℝ} {x : E (d := d)}
    (hf : ContDiffAt ℝ 3 f x) (n : Fin d) (c : ℝ) {k : ℕ} (hk : k ≤ 3) :
    iteratedFDeriv ℝ k (f - c • normalQuadratic n) x =
      iteratedFDeriv ℝ k f x - c • iteratedFDeriv ℝ k (normalQuadratic n) x := by
  have hf' : ContDiffAt ℝ k f x := hf.of_le (by exact_mod_cast hk)
  have hq : ContDiffAt ℝ k (normalQuadratic n) x :=
    ((contDiff_normalQuadratic n).of_le (by simp)).contDiffAt
  change iteratedFDeriv ℝ k (f - fun y => c • normalQuadratic n y) x = _
  rw [iteratedFDeriv_sub_apply hf' (hq.const_smul c), iteratedFDeriv_const_smul_apply' hq]

/-- The derivative norm is bounded by its remainder norm and the norm of the quadratic. -/
theorem norm_iteratedFDeriv_le_add_normalQuadratic {f : E (d := d) → ℝ} {x : E (d := d)}
    (hf : ContDiffAt ℝ 3 f x) (n : Fin d) (c : ℝ) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      ‖iteratedFDeriv ℝ k (f - c • normalQuadratic n) x‖ +
        |c| * ‖iteratedFDeriv ℝ k (normalQuadratic n) x‖ := by
  let A := iteratedFDeriv ℝ k f x
  let B := c • iteratedFDeriv ℝ k (normalQuadratic n) x
  rw [iteratedFDeriv_sub_normalQuadratic hf n c hk, ← Real.norm_eq_abs, ← norm_smul]
  change ‖A‖ ≤ ‖A - B‖ + ‖B‖
  calc
    ‖A‖ = ‖(A - B) + B‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _

/-- A coordinate Hessian entry differs from its normal trace by at most
the second derivative norm of the quadratic remainder. -/
theorem abs_secondPartial_sub_normal_trace_le {f : E (d := d) → ℝ} {x : E (d := d)}
    (hf : ContDiffAt ℝ 3 f x) (n i j : Fin d) (c : ℝ) :
    |secondPartial i j f x - (if i = n ∧ j = n then c else 0)| ≤
      ‖iteratedFDeriv ℝ 2 (f - c • normalQuadratic n) x‖ := by
  let m : Fin 2 → E (d := d) := ![Pi.single i 1, Pi.single j 1]
  have hq : c * secondPartial i j (normalQuadratic n) x = if i = n ∧ j = n then c else 0 := by
    rw [secondPartial_normalQuadratic]
    by_cases hi : i = n <;> by_cases hj : j = n <;> simp [hi, hj]
  have hval : iteratedFDeriv ℝ 2 (f - c • normalQuadratic n) x m =
      secondPartial i j f x - (if i = n ∧ j = n then c else 0) := by
    rw [iteratedFDeriv_sub_normalQuadratic hf n c (by decide), sub_apply, smul_apply]
    change secondPartial i j f x - c • secondPartial i j (normalQuadratic n) x = _
    rw [smul_eq_mul, hq]
  have h := (iteratedFDeriv ℝ 2 (f - c • normalQuadratic n) x).le_opNorm m
  rw [hval, Real.norm_eq_abs, Fin.prod_univ_two] at h
  simpa only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single, norm_one, mul_one] using h

/-- A derivative of the Hessian is controlled by the third derivative of the remainder. -/
theorem norm_fderiv_secondPartial_le_normal_remainder {f : E (d := d) → ℝ} {x : E (d := d)}
    (hf : ContDiffAt ℝ 3 f x) (n i j : Fin d) (c : ℝ) :
    ‖fderiv ℝ (secondPartial i j f) x‖ ≤ ‖iteratedFDeriv ℝ 3 (f - c • normalQuadratic n) x‖ := by
  rw [iteratedFDeriv_sub_normalQuadratic hf n c le_rfl, iteratedFDeriv_three_normalQuadratic,
    smul_zero, sub_zero]
  exact norm_fderiv_secondPartial_le hf i j

end LatticeProb.Elliptic
