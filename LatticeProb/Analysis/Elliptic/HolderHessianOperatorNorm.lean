import LatticeProb.Analysis.Elliptic.FlattenedEllipticOperator
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# From coordinate Hessian bounds to operator-norm Hölder bounds

The coordinate second derivatives control the whole Hessian by the finite
sum over the coordinate basis.
-/

namespace LatticeProb.Elliptic

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- An entrywise Hessian increment bound controls the operator norm. -/
theorem norm_iteratedFDeriv_two_sub_le_of_coordinate_bound
    (f : E (d := d) → ℝ) (x y : E (d := d)) {B : ℝ} (hB : 0 ≤ B)
    (hij : ∀ i j, |secondPartial i j f x - secondPartial i j f y| ≤ B) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤ (d : ℝ) ^ 2 * B := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  rw [Fin.prod_univ_two, hm]
  simp only [sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    iteratedFDeriv_two_apply_eq_sum_secondPartial_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound (i j : Fin d) :
      |(m 0 i * m 1 j) * (secondPartial i j f x - secondPartial i j f y)| ≤
        (‖m 0‖ * ‖m 1‖) * B := by
    rw [abs_mul, abs_mul]
    have hv : |m 0 i| ≤ ‖m 0‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (m 0) i
    have hw : |m 1 j| ≤ ‖m 1‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (m 1) j
    apply mul_le_mul _ (hij i j) (abs_nonneg _) (by positivity)
    exact mul_le_mul hv hw (abs_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (‖m 0‖ * ‖m 1‖) * B := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hbound i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Finite coordinate Hölder norm controls the Hessian increment in operator norm. -/
theorem norm_iteratedFDeriv_two_sub_le_of_c2HolderNorm {σ : ℝ}
    {S : Set (E (d := d))} {f : E (d := d) → ℝ}
    (hf : c2HolderNorm σ S f < ⊤) {x y : E (d := d)} (hx : x ∈ S) (hy : y ∈ S) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤
      (d : ℝ) ^ 2 * (c2HolderNorm σ S f).toReal * radius (x - y) ^ σ := by
  have h : 0 ≤ (c2HolderNorm σ S f).toReal * radius (x - y) ^ σ :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (radius_nonneg _) _)
  have hD := norm_iteratedFDeriv_two_sub_le_of_coordinate_bound f x y h
    (fun i j => abs_sub_secondPartial_le_c2HolderNorm_toReal hf i j hx hy)
  simpa only [mul_assoc] using hD

end LatticeProb.Elliptic
