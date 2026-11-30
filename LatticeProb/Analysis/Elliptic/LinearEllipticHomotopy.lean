import LatticeProb.Analysis.Elliptic.CoordinateEllipticOperator
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The factorized homotopy from the Laplacian

Concatenating two sets of directions with square-root weights realizes
the linear homotopy between their principal matrices.
-/

namespace LatticeProb.Elliptic

open Set
open scoped BigOperators

variable {d : ℕ} {ι : Type*} [Fintype ι]
private abbrev E := Fin d → ℝ

/-- The coefficient matrix of the perturbation of the Laplacian. -/
noncomputable def principalError (V : E (d := d) → ι → E (d := d)) (i j : Fin d)
    (x : E (d := d)) : ℝ :=
  (∑ k, V x k i * V x k j) - if i = j then 1 else 0

/-- The principal directions of the homotopy from the Laplacian. -/
noncomputable def homotopyDirections (V : E (d := d) → ι → E (d := d)) (t : ℝ)
    (x : E (d := d)) : Fin d ⊕ ι → E (d := d) :=
  Sum.elim (fun i => Real.sqrt (1 - t) • Pi.single i 1) (fun k => Real.sqrt t • V x k)

/-- The directional quadratic form of the homotopy is the convex combination
of the two directional quadratic forms. -/
theorem sum_homotopyDirections_mul (V : E (d := d) → ι → E (d := d)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : E (d := d)) (i j : Fin d) :
    ∑ k, homotopyDirections V t x k i * homotopyDirections V t x k j =
      (if i = j then 1 else 0) + t * principalError V i j x := by
  classical
  rw [Fintype.sum_sum_type]
  have hleft (k : Fin d) :
      homotopyDirections V t x (Sum.inl k) i * homotopyDirections V t x (Sum.inl k) j =
        (1 - t) * ((Pi.single k (1 : ℝ) : E (d := d)) i * (Pi.single k (1 : ℝ) : E (d := d)) j) := by
    simp only [homotopyDirections, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
    have hsq := Real.sq_sqrt (sub_nonneg.mpr ht.2)
    linear_combination ((Pi.single k (1 : ℝ) : E (d := d)) i * (Pi.single k (1 : ℝ) : E (d := d)) j) * hsq
  have hright (k : ι) :
      homotopyDirections V t x (Sum.inr k) i * homotopyDirections V t x (Sum.inr k) j =
        t * (V x k i * V x k j) := by
    simp only [homotopyDirections, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    have hsq := Real.sq_sqrt ht.1
    linear_combination (V x k i * V x k j) * hsq
  simp only [hleft, hright, ← Finset.mul_sum, principalError]
  have hdiag : ∑ k : Fin d, (Pi.single k (1 : ℝ) : E (d := d)) i * (Pi.single k (1 : ℝ) : E (d := d)) j =
      if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [Pi.single_apply]
      simp
    · have hz (k : Fin d) : (Pi.single k (1 : ℝ) : E (d := d)) i * (Pi.single k (1 : ℝ) : E (d := d)) j = 0 := by
        by_cases hki : k = i
        · subst k
          simp [Ne.symm hij]
        · simp [Pi.single_apply, Ne.symm hki]
      simp [hz, hij]
  rw [hdiag]
  ring

/-- A directional lower bound at the perturbation endpoint persists throughout the homotopy. -/
theorem le_sum_sq_homotopyDirections (V : E (d := d) → ι → E (d := d)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : E (d := d)) (i : Fin d) {lam : ℝ} (hlam : lam ≤ 1)
    (hV : lam ≤ ∑ k, (V x k i) ^ 2) :
    lam ≤ ∑ k, (homotopyDirections V t x k i) ^ 2 := by
  simp only [pow_two] at hV ⊢
  rw [sum_homotopyDirections_mul V ht, principalError, ite_eq_left rfl]
  have h := mul_le_mul_of_nonneg_left hV ht.1
  have h' := mul_le_mul_of_nonneg_left hlam (sub_nonneg.mpr ht.2)
  nlinarith

/-- The coordinate expression of the factorized homotopy. -/
theorem linearEllipticOperator_homotopyDirections
    (V : E (d := d) → ι → E (d := d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (b : E (d := d) → E (d := d)) (c u : E (d := d) → ℝ) (x : E (d := d)) :
    linearEllipticOperator (homotopyDirections V t) (t • b) (t • c) u x =
      laplacian u x + t * coordinateEllipticOperator (principalError V) (fun i y => b y i) c u x := by
  classical
  rw [linearEllipticOperator_eq_coordinate]
  simp only [sum_homotopyDirections_mul V ht, coordinateEllipticOperator, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, laplacian]
  have hdiag (i : Fin d) :
      (∑ j, (if i = j then (1 : ℝ) else 0) * secondPartial i j u x) = secondPartial i i u x := by
    simp [ite_mul, Finset.sum_ite_eq]
  simp only [hdiag]
  simp only [mul_add, mul_sub, Finset.mul_sum]
  ring

/-- At the right endpoint, the principal error and the Laplacian give the original operator. -/
theorem laplacian_add_coordinateEllipticOperator_principalError
    (V : E (d := d) → ι → E (d := d)) (b : E (d := d) → E (d := d)) (c u : E (d := d) → ℝ)
    (x : E (d := d)) :
    laplacian u x + coordinateEllipticOperator (principalError V) (fun i y => b y i) c u x =
      linearEllipticOperator V b c u x := by
  classical
  rw [linearEllipticOperator_eq_coordinate]
  simp only [coordinateEllipticOperator, principalError, sub_mul, Finset.sum_sub_distrib, laplacian]
  have hdiag (i : Fin d) :
      (∑ j, (if i = j then (1 : ℝ) else 0) * secondPartial i j u x) = secondPartial i i u x := by
    simp [ite_mul, Finset.sum_ite_eq]
  simp only [hdiag]
  ring

end LatticeProb.Elliptic
