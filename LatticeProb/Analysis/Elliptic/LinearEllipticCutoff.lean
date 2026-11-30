import LatticeProb.Analysis.Elliptic.VariableCoefficientComparison

/-!
# Cutoff product rule for factorized elliptic operators

The commutator between a factorized elliptic operator and multiplication by a cutoff is the
operator applied to the cutoff plus a contraction of the two gradients.
-/

namespace LatticeProb.Elliptic

open Filter
open scoped Topology BigOperators

noncomputable section

variable {d : ℕ}

private theorem fderiv_fderiv_mul_apply_self {χ u : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hχ : ContDiffAt ℝ 2 χ x) (hu : ContDiffAt ℝ 2 u x)
    (v : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x v v =
      χ x * fderiv ℝ (fderiv ℝ u) x v v +
        2 * (fderiv ℝ χ x v * fderiv ℝ u x v) +
        u x * fderiv ℝ (fderiv ℝ χ) x v v := by
  have hχ1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ χ z :=
    (hχ.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hu1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ u z :=
    (hu.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hderiv : fderiv ℝ (fun z => χ z * u z) =ᶠ[𝓝 x]
      fun z => χ z • fderiv ℝ u z + u z • fderiv ℝ χ z := by
    filter_upwards [hχ1, hu1] with z hχz huz
    exact fderiv_mul hχz huz
  have hχ2 : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hH : HasFDerivAt (fun z => χ z • fderiv ℝ u z + u z • fderiv ℝ χ z)
      ((χ x • fderiv ℝ (fderiv ℝ u) x + (fderiv ℝ χ x).smulRight (fderiv ℝ u x)) +
        (u x • fderiv ℝ (fderiv ℝ χ) x + (fderiv ℝ u x).smulRight (fderiv ℝ χ x))) x :=
    ((hχ.differentiableAt (by norm_num)).hasFDerivAt.smul hu2.hasFDerivAt).add
      ((hu.differentiableAt (by norm_num)).hasFDerivAt.smul hχ2.hasFDerivAt)
  rw [hderiv.fderiv_eq, hH.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- Multiplication by a cutoff produces the two operator terms and a gradient contraction. -/
theorem linearEllipticOperator_mul {ι : Type*} [Fintype ι]
    {V : (Fin d → ℝ) → ι → (Fin d → ℝ)}
    {b : (Fin d → ℝ) → (Fin d → ℝ)} {μ χ u : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hχ : ContDiffAt ℝ 2 χ x) (hu : ContDiffAt ℝ 2 u x) :
    linearEllipticOperator V b μ (fun y => χ y * u y) x =
      χ x * linearEllipticOperator V b μ u x +
        u x * linearEllipticOperator V b (fun _ => 0) χ x +
        2 * ∑ k, fderiv ℝ χ x (V x k) * fderiv ℝ u x (V x k) := by
  unfold linearEllipticOperator
  rw [fderiv_fun_mul (hχ.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fderiv_fderiv_mul_apply_self hχ hu, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_apply, smul_apply, smul_eq_mul, zero_mul, sub_zero]
  ring

/-- The gradient contraction can be written using the coordinate derivatives of the second factor. -/
theorem gradient_contraction_eq_coordinate_sum {ι : Type*} [Fintype ι]
    (V : (Fin d → ℝ) → ι → (Fin d → ℝ)) (χ u : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    2 * ∑ k, fderiv ℝ χ x (V x k) * fderiv ℝ u x (V x k) =
      ∑ j, (2 * ∑ k, fderiv ℝ χ x (V x k) * V x k j) * partialDeriv j u x := by
  classical
  have hvec (k : ι) : V x k = ∑ j, V x k j • Pi.single j (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hgrad (k : ι) : fderiv ℝ u x (V x k) =
      ∑ j, V x k j * partialDeriv j u x := by
    conv_lhs => rw [hvec k]
    simp only [map_sum, map_smul, smul_eq_mul, partialDeriv]
  calc 2 * ∑ k, fderiv ℝ χ x (V x k) * fderiv ℝ u x (V x k)
      = ∑ k, ∑ j, (2 * fderiv ℝ χ x (V x k) * V x k j) * partialDeriv j u x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [hgrad k]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ j, ∑ k, (2 * fderiv ℝ χ x (V x k) * V x k j) * partialDeriv j u x := by
        rw [Finset.sum_comm]
    _ = ∑ j, (2 * ∑ k, fderiv ℝ χ x (V x k) * V x k j) * partialDeriv j u x := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring


end
end LatticeProb.Elliptic
