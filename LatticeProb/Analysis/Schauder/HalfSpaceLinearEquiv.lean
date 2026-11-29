import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Aligning a linear change of coordinates with a half-space

Composing with an isometry on the right can make an invertible linear map
preserve the sign of a specified normal coordinate.
-/

namespace LatticeProb.Analysis.Schauder

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A linear isometry can carry a vector to any vector of the same norm. -/
theorem exists_linearIsometryEquiv_apply_eq_of_norm_eq {u v : V} (h : ‖u‖ = ‖v‖) :
    ∃ R : V ≃ₗᵢ[ℝ] V, R u = v := by
  by_cases hzero : u + v = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -u = v
    calc
      -u = (u + v) - u := by rw [hzero, zero_sub]
      _ = v := by abel
  · refine ⟨Submodule.reflection (ℝ ∙ (u + v)), ?_⟩
    have hsq : ‖u + v‖ ^ 2 = 2 * ⟪u + v, u⟫ := by
      rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, ← h, real_inner_comm u v]
      ring
    have hne : ‖u + v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hzero)
    have hcoef : 2 * (⟪u + v, u⟫ / ‖u + v‖ ^ 2) = 1 := by
      rw [← mul_div_assoc, ← hsq, div_self hne]
    rw [Submodule.reflection_singleton_apply, two_smul, ← add_smul, ← two_mul]
    simp only [RCLike.ofReal_real_eq_id, id_eq, hcoef, one_smul]
    abel

/-- An invertible linear map followed in its input by a suitable isometry
multiplies a prescribed normal coordinate by a strictly positive scalar. -/
theorem exists_halfSpace_aligned_linearIsometryEquiv [CompleteSpace V]
    (B : V ≃L[ℝ] V) (e : V) (he : ‖e‖ = 1) :
    ∃ (R : V ≃ₗᵢ[ℝ] V) (b : ℝ), 0 < b ∧ ∀ x, ⟪B (R x), e⟫ = b * ⟪x, e⟫ := by
  let A : V →L[ℝ] V := B
  let q := A.adjoint e
  have hq : q ≠ 0 := by
    intro hz
    have h := A.adjoint_inner_right (B.symm e) e
    change ⟪B.symm e, q⟫ = ⟪B (B.symm e), e⟫ at h
    simp only [hz, inner_zero_right, B.apply_symm_apply, real_inner_self_eq_norm_sq, he, one_pow] at h
    exact zero_ne_one h
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  let w : V := ‖q‖⁻¹ • q
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hqpos.le,
      inv_mul_cancel₀ hqpos.ne']
  obtain ⟨R, hRe⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq (he.trans hw.symm)
  have hqeq : q = ‖q‖ • R e := by
    rw [hRe]
    change q = ‖q‖ • (‖q‖⁻¹ • q)
    rw [smul_smul, mul_inv_cancel₀ hqpos.ne', one_smul]
  refine ⟨R, ‖q‖, hqpos, fun x => ?_⟩
  calc
    ⟪B (R x), e⟫ = ⟪R x, q⟫ := (A.adjoint_inner_right (R x) e).symm
    _ = ⟪R x, ‖q‖ • R e⟫ := congrArg (inner ℝ (R x)) hqeq
    _ = ‖q‖ * ⟪R x, R e⟫ := by rw [real_inner_smul_right]
    _ = _ := by rw [R.inner_map_map]

end LatticeProb.Analysis.Schauder
