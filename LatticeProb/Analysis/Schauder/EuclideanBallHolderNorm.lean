import LatticeProb.Analysis.Schauder.CoordinateLaplacian
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# Coordinate Hölder norms on the Euclidean unit ball

An operator-norm Hölder Hessian controls the coordinate Hessian.
Convexity bounds the first derivatives and the function from their
values at the center.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}

/-- A Hölder Hessian on the Euclidean unit ball implies finiteness of the coordinate norm. -/
theorem c2HolderNorm_euclidean_unitBall_lt_top {u : Euc d → ℝ} {σ H : ℝ}
    (hσ : 0 ≤ σ) (hH : 0 ≤ H) (hu : ContDiffOn ℝ 2 u (ball 0 1))
    (hU : ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ σ) :
    c2HolderNorm σ {x : Fin d → ℝ | radius x < 1}
      (u ∘ (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm) < ⊤ := by
  let e := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm
  let S : Set (Fin d → ℝ) := {x | radius x < 1}
  let B := ball (0 : Euc d) 1
  have hB : IsOpen B := isOpen_ball
  have hBc : Convex ℝ B := convex_ball _ _
  have h₀ : (0 : Euc d) ∈ B := mem_ball_self zero_lt_one
  have hmap : MapsTo e S B := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    change radius x < 1 at hx
    rw [radius_norm] at hx
    exact hx
  let D := fderiv ℝ u
  let Q := fderiv ℝ D
  let M₂ := ‖Q 0‖ + H
  let M₁ := ‖D 0‖ + M₂
  let M₀ := ‖u 0‖ + M₁
  have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hQ (x : Euc d) (hx : x ∈ B) : ‖Q x‖ ≤ M₂ := by
    have h := hU x hx 0 h₀
    rw [sub_zero] at h
    have h' := (norm_add_le (Q x - Q 0) (Q 0))
    rw [sub_add_cancel] at h'
    refine h'.trans ?_
    have hp : ‖x‖ ^ σ ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) (mem_ball_zero_iff.mp hx).le hσ
    exact (add_le_add ((h.trans (mul_le_of_le_one_right hH hp))) le_rfl).trans_eq (add_comm _ _)
  have hDdiff (x : Euc d) (hx : x ∈ B) : DifferentiableAt ℝ D x :=
    ((hu.contDiffAt (hB.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD (x : Euc d) (hx : x ∈ B) : ‖D x‖ ≤ M₁ := by
    have h := hBc.norm_image_sub_le_of_norm_fderiv_le hDdiff hQ h₀ hx
    rw [sub_zero] at h
    have he := norm_add_le (D x - D 0) (D 0)
    rw [sub_add_cancel] at he
    exact he.trans ((add_le_add (h.trans (mul_le_of_le_one_right hM₂ (mem_ball_zero_iff.mp hx).le))
      le_rfl).trans_eq (add_comm _ _))
  have hv (x : Euc d) (hx : x ∈ B) : |u x| ≤ M₀ := by
    have h := hBc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hu.contDiffAt (hB.mem_nhds hz)).differentiableAt (by norm_num)) hD h₀ hx
    rw [sub_zero] at h
    have he := norm_add_le (u x - u 0) (u 0)
    rw [sub_add_cancel] at he
    rw [← Real.norm_eq_abs]
    exact he.trans ((add_le_add (h.trans (mul_le_of_le_one_right hM₁ (mem_ball_zero_iff.mp hx).le))
      le_rfl).trans_eq (add_comm _ _))
  have hnormsingle (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have hfirst (i : Fin d) (x : Fin d → ℝ) (hx : x ∈ S) :
      |partialDeriv i (u ∘ e) x| ≤ M₁ := by
    unfold partialDeriv
    rw [fderiv_comp x ((hu.contDiffAt (hB.mem_nhds (hmap hx))).differentiableAt (by norm_num))
      e.differentiableAt, ContinuousLinearEquiv.fderiv]
    change |D (e x) (EuclideanSpace.single i 1)| ≤ M₁
    have h := (D (e x)).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    rw [hnormsingle, mul_one, Real.norm_eq_abs] at h
    exact h.trans (hD (e x) (hmap hx))
  have hh (i j : Fin d) (x : Fin d → ℝ) (hx : x ∈ S) :
      |secondPartial i j (u ∘ e) x| ≤ M₂ := by
    rw [secondPartial_comp_euclideanSpace_equiv_symm, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Real.norm_eq_abs]
    have h := (Q (e x) (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)
    rw [hnormsingle, mul_one] at h
    refine h.trans ?_
    have he := (Q (e x)).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    rw [hnormsingle, mul_one] at he
    exact he.trans (hQ (e x) (hmap hx))
  have hi (i j : Fin d) (x : Fin d → ℝ) (hx : x ∈ S) (y : Fin d → ℝ) (hy : y ∈ S) :
      |secondPartial i j (u ∘ e) x - secondPartial i j (u ∘ e) y| ≤ H * radius (x - y) ^ σ := by
    rw [secondPartial_comp_euclideanSpace_equiv_symm, secondPartial_comp_euclideanSpace_equiv_symm]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← Real.norm_eq_abs]
    have h₁ := ((Q (e x) - Q (e y)) (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)
    rw [hnormsingle, mul_one] at h₁
    have h₂ := (Q (e x) - Q (e y)).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    rw [hnormsingle, mul_one] at h₂
    change ‖(Q (e x) - Q (e y)) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ _
    refine h₁.trans (h₂.trans ?_)
    have h := hU (e x) (hmap hx) (e y) (hmap hy)
    rw [← e.map_sub, ← radius_norm] at h
    exact h
  refine (c2HolderNorm_le_of_bounds (fun x hx => hv (e x) (hmap hx)) hfirst hh hi).trans_lt ?_
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)⟩,
        ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top))⟩,
      ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top))⟩

end LatticeProb.Analysis.Schauder
