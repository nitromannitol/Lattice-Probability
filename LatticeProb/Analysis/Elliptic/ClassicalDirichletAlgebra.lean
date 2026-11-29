import LatticeProb.Analysis.Elliptic.SupEstimateProved

/-!
# Algebra and uniqueness of classical Dirichlet solutions

Division by the positive leading coefficient normalizes the Laplacian.
The supremum estimate gives uniqueness for a nonnegative mass coefficient.
-/

namespace LatticeProb.Elliptic

open Set
open scoped ENNReal

variable {d : ℕ} {U : Set (Fin d → ℝ)} {μ a : ℝ}
  {f u v : (Fin d → ℝ) → ℝ}

/-- Pointwise subtraction commutes with the coordinate Laplacian at a twice differentiable point. -/
theorem laplacian_sub {x : Fin d → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) :
    laplacian (u - v) x = laplacian u x - laplacian v x := by
  unfold laplacian secondPartial
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_sub_apply hu hv]
  rfl

/-- The difference of two solutions solves the equation with the difference of the data. -/
theorem IsClassicalDirichletSolution.sub {g : (Fin d → ℝ) → ℝ} (hU : IsOpen U)
    (hu : IsClassicalDirichletSolution U μ a f u)
    (hv : IsClassicalDirichletSolution U μ a g v) :
    IsClassicalDirichletSolution U μ a (f - g) (u - v) := by
  refine ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, ?_, ?_⟩
  · intro x hx
    simp only [Pi.sub_apply, hu.2.2.1 x hx, hv.2.2.1 x hx, sub_self]
  · intro x hx
    rw [laplacian_sub (hu.1.contDiffAt (hU.mem_nhds hx)) (hv.1.contDiffAt (hU.mem_nhds hx))]
    simp only [Pi.sub_apply]
    rw [← hu.2.2.2 x hx, ← hv.2.2.2 x hx]
    ring

/-- Dividing the equation by its leading coefficient preserves the solution and boundary data. -/
theorem isClassicalDirichletSolution_div_iff (ha : a ≠ 0) :
    IsClassicalDirichletSolution U (μ / a) 1 (fun x => f x / a) u ↔
      IsClassicalDirichletSolution U μ a f u := by
  have hdiv (x : Fin d → ℝ) :
      μ / a * u x - 1 * laplacian u x = f x / a ↔
        μ * u x - a * laplacian u x = f x := by
    rw [one_mul, div_mul_eq_mul_div, div_sub' ha, mul_comm a]
    exact div_left_inj' ha
  unfold IsClassicalDirichletSolution
  simp only [hdiv]

/-- Two classical zero-boundary solutions with the same datum agree on the closure. -/
theorem IsClassicalDirichletSolution.eqOn_closure (hd : 2 ≤ d) (hU : IsOpen U)
    (hconn : IsConnected U) (hb : Bornology.IsBounded U) (ha : 0 < a) (hμ : 0 ≤ μ)
    (hu : IsClassicalDirichletSolution U μ a f u)
    (hv : IsClassicalDirichletSolution U μ a f v) :
    EqOn u v (closure U) := by
  have hdif : IsClassicalDirichletSolution U μ a (fun _ => 0) (u - v) := by
    change IsClassicalDirichletSolution U μ a (0 : (Fin d → ℝ) → ℝ) (u - v)
    simpa only [sub_self] using hu.sub hU hv
  have hzero : supNorm U (fun _ => 0) = 0 := by
    refine le_antisymm (iSup_le fun x => iSup_le fun hx => ?_) bot_le
    simp only [abs_zero, ENNReal.ofReal_zero, le_refl]
  obtain ⟨C, _, hC⟩ := External.gilbargTrudingerSupEstimate_holds d hd U hU hconn hb
  have hle := hC a μ ha hμ (fun _ => 0) (u - v) (by rw [hzero]; exact ENNReal.zero_lt_top) hdif
  rw [hzero, mul_zero] at hle
  have hequal : EqOn u v U := by
    intro x hx
    have hsup : supNorm U (u - v) = 0 := le_antisymm hle bot_le
    have h := abs_le_supNorm_toReal (f := u - v) (by rw [hsup]; exact ENNReal.zero_lt_top) hx
    rw [hsup, ENNReal.toReal_zero, Pi.sub_apply, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  intro x hx
  by_cases hxU : x ∈ U
  · exact hequal hxU
  · have hfront : x ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hx, hxU⟩
    rw [hu.2.2.1 x hfront, hv.2.2.1 x hfront]

end LatticeProb.Elliptic
