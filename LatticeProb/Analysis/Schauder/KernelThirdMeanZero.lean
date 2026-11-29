import LatticeProb.Analysis.Schauder.KernelChainIntegrable
import LatticeProb.Analysis.Schauder.KernelL1
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Cancellation of third derivatives of the heat kernel

An integral of a directional derivative vanishes when the function and
its derivative are integrable. Apply this to a second heat-kernel derivative.
-/

namespace LatticeProb.Analysis.Schauder

open MeasureTheory

variable {d : ℕ}

/-- Third directional derivatives of the heat kernel have integral zero. -/
theorem integral_dirDeriv_three_heatKernel {t : ℝ} (ht : 0 < t) (a b c : Euc d) :
    ∫ y, dirDeriv a (dirDeriv b (dirDeriv c (heatKernel d t))) y = 0 := by
  let f := dirDeriv b (dirDeriv c (heatKernel d t))
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_dirDeriv (contDiff_dirDeriv ((contDiff_heatKernel t).of_le le_top) c) b
  have hi : Integrable f := integrable_dirDeriv_dirDeriv_heatKernel ht c b
  have hi' : Integrable (fun y => fderiv ℝ f y a) := integrable_dirDeriv_three_heatKernel ht a b c
  have hconst : ∀ y : Euc d, fderiv ℝ (fun _ : Euc d => (1 : ℝ)) y a = 0 := by
    intro y
    simp only [fderiv_const_apply, zero_apply]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := a)
    (f := f) (g := fun _ : Euc d => (1 : ℝ))
    (by simpa only [mul_one] using hi')
    (by simp)
    (by simpa only [mul_one] using hi)
    (fun y _ => hf.differentiable (by simp) y)
    (fun _ _ => differentiableAt_const _)
  apply neg_eq_zero.mp
  simpa only [hconst, mul_zero, integral_zero, mul_one, f, dirDeriv] using h.symm

end LatticeProb.Analysis.Schauder
