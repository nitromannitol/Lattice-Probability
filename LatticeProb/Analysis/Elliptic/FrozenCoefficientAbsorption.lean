import LatticeProb.Analysis.Elliptic.HolderCoefficientProduct

/-!
# Absorption of the leading coefficient error

A constant-coefficient estimate controls the principal operator with nearby
coefficients as soon as their scalar Hölder differences are small enough.
-/

namespace LatticeProb.Elliptic

open Set
open scoped ENNReal

variable {d : ℕ} {σ : ℝ} {S : Set (Fin d → ℝ)}

/-- The scalar norm depends only on the values on its domain. -/
theorem c0HolderNorm_congr {f g : (Fin d → ℝ) → ℝ} (h : EqOn f g S) :
    c0HolderNorm σ S f = c0HolderNorm σ S g := by
  unfold c0HolderNorm supNorm holderSeminorm
  congr 1
  · refine iSup_congr fun x => iSup_congr fun hx => ?_
    rw [h hx]
  · refine iSup_congr fun x => iSup_congr fun hx =>
      iSup_congr fun y => iSup_congr fun hy => iSup_congr fun _ => ?_
    rw [h hx, h hy]

/-- A model estimate absorbs a small coefficient error acting on the
Hessian of the same function. The constants are expressed in terms of
the model constant and the bound on the scalar coefficient errors. -/
theorem c2HolderNorm_le_of_frozen_coefficient_error
    {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hsmall : K * B < 1)
    {u F g : (Fin d → ℝ) → ℝ} (hfinite : c2HolderNorm σ S u < ⊤)
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, c0HolderNorm σ S (a i j) ≤ ENNReal.ofReal B)
    (hmodel : c2HolderNorm σ S u ≤
      ENNReal.ofReal K * (supNorm S u + c0HolderNorm σ S F))
    (hF : EqOn F (g + ∑ i, ∑ j, a i j * secondPartial i j u) S) :
    c2HolderNorm σ S u ≤ ENNReal.ofReal (K / (1 - K * B)) *
      (supNorm S u + c0HolderNorm σ S g) := by
  have hterm : c0HolderNorm σ S F ≤
      c0HolderNorm σ S g + ENNReal.ofReal B * c2HolderNorm σ S u := by
    rw [c0HolderNorm_congr hF]
    exact (c0HolderNorm_add_le _ _).trans
      (add_le_add le_rfl (c0HolderNorm_sum_mul_secondPartial_le a u ha))
  have hbound := hmodel.trans (mul_le_mul' le_rfl (add_le_add le_rfl hterm))
  rw [← add_assoc, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hK] at hbound
  have hab := le_of_le_add_ofReal_mul_self hfinite (mul_nonneg hK hB) hsmall hbound
  have hdiv : 0 ≤ 1 / (1 - K * B) := div_nonneg zero_le_one (sub_nonneg.mpr hsmall.le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hdiv] at hab
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hab

end LatticeProb.Elliptic
