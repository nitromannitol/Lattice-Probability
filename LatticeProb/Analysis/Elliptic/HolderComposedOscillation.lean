import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation

/-!
# Linear oscillation bounds under a shrinking change of coordinates
-/

namespace LatticeProb.Elliptic

open Set Metric LatticeProb.Euclidean.Lattice
open scoped ENNReal NNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- If the image of a map stays near a point and the map has a small
Lipschitz constant, a Lipschitz coefficient composed with it has a
small Hölder error from its value at that point. -/
theorem c0HolderNorm_comp_sub_const_le_of_lipschitz {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {U T : Set (E (d := d))} {ψ : E (d := d) → E (d := d)} {f : E (d := d) → ℝ}
    {K L : ℝ≥0} (hmap : MapsTo ψ U T) (hf : LipschitzOnWith K f T)
    (hψ : LipschitzOnWith L ψ U) {p : E (d := d)} (hp : p ∈ T)
    (hnear : ∀ x ∈ U, ‖ψ x - p‖ ≤ (L : ℝ)) :
    c0HolderNorm σ U (fun x => f (ψ x) - f p) ≤ ENNReal.ofReal (4 * (K : ℝ) * L) := by
  let A : ℝ := (K : ℝ) * L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let g (x : E (d := d)) := f (ψ x) - f p
  have h₀ (x : E (d := d)) (hx : x ∈ U) : |g x| ≤ A := by
    have h := (hf.dist_le_mul (ψ x) (hmap hx) p hp).trans
      (mul_le_mul_of_nonneg_left (hnear x hx) K.coe_nonneg)
    simpa only [g, dist_eq_norm, Real.norm_eq_abs, A] using h
  have h₁ (x : E (d := d)) (hx : x ∈ U) (y : E (d := d)) (hy : y ∈ U) :
      |g x - g y| ≤ A * radius (x - y) := by
    have h := (hf.dist_le_mul (ψ x) (hmap hx) (ψ y) (hmap hy)).trans
      (mul_le_mul_of_nonneg_left (hψ.dist_le_mul x hx y hy) K.coe_nonneg)
    have hc : |g x - g y| ≤ A * ‖x - y‖ := by
      have he : g x - g y = f (ψ x) - f (ψ y) := by dsimp [g]; ring
      simpa only [he, g, dist_eq_norm, Real.norm_eq_abs, A, mul_assoc] using h
    exact hc.trans (mul_le_mul_of_nonneg_left (pi_norm_le_radius _) hA)
  have hs := supNorm_le_of_abs_bound h₀
  have hh := HolderExtension.holderSeminorm_le_of_abs_and_radius_lipschitz hσ hσ'
    (show (0 : ℝ) < 1 by norm_num) hA hA h₀ h₁
  simp only [Real.one_rpow, div_one, one_mul] at hh
  refine (add_le_add hs hh).trans_eq ?_
  rw [← ENNReal.ofReal_add hA (by positivity)]
  congr 1
  dsimp [A]
  ring

end LatticeProb.Elliptic
