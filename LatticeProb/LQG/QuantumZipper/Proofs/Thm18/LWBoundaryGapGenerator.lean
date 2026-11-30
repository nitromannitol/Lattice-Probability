import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.FrozenLocalDynkin
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The gap power for two ordered real Loewner coordinates

For `0 < x < y`, the ratio `1 - x / y` raised to the boundary exponent
is a supermartingale test function for the real two-point Loewner flow.
This module proves the generator inequality on the region where both
coordinates remain positive.
-/

noncomputable section

open Filter Topology

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.FrozenMart QuantumZipper.Dynkin

private theorem hasDerivAt_affine (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a + s * b) b t := by
  simpa using ((hasDerivAt_id t).mul_const b).const_add a

private theorem deriv_deriv_gap_power_line {x y q p : ℝ} (hxy : x < y) (hy : 0 < y) :
    deriv (deriv (fun t : ℝ => (1 - (x + t * q) / (y + t * q)) ^ p)) 0 =
      (1 - x / y) ^ p * (p * (p + 1) * q ^ 2 / y ^ 2) := by
  have hg : 0 < y - x := sub_pos.mpr hxy
  have hden : ∀ᶠ t : ℝ in 𝓝 0, 0 < y + t * q := by
    have hc : Tendsto (fun t : ℝ => y + t * q) (𝓝 0) (𝓝 y) := by
      simpa only [zero_mul, add_zero] using (hasDerivAt_affine y q 0).continuousAt.tendsto
    have hp : ∀ᶠ z : ℝ in 𝓝 y, 0 < z := Ioi_mem_nhds hy
    exact hc.eventually hp
  have heq :
      (fun t : ℝ => (1 - (x + t * q) / (y + t * q)) ^ p) =ᶠ[𝓝 0]
        (fun t : ℝ => (y - x) ^ p * (y + t * q) ^ (-p)) := by
    filter_upwards [hden] with t ht
    rw [show 1 - (x + t * q) / (y + t * q) = (y - x) / (y + t * q) by
      field_simp [ht.ne']
      ring, Real.div_rpow hg.le ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]
  have hfirst : deriv (fun t : ℝ => (y - x) ^ p * (y + t * q) ^ (-p)) =ᶠ[𝓝 0]
      fun t : ℝ => ((y - x) ^ p * (-p) * q) * (y + t * q) ^ (-p - 1) := by
    filter_upwards [hden] with t ht
    have hd := (Real.hasDerivAt_rpow_const (p := -p) (.inl ht.ne')).comp t
      (hasDerivAt_affine y q t) |>.const_mul ((y - x) ^ p)
    simp only [Function.comp_def] at hd
    rw [hd.deriv]
    ring
  rw [heq.deriv.deriv_eq, hfirst.deriv_eq]
  have hd := (Real.hasDerivAt_rpow_const (p := -p - 1) (x := y + 0 * q)
    (.inl (by simpa using hy.ne'))).comp 0 (hasDerivAt_affine y q 0)
      |>.const_mul ((y - x) ^ p * (-p) * q)
  simp only [Function.comp_def] at hd
  rw [hd.deriv]
  simp only [zero_mul, add_zero]
  rw [show 1 - x / y = (y - x) / y by field_simp [hy.ne'], Real.div_rpow hg.le hy.le,
    show -p - 1 - 1 = -p + (-2) by ring, Real.rpow_add hy, Real.rpow_neg hy.le,
    Real.rpow_neg hy.le, Real.rpow_two]
  ring

/-- The boundary exponent (8/kappa-1) gives nonpositive generator on
the real two-point gap ratio. -/
theorem dynkinGen_boundary_gap_rpow_nonpos {κ x y : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8)
    (hx : 0 < x) (hxy : x < y) :
    dynkinGen (fun w : ℝ × ℝ => (2 / w.1, 2 / w.2))
      (-Real.sqrt κ, -Real.sqrt κ)
      (fun w : ℝ × ℝ => (1 - w.1 / w.2) ^ (8 / κ - 1)) (x, y) ≤ 0 := by
  have hy : 0 < y := hx.trans hxy
  let p := 8 / κ - 1
  let r := 1 - x / y
  have hp : 0 < p := by dsimp [p]; rw [sub_pos, lt_div_iff₀ hκ]; linarith
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hy).2 hxy)
  have hf : ContDiffAt ℝ 2 (fun w : ℝ × ℝ => (1 - w.1 / w.2) ^ p) (x, y) :=
    (Real.contDiffAt_rpow_const_of_ne hr.ne').comp (x, y)
      (contDiffAt_const.sub (contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt hy.ne'))
  unfold dynkinGen
  rw [fderiv_apply_eq_deriv_line (hf.differentiableAt (by norm_num)),
    iteratedFDeriv_two_eq_deriv_deriv_line hf]
  change deriv (fun t : ℝ => (1 - (x + t * (2 / x)) / (y + t * (2 / y))) ^ p) 0 +
    (1 / 2) * deriv (deriv (fun t : ℝ =>
      (1 - (x + t * (-Real.sqrt κ)) / (y + t * (-Real.sqrt κ))) ^ p)) 0 ≤ 0
  have hdiv := (hasDerivAt_affine x (2 / x) 0).div (hasDerivAt_affine y (2 / y) 0)
    (by simpa using hy.ne')
  have hd := hdiv.const_sub (1 : ℝ)
  have hp' := (Real.hasDerivAt_rpow_const (x := (1 - (x + 0 * (2 / x)) /
      (y + 0 * (2 / y)))) (p := p) (.inl (by simpa [r] using hr.ne'))).comp 0 hd
  simp only [Function.comp_def, Pi.div_apply] at hp'
  rw [hp'.deriv, deriv_deriv_gap_power_line hxy hy]
  simp only [zero_mul, add_zero, neg_sq, Real.sq_sqrt hκ.le]
  change p * r ^ (p - 1) * (-((2 / x * y - x * (2 / y)) / y ^ 2)) +
    (1 / 2) * (r ^ p * (p * (p + 1) * κ / y ^ 2)) ≤ 0
  have hcancel : (p + 1) * κ = 8 := by
    dsimp [p]
    field_simp [hκ.ne']
    ring
  have hdrift : -((2 / x * y - x * (2 / y)) / y ^ 2) =
      (-2 * (1 + y / x) / y ^ 2) * r := by
    dsimp [r]
    field_simp [hx.ne', hy.ne']
    ring
  rw [hdrift, Real.rpow_sub hr, Real.rpow_one]
  have heq :
      p * (r ^ p / r) * ((-2 * (1 + y / x) / y ^ 2) * r) +
        (1 / 2) * (r ^ p * (p * (p + 1) * κ / y ^ 2)) =
          p * r ^ p / y ^ 2 * (4 - 2 * (1 + y / x)) := by
    rw [show p * (p + 1) * κ = p * 8 by rw [mul_assoc, hcancel]]
    field_simp [hr.ne', hy.ne']
    ring
  rw [heq]
  have hratio : 1 ≤ y / x := (one_le_div hx).2 hxy.le
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

end QuantumZipper.Thm18Asm.LWFar
