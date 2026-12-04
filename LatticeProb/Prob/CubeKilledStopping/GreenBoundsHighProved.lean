import LatticeProb.Prob.CubeKilledStopping.GreenBoundsHigh
import LatticeProb.Prob.CubeKilledStopping.VarianceScaleProved
import LatticeProb.Walk.GreenAndPotential.GreenPointwise

/-!
# The Green-function bounds in high dimension, proved

`LatticeProb.CubeKilledStopping.GreenBoundsHigh` states, as a `Prop`, the Green-function and
intersection estimates for simple random walk in dimensions `d ≥ 5` of `ssec:green-estimates` of
the divisible sandpile paper (Lawler–Limic, Propositions 2.4.1, 2.4.4, 2.4.6 and Theorem 4.3.1;
Lawler, *Intersections of Random Walks*, proof of Theorem 3.3.2 and Proposition 3.2.1).  Each of
its five clauses is a theorem of `LatticeProb/Walk/GreenAndPotential/GreenPointwise.lean`,
stated there for the translation-invariant Green function `srwGreenInf` in dimension `k + 5`:

* the tail bounds: `exists_tsum_srwGreenInf_sq_tail_le` and `exists_srwGreenInf_sup_tail_le`;
* the square summability: `summable_srwGreenInf_sq`;
* the time tail of the kernel: `exists_srwTimeTail_le` and `exists_tsum_srwTimeTail_sq_le`;
* the two intersection estimates in Green form: `exists_tsum_srwGreenInf_mul_le` and
  `exists_tsum_srwGreenInf_crossed_le`.

The bridge is that the kernel of the statement is the library's,
`heatKernel d k x y = srwHeat d k (y - x)` (`heatKernel_eq_srwHeat`), so that
`green d x y = srwGreenInf d (y - x)` and the time tail `tailKernel d m y` is `srwTimeTail d m y`;
the norm `latticeNorm` is `euclidNorm` by definition.  What remains is to reindex the shifted sums
by `z ↦ z - x` and `(z, w) ↦ (z - x, w - x)`, and to compare the powers: the library writes
`C / r^{d-4}` where the statement writes `C r^{4-d}`, the graph norm and the sup norm where the
statement has the Euclidean norm (`euclidNorm ≤ graphNorm` and `euclidNorm ≤ √d supNorm`), and
`C / √m^{d-2}` where the statement writes `C m^{(2-d)/2}`.
-/

open LatticeProb

namespace LatticeProb.CubeKilledStopping.GreenBoundsHighProof

/-- `x^e = (x^n)⁻¹` when `e = -n` and `x > 0`. -/
private theorem rpow_eq_inv_pow {x e : ℝ} (hx : 0 < x) (n : ℕ) (he : e = -(n : ℝ)) :
    x ^ e = (x ^ n)⁻¹ := by
  rw [he, Real.rpow_neg hx.le, Real.rpow_natCast]

/-- `x^e = (√x^n)⁻¹` when `e = -n/2` and `x > 0`. -/
private theorem rpow_eq_inv_sqrt_pow {x e : ℝ} (hx : 0 < x) (n : ℕ) (he : e = -(n : ℝ) / 2) :
    x ^ e = (Real.sqrt x ^ n)⁻¹ := by
  rw [he, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, neg_div,
    Real.rpow_neg hx.le]
  congr 2
  ring

/-- The Green function of the statement is the library's: `G(x,y) = srwGreenInf d (y - x)`. -/
private theorem green_eq_srwGreenInf (d : ℕ) (x y : Site d) :
    green d x y = srwGreenInf d (y - x) := by
  unfold green srwGreenInf
  exact tsum_congr fun k => heatKernel_eq_srwHeat d k x y

/-- The time tail of the statement is the library's `srwTimeTail`. -/
private theorem tailKernel_eq_srwTimeTail (d m : ℕ) (y : Site d) :
    tailKernel d m y = srwTimeTail d m y := by
  unfold tailKernel srwTimeTail
  exact tsum_congr fun j => by rw [heatKernel_eq_srwHeat, sub_zero]

/-- If `0 < a ≤ b` then `C / b^n ≤ C (a^n)⁻¹`. -/
private theorem div_pow_le_mul_inv_pow {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hab : a ≤ b)
    (n : ℕ) : C / b ^ n ≤ C * (a ^ n)⁻¹ := by
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hC (pow_pos ha n) (pow_le_pow_left₀ ha.le hab n)

/-- `C / a ≤ max C C' * a⁻¹`, and the same with the maximum on the other side. -/
private theorem div_le_max_left_mul_inv {C C' a : ℝ} (ha : 0 ≤ a⁻¹) :
    C / a ≤ max C C' * a⁻¹ := by
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) ha

private theorem div_le_max_right_mul_inv {C C' a : ℝ} (ha : 0 ≤ a⁻¹) :
    C' / a ≤ max C C' * a⁻¹ := by
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ha

end LatticeProb.CubeKilledStopping.GreenBoundsHighProof

open LatticeProb.CubeKilledStopping.GreenBoundsHighProof in
/-- **The Green-function bounds of simple random walk in dimension `d ≥ 5`**, proved: the tail
bounds `∑_{|z|≥r} G(0,z)² ≤ C r^{4-d}` and `sup_{|z|≥r} G(0,z) ≤ C r^{2-d}`, the square
summability of `G(0,·)`, the time-tail bounds `sup_y ∑_{j≥m} p_j(0,y) ≤ C m^{(2-d)/2}` and
`∑_y (∑_{j≥m} p_j(0,y))² ≤ C m^{(4-d)/2}`, and the intersection estimates in Green form
`∑_z G(x,z)G(y,z) ≤ C(1+|x-y|)^{4-d}` and `∑_{z,w} G(x,z)G(z,w)²G(y,w) ≤ C(1+|x-y|)^{4-d}`,
each with its summability.  All five clauses are theorems of
`LatticeProb/Walk/GreenAndPotential/GreenPointwise.lean`, read through
`heatKernel d k x y = srwHeat d k (y - x)`. -/
theorem LatticeProb.CubeKilledStopping.greenBoundsHigh :
    LatticeProb.CubeKilledStopping.GreenBoundsHigh := by
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 5 := ⟨d - 5, (Nat.sub_add_cancel hd).symm⟩
  have hln : (latticeNorm : Site (k + 5) → ℝ) = euclidNorm := rfl
  rw [hln]
  simp only [green_eq_srwGreenInf, tailKernel_eq_srwTimeTail, heatKernel_eq_srwHeat, sub_zero]
  refine ⟨?_, summable_srwGreenInf_sq k, ?_, ?_, ?_⟩
  · -- the tail bounds
    obtain ⟨C₁, hC₁, h₁⟩ := exists_tsum_srwGreenInf_sq_tail_le k
    obtain ⟨C₂, hC₂, h₂⟩ := exists_srwGreenInf_sup_tail_le k
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun r hr => ?_⟩
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    have e4 : (r : ℝ) ^ (4 - ((k + 5 : ℕ) : ℝ)) = ((r : ℝ) ^ (k + 1))⁻¹ :=
      rpow_eq_inv_pow hrpos (k + 1) (by push_cast; ring)
    have e2 : (r : ℝ) ^ (2 - ((k + 5 : ℕ) : ℝ)) = ((r : ℝ) ^ (k + 3))⁻¹ :=
      rpow_eq_inv_pow hrpos (k + 3) (by push_cast; ring)
    rw [e4, e2]
    obtain ⟨hs, ht⟩ := h₁ r hr
    refine ⟨hs, ht.trans (div_le_max_left_mul_inv (by positivity)), fun z hz => ?_⟩
    exact (h₂ r hr z hz).trans (div_le_max_right_mul_inv (by positivity))
  · -- the time tail of the kernel
    obtain ⟨C₃, hC₃, h₃⟩ := exists_srwTimeTail_le k
    obtain ⟨C₄, hC₄, h₄⟩ := exists_tsum_srwTimeTail_sq_le k
    refine ⟨max C₃ C₄, lt_max_of_lt_left hC₃, fun m hm => ?_⟩
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have e2 : (m : ℝ) ^ ((2 - ((k + 5 : ℕ) : ℝ)) / 2) = (Real.sqrt (m : ℝ) ^ (k + 3))⁻¹ :=
      rpow_eq_inv_sqrt_pow hmpos (k + 3) (by push_cast; ring)
    have e4 : (m : ℝ) ^ ((4 - ((k + 5 : ℕ) : ℝ)) / 2) = (Real.sqrt (m : ℝ) ^ (k + 1))⁻¹ :=
      rpow_eq_inv_sqrt_pow hmpos (k + 1) (by push_cast; ring)
    rw [e2, e4]
    obtain ⟨hs, ht⟩ := h₄ m hm
    refine ⟨fun y => ⟨summable_subtype_ge (summable_srwHeat (by omega) y), ?_⟩, hs,
      ht.trans (div_le_max_right_mul_inv (by positivity))⟩
    exact (h₃ m hm y).trans (div_le_max_left_mul_inv (by positivity))
  · -- the first intersection estimate
    obtain ⟨C, hC, h⟩ := exists_tsum_srwGreenInf_mul_le k
    refine ⟨C, hC, fun x y => ?_⟩
    have hpos : (0 : ℝ) < 1 + euclidNorm (x - y) := by linarith [euclidNorm_nonneg (x - y)]
    have e4 : (1 + euclidNorm (x - y)) ^ (4 - ((k + 5 : ℕ) : ℝ))
        = ((1 + euclidNorm (x - y)) ^ (k + 1))⁻¹ :=
      rpow_eq_inv_pow hpos (k + 1) (by push_cast; ring)
    rw [e4]
    obtain ⟨hs, ht⟩ := h (x - y)
    let f : Site (k + 5) → ℝ := fun w => srwGreenInf (k + 5) w * srwGreenInf (k + 5) (w + (x - y))
    have hfun : (fun z : Site (k + 5) => srwGreenInf (k + 5) (z - x) * srwGreenInf (k + 5) (z - y))
        = f ∘ (Equiv.subRight x) := by
      funext z
      simp only [f, Function.comp_apply, Equiv.subRight_apply, sub_add_sub_cancel]
    have htsum : (∑' z : Site (k + 5), srwGreenInf (k + 5) (z - x) * srwGreenInf (k + 5) (z - y))
        = ∑' w, f w := by
      rw [hfun]
      exact (Equiv.subRight x).tsum_eq f
    rw [htsum, hfun]
    refine ⟨(Equiv.subRight x).summable_iff.mpr hs, ht.trans ?_⟩
    exact div_pow_le_mul_inv_pow hC.le hpos (by linarith [euclidNorm_le_graphNorm (x - y)]) _
  · -- the crossed intersection estimate
    obtain ⟨C, hC, h⟩ := exists_tsum_srwGreenInf_crossed_le k
    have hsd : (1 : ℝ) ≤ Real.sqrt ((k + 5 : ℕ) : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((k + 5 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ k + 5 by omega))
    refine ⟨C * Real.sqrt ((k + 5 : ℕ) : ℝ) ^ (k + 1), by positivity, fun x y => ?_⟩
    have hpos : (0 : ℝ) < 1 + euclidNorm (x - y) := by linarith [euclidNorm_nonneg (x - y)]
    have e4 : (1 + euclidNorm (x - y)) ^ (4 - ((k + 5 : ℕ) : ℝ))
        = ((1 + euclidNorm (x - y)) ^ (k + 1))⁻¹ :=
      rpow_eq_inv_pow hpos (k + 1) (by push_cast; ring)
    rw [e4]
    obtain ⟨hs, ht⟩ := h (y - x)
    let e : Site (k + 5) × Site (k + 5) ≃ Site (k + 5) × Site (k + 5) :=
      (Equiv.subRight x).prodCongr (Equiv.subRight x)
    let F : Site (k + 5) × Site (k + 5) → ℝ := fun p =>
      srwGreenInf (k + 5) p.1 * srwGreenInf (k + 5) (p.2 - p.1) ^ 2
        * srwGreenInf (k + 5) (p.2 - (y - x))
    have hfun : (fun p : Site (k + 5) × Site (k + 5) =>
        srwGreenInf (k + 5) (p.1 - x) * srwGreenInf (k + 5) (p.2 - p.1) ^ 2
          * srwGreenInf (k + 5) (p.2 - y)) = F ∘ e := by
      funext p
      simp only [F, e, Function.comp_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        Equiv.subRight_apply, sub_sub_sub_cancel_right]
    have htsum : (∑' p : Site (k + 5) × Site (k + 5),
        srwGreenInf (k + 5) (p.1 - x) * srwGreenInf (k + 5) (p.2 - p.1) ^ 2
          * srwGreenInf (k + 5) (p.2 - y)) = ∑' p, F p := by
      rw [hfun]
      exact e.tsum_eq F
    rw [htsum, hfun]
    refine ⟨e.summable_iff.mpr hs, ht.trans ?_⟩
    -- `1 + |x - y| ≤ √d (1 + |y - x|_∞)`
    have hsn : supNorm (x - y) = supNorm (y - x) := by
      rw [show x - y = -(y - x) by abel, supNorm_neg]
    have hsup : euclidNorm (x - y)
        ≤ Real.sqrt ((k + 5 : ℕ) : ℝ) * ((supNorm (y - x) : ℕ) : ℝ) := by
      have h1 := euclidNorm_le_sqrt_mul_supNorm (x - y)
      rwa [hsn] at h1
    have hle : 1 + euclidNorm (x - y)
        ≤ Real.sqrt ((k + 5 : ℕ) : ℝ) * (1 + ((supNorm (y - x) : ℕ) : ℝ)) := by
      calc 1 + euclidNorm (x - y)
          ≤ Real.sqrt ((k + 5 : ℕ) : ℝ)
            + Real.sqrt ((k + 5 : ℕ) : ℝ) * ((supNorm (y - x) : ℕ) : ℝ) := by linarith
        _ = Real.sqrt ((k + 5 : ℕ) : ℝ) * (1 + ((supNorm (y - x) : ℕ) : ℝ)) := by ring
    have hspos : (0 : ℝ) < 1 + ((supNorm (y - x) : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((supNorm (y - x) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow : (1 + euclidNorm (x - y)) ^ (k + 1)
        ≤ Real.sqrt ((k + 5 : ℕ) : ℝ) ^ (k + 1)
          * (1 + ((supNorm (y - x) : ℕ) : ℝ)) ^ (k + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hpos.le hle (k + 1)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hspos _) (pow_pos hpos _)]
    calc C * (1 + euclidNorm (x - y)) ^ (k + 1)
        ≤ C * (Real.sqrt ((k + 5 : ℕ) : ℝ) ^ (k + 1)
          * (1 + ((supNorm (y - x) : ℕ) : ℝ)) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hpow hC.le
      _ = C * Real.sqrt ((k + 5 : ℕ) : ℝ) ^ (k + 1)
          * (1 + ((supNorm (y - x) : ℕ) : ℝ)) ^ (k + 1) := by ring
