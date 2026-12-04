import LatticeProb.Prob.CubeKilledStopping.LocalCLT
import LatticeProb.Prob.CubeKilledStopping.VarianceScaleProved
import LatticeProb.Prob.CubeKilledStopping.Support.ContLcltPoint
import LatticeProb.Walk.LocalLimitTheorem.PairedLocalCLT

/-!
# The local central limit theorem in parity form, proved

`LatticeProb.CubeKilledStopping.LocalCLT` states, as a `Prop`, the local central limit theorem in
the parity form of Lawler and Limic, *Random Walk: A Modern Introduction*, Theorem 2.1.3,
Eq. (2.8): `R^d |p_ℓ(x,y) - 2R^{-d} p^{BM}_{ℓ/R²}(R^{-1}x, R^{-1}y)| → 0` uniformly over
`δR² ≤ ℓ ≤ TR²`, `|x - y| ≤ C₀R` and `p_ℓ(x,y) > 0`.  It is proved here from the library's
parity form `LatticeProb.LocalCLT.exists_abs_srwHeat_sub_le`,
`|p_n(z) - 2 ḡ_n(z)| ≤ C n^{-(d+2)/2}` at the sites `z` of the parity of `n`, where
`ḡ_n = LatticeProb.ContinuousTime.ctGauss d n`.

Three identifications do the work.

* The kernel of the statement is the library's: `heatKernel d ℓ x y = srwHeat d ℓ (y - x)`
  (`LatticeProb.CubeKilledStopping.heatKernel_eq_srwHeat`).
* `p_ℓ(x,y) > 0` puts `y - x` in the parity class of `ℓ`, since the kernel vanishes off it
  (`LatticeProb.srwHeat_eq_zero_of_parity`).
* The Brownian kernel at the rescaled time and sites is the Gaussian of the walk:
  `2R^{-d} p^{BM}_{ℓ/R²}(R^{-1}x, R^{-1}y) = 2 ḡ_ℓ(y - x)`
  (`two_div_pow_mul_heatKernelBM_scaledSite`), because `p^{BM}` is the kernel of the generator
  `Δ/(2d)`, whose coordinates have variance `t/d` at time `t`, as do those of `ḡ_t`.

Then `R^d |p_ℓ - 2ḡ_ℓ| ≤ C R^d ℓ^{-(d+2)/2} ≤ C δ^{-(d+2)/2} R^{-2}`, since `ℓ ≥ δR²`, and this is
at most `ε` once `R² ≥ C δ^{-(d+2)/2} / ε`.  The bounds `ℓ ≤ TR²` and `|x - y| ≤ C₀R` are not
needed.
-/

open LatticeProb LatticeProb.ContinuousTime

namespace LatticeProb.CubeKilledStopping.Lclt

/-- `((R²)⁻¹)^{-d/2} = R^d` for `R > 0`. -/
private theorem inv_sq_rpow_neg_half {R : ℝ} (hR : 0 < R) (d : ℕ) :
    ((R ^ 2)⁻¹ : ℝ) ^ (-(d : ℝ) / 2) = R ^ d := by
  have hR2 : (0 : ℝ) ≤ R ^ 2 := by positivity
  rw [Real.inv_rpow hR2, ← Real.rpow_two, ← Real.rpow_mul hR.le,
    show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring, Real.rpow_neg hR.le, inv_inv,
    Real.rpow_natCast]

/-- `(R²)^{-(d+2)/2} = (R^{d+2})⁻¹` for `R > 0`. -/
private theorem sq_rpow_neg_succ_succ_half {R : ℝ} (hR : 0 < R) (d : ℕ) :
    (R ^ 2 : ℝ) ^ (-((d : ℝ) + 2) / 2) = (R ^ (d + 2))⁻¹ := by
  rw [← Real.rpow_two, ← Real.rpow_mul hR.le,
    show (2 : ℝ) * (-((d : ℝ) + 2) / 2) = -(((d + 2 : ℕ) : ℝ)) by push_cast; ring,
    Real.rpow_neg hR.le, Real.rpow_natCast]

/-- The Euclidean distance `latticeDist x y` is the Euclidean norm of `y - x`. -/
theorem latticeDist_eq_euclidNorm {d : ℕ} (x y : Site d) :
    latticeDist x y = euclidNorm (y - x) := by
  unfold latticeDist euclidNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  push_cast
  ring

/-- **The Brownian kernel at the rescaled time and sites is the Gaussian of the walk.**  For
`R > 0`, `ℓ ≥ 1` and `d ≥ 1`,
`2R^{-d} p^{BM}_{ℓ/R²}(R^{-1}x, R^{-1}y) = 2 ḡ_ℓ(y - x)`, where `p^{BM}` is the heat kernel of
the generator `Δ/(2d)` and `ḡ_ℓ = ctGauss d ℓ` is the Gaussian of the local limit theorem. -/
theorem two_div_pow_mul_heatKernelBM_scaledSite {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x y : Site d) :
    2 / R ^ d * Continuum.heatKernelBM d ((ℓ : ℝ) / R ^ 2) (scaledSite R x) (scaledSite R y)
      = 2 * ctGauss d ℓ (y - x) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := hℓpos.ne'
  have hnorm : ‖scaledSite R x - scaledSite R y‖ ^ 2 = euclidNorm (y - x) ^ 2 / R ^ 2 := by
    have h := LatticeProb.CubeKilledStopping.Support.latticeDist_eq_mul_norm hR x y
    rw [latticeDist_eq_euclidNorm] at h
    rw [h, mul_pow, mul_div_right_comm, div_self (pow_ne_zero 2 hR0), one_mul]
  have hbase : 4 * Real.pi * ((ℓ : ℝ) / R ^ 2) / (2 * d)
      = (2 * Real.pi / d) * ((ℓ : ℝ) * (R ^ 2)⁻¹) := by
    field_simp
    ring
  have h2pd : (0 : ℝ) ≤ 2 * Real.pi / d := by positivity
  have hRinv : (0 : ℝ) ≤ (R ^ 2)⁻¹ := by positivity
  have hℓR : (0 : ℝ) ≤ (ℓ : ℝ) * (R ^ 2)⁻¹ := by positivity
  have hpow : (4 * Real.pi * ((ℓ : ℝ) / R ^ 2) / (2 * d)) ^ (-(d : ℝ) / 2)
      = (2 * Real.pi / d) ^ (-(d : ℝ) / 2) * ((ℓ : ℝ) ^ (-((d : ℝ) / 2)) * R ^ d) := by
    rw [hbase, Real.mul_rpow h2pd hℓR, Real.mul_rpow hℓpos.le hRinv,
      inv_sq_rpow_neg_half hR d, neg_div]
  have hexp : -(d : ℝ) * (euclidNorm (y - x) ^ 2 / R ^ 2) / (2 * ((ℓ : ℝ) / R ^ 2))
      = -(d * euclidNorm (y - x) ^ 2 / 2) / ℓ := by
    field_simp
  have halg : ∀ A B E r : ℝ, r ≠ 0 → 2 / r * (A * (B * r) * E) = 2 * (A * (B * E)) := by
    intro A B E r hr
    field_simp
  rw [ctGauss_eq hd hℓpos, Continuum.heatKernelBM, hnorm, hpow, hexp]
  exact halg _ _ _ _ (pow_ne_zero d hR0)

end LatticeProb.CubeKilledStopping.Lclt

/-- **The local central limit theorem in parity form** (Lawler–Limic, Theorem 2.1.3, Eq. (2.8)),
proved: for `d ≥ 1`, `0 < δ < T` and `C₀`,
`R^d |p_ℓ(x,y) - 2R^{-d} p^{BM}_{ℓ/R²}(R^{-1}x, R^{-1}y)| ≤ ε` for all large `R`, uniformly over
`δR² ≤ ℓ ≤ TR²`, `|x - y| ≤ C₀R` and `p_ℓ(x,y) > 0`.  It follows from the library's parity form
`LatticeProb.LocalCLT.exists_abs_srwHeat_sub_le`, whose error `C ℓ^{-(d+2)/2}` is at most
`C δ^{-(d+2)/2} R^{-d-2}` on these triples. -/
theorem LatticeProb.CubeKilledStopping.localCLT : LatticeProb.CubeKilledStopping.LocalCLT := by
  intro d hd δ _T _C₀ hδ _hδT ε hε
  obtain ⟨C, hC, hlclt⟩ := LatticeProb.LocalCLT.exists_abs_srwHeat_sub_le hd
  have hq : -((d : ℝ) + 2) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  set K : ℝ := C * δ ^ (-((d : ℝ) + 2) / 2) with hK
  have hKpos : 0 < K := mul_pos hC (Real.rpow_pos_of_pos hδ _)
  refine ⟨Real.sqrt (K / ε) + 1, by positivity, ?_⟩
  intro R hR ℓ x y hℓlo _hℓhi _hdist hpos
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hR2 : 0 < R ^ 2 := by positivity
  have hℓpos : (0 : ℝ) < ℓ := lt_of_lt_of_le (mul_pos hδ hR2) hℓlo
  have hℓ1 : 1 ≤ ℓ := by
    have : 0 < ℓ := by exact_mod_cast hℓpos
    omega
  rw [Lclt.two_div_pow_mul_heatKernelBM_scaledSite hd hRpos hℓ1 x y]
  rw [heatKernel_eq_srwHeat d ℓ x y] at hpos ⊢
  have hpar : ((graphNorm (y - x) : ℕ) : ZMod 2) = ((ℓ : ℕ) : ZMod 2) := by
    by_contra h
    rw [srwHeat_eq_zero_of_parity h] at hpos
    exact lt_irrefl 0 hpos
  have hb := hlclt ℓ hℓ1 (y - x) hpar
  calc R ^ d * |srwHeat d ℓ (y - x) - 2 * ctGauss d ℓ (y - x)|
      ≤ R ^ d * (C * (ℓ : ℝ) ^ (-((d : ℝ) + 2) / 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ R ^ d * (C * (δ * R ^ 2) ^ (-((d : ℝ) + 2) / 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hδ hR2) hℓlo hq
    _ = K / R ^ 2 := by
        rw [Real.mul_rpow hδ.le hR2.le, Lclt.sq_rpow_neg_succ_succ_half hRpos d, pow_add R d 2,
          hK]
        generalize δ ^ (-((d : ℝ) + 2) / 2) = a
        have hRd : R ^ d ≠ 0 := pow_ne_zero d hRpos.ne'
        have hR20 : R ^ 2 ≠ 0 := hR2.ne'
        field_simp
    _ ≤ ε := by
        have h1 : Real.sqrt (K / ε) < R := by linarith
        have h2 : K / ε < R ^ 2 := (Real.sqrt_lt' hRpos).1 h1
        rw [div_lt_iff₀ hε] at h2
        rw [div_le_iff₀ hR2, mul_comm]
        exact h2.le
