import LatticeProb.Analysis.Elliptic.ConvexPatchInterpolation

/-!
# Polynomial constants for lower-order Hölder interpolation

A common interior ball gives a first derivative estimate on each
convex patch. Choosing the derivative and Hölder scales as powers of
the interpolation parameter makes the losses explicit.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set Metric LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}

/-- Lower-order interpolation on all convex patches with a common
inscribed ball and outer radius has a polynomial constant. -/
theorem exists_c0HolderNorm_lower_order_le_polynomial {σ R D : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hR : 0 < R) (hD : 0 ≤ D) :
    ∃ A P : ℝ, 0 < A ∧ 0 < P ∧
      ∀ {S : Set (E d)}, IsOpen S → Convex ℝ S → ∀ {p : E d},
      closedBall p R ⊆ S → (∀ x ∈ S, ‖x - p‖ ≤ D) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {u : E d → ℝ},
      ContDiffOn ℝ 2 u S → c2HolderNorm σ S u < ⊤ →
      c0HolderNorm σ S u ≤ ENNReal.ofReal (A * ε ^ (-P)) * supNorm S u +
          ENNReal.ofReal ε * c2HolderNorm σ S u ∧
      ∀ i, c0HolderNorm σ S (partialDeriv i u) ≤
        ENNReal.ofReal (A * ε ^ (-P)) * supNorm S u + ENNReal.ofReal ε * c2HolderNorm σ S u := by
  let κ : ℝ := 4 * (d + 1)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let ν := σ / (1 - σ)
  have hν : 0 < ν := div_pos hσ (sub_pos.mpr hσ')
  let P := 1 + 2 * ν
  have hP : 0 < P := by dsimp [P]; positivity
  let Q := 1 + 2 * κ ^ ν
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  let J := d * (D / R + 1)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let L := min 1 (R / 2)
  have hL : 0 < L := lt_min zero_lt_one (half_pos hR)
  let τ := L / (4 * Q * (J + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let A := Q * (1 + 2 / τ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, P, hA, hP, ?_⟩
  intro S hS hSc p hball hD' ε hε hε₁ u hu hun
  let δ := ε / κ
  have hδ : 0 < δ := div_pos hε hκ
  let r := δ ^ (1 - σ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hδ _
  have hrp : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  let K := 1 + 2 / r ^ σ
  have hK : 0 < K := by dsimp [K]; positivity
  let h := τ * ε ^ (1 + ν)
  have hh : 0 < h := mul_pos hτ (Real.rpow_pos_of_pos hε _)
  have hden : 1 ≤ 4 * Q * (J + 1) := by
    have h := mul_nonneg (sub_nonneg.mpr hQ) hJ
    nlinarith
  have hhR : h ≤ R / 2 := by
    calc
      _ ≤ τ * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hε.le hε₁ (by positivity)) hτ.le
      _ = τ := mul_one _
      _ ≤ L := div_le_self hL.le hden
      _ ≤ _ := min_le_right _ _
  have hrpow : r ^ (1 - σ) = δ :=
    Real.rpow_inv_rpow hδ.le (sub_ne_zero.mpr hσ'.ne')
  have hKbound : K ≤ Q * ε ^ (-ν) := by
    have hrσ : r ^ σ = ε ^ ν / κ ^ ν := by
      dsimp only [r, δ]
      rw [← Real.rpow_mul hδ.le, show (1 - σ)⁻¹ * σ = ν by dsimp [ν]; ring,
        Real.div_rpow hε.le hκ.le]
    have he : 2 / r ^ σ = 2 * κ ^ ν * ε ^ (-ν) := by
      rw [hrσ, Real.rpow_neg hε.le]
      field_simp [(Real.rpow_pos_of_pos hε ν).ne', (Real.rpow_pos_of_pos hκ ν).ne']
    have h₁ : 1 ≤ ε ^ (-ν) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hε hε₁ (neg_nonpos.mpr hν.le)
    dsimp only [K, Q]
    rw [he, add_mul, one_mul]
    exact add_le_add h₁ le_rfl
  have hcoeff : (d : ℝ) * r ^ (1 - σ) ≤ ε / 4 := by
    rw [hrpow]
    dsimp only [δ, κ]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4 * ((d : ℝ) + 1))).mpr
    nlinarith
  have hmix : ε ^ (-ν) * ε ^ (1 + ν) = ε := by
    rw [← Real.rpow_add hε, show -ν + (1 + ν) = 1 by ring, Real.rpow_one]
  have hKh : K * J * h ≤ ε / 4 := by
    calc
      _ ≤ Q * ε ^ (-ν) * J * h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKbound hJ) hh.le
      _ = (Q * J * τ) * (ε ^ (-ν) * ε ^ (1 + ν)) := by dsimp only [h]; ring
      _ = (Q * J * τ) * ε := by rw [hmix]
      _ ≤ (1 / 4 : ℝ) * ε := by
        apply mul_le_mul_of_nonneg_right _ hε.le
        have hQp : 0 < Q := zero_lt_one.trans_le hQ
        have hQJ : 0 < 4 * Q * (J + 1) := by positivity
        dsimp only [τ]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hQJ).mpr
        have hLip := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (R / 2)) (mul_nonneg hQp.le hJ)
        nlinarith
      _ = _ := by ring
  have hKA : K ≤ A * ε ^ (-P) := by
    refine hKbound.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg hε.le _) (by positivity))
    · dsimp only [A]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ 1 + 2 / τ from le_add_of_nonneg_right (by positivity))
        (show 0 ≤ Q by linarith)
    · exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by dsimp only [P]; linarith)
  have hKdiv : K * (2 / h) ≤ A * ε ^ (-P) := by
    calc
      _ ≤ Q * ε ^ (-ν) * (2 / h) := mul_le_mul_of_nonneg_right hKbound (by positivity)
      _ = (Q * (2 / τ)) * ε ^ (-P) := by
        have he : -P = -ν + -(1 + ν) := by dsimp [P]; ring
        rw [he, Real.rpow_add hε, Real.rpow_neg hε.le (1 + ν)]
        dsimp only [h]
        field_simp [hτ.ne', (Real.rpow_pos_of_pos hε (1 + ν)).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        dsimp only [A]
        nlinarith [mul_nonneg (show 0 ≤ Q by linarith) (show 0 ≤ 2 / τ by positivity)])
        (Real.rpow_nonneg hε.le _)
  let M := (supNorm S u).toReal
  let N := (c2HolderNorm σ S u).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hmfin := supNorm_le_c2HolderNorm.trans_lt hun
  have hbound (g : E d → ℝ) {F : ℝ} (hF : 0 ≤ F)
      (hab : ∀ x ∈ S, |g x| ≤ F)
      (hlip : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ (d * N) * radius (x - y)) :
      c0HolderNorm σ S g ≤ ENNReal.ofReal (K * F + ((d : ℝ) * r ^ (1 - σ)) * N) := by
    have h := add_le_add (supNorm_le_of_abs_bound hab)
      (holderSeminorm_le_of_abs_and_radius_lipschitz hσ hσ' hr hF (by positivity) hab hlip)
    refine h.trans_eq ?_
    rw [← ENNReal.ofReal_add hF (by positivity)]
    congr 1
    dsimp only [K]
    ring
  have hc (g : E d → ℝ) {F : ℝ}
      (hKf : K * F + (d * r ^ (1 - σ)) * N ≤ A * ε ^ (-P) * M + ε * N)
      (hgf : c0HolderNorm σ S g ≤ ENNReal.ofReal (K * F + (d * r ^ (1 - σ)) * N)) :
      c0HolderNorm σ S g ≤ ENNReal.ofReal (A * ε ^ (-P)) * supNorm S u +
        ENNReal.ofReal ε * c2HolderNorm σ S u := by
    refine hgf.trans ((ENNReal.ofReal_le_ofReal hKf).trans_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hε.le]
    dsimp only [M, N]
    rw [ENNReal.ofReal_toReal hmfin.ne, ENNReal.ofReal_toReal hun.ne]
  refine ⟨?_, fun i => ?_⟩
  · apply hc u (F := M)
    · exact add_le_add (mul_le_mul_of_nonneg_right hKA hM)
        (mul_le_mul_of_nonneg_right (hcoeff.trans (by linarith)) hN)
    · exact hbound u hM (fun _ hx => abs_le_supNorm_toReal hmfin hx)
        (fun _ hx _ hy => abs_sub_le_radius_of_coordinate_bound hS hSc (hu.of_le (by norm_num))
          hN (fun j _ hz => abs_partialDeriv_le_c2HolderNorm_toReal hun j hz) hx hy)
  · let F := 2 * M / h + J * h * N
    apply hc (partialDeriv i u) (F := F)
    · calc
        _ = K * (2 / h) * M + (K * J * h + d * r ^ (1 - σ)) * N := by dsimp only [F]; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hKdiv hM)
          (mul_le_mul_of_nonneg_right (by linarith [hKh, hcoeff]) hN)
    · exact hbound _ (by dsimp [F]; positivity)
        (fun _ hx => abs_partialDeriv_le_of_convex_interior_ball hS hSc hR hball hD' hh hhR hu hun i hx)
        (fun x hx y hy => (abs_sub_partialDeriv_le_of_convex hS hSc hu hun i hx hy).trans
          (mul_le_mul_of_nonneg_left (pi_norm_le_radius (x - y)) (by positivity)))

end LatticeProb.Elliptic.HolderExtension
