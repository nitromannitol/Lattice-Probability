import LatticeProb.Analysis.Schauder.SphereCapMeasure
import LatticeProb.Analysis.HessianAndViscosityEstimates.PoissonBallIntegral

/-!
# Weighted Poisson integrals on the sphere

Distance comparison and integrability for Taylor remainders in a Poisson integral.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- A point in the ball has distance at least `1 - ‖x‖` from the unit sphere. -/
theorem one_sub_norm_le_norm_sub_sphere {x : EuclideanSpace ℝ (Fin d)}
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    1 - ‖x‖ ≤ ‖x - (ζ : EuclideanSpace ℝ (Fin d))‖ := by
  have hζ := mem_sphere_zero_iff_norm.mp ζ.property
  have h := norm_sub_norm_le (ζ : EuclideanSpace ℝ (Fin d)) x
  simpa only [hζ, norm_sub_rev] using h

/-- The closest radial boundary point is at most twice as far from another sphere point. -/
theorem norm_sphere_sub_le_two_mul_norm_sub {x : EuclideanSpace ℝ (Fin d)}
    (η ζ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hη : ‖x - (η : EuclideanSpace ℝ (Fin d))‖ = 1 - ‖x‖) :
    ‖(ζ : EuclideanSpace ℝ (Fin d)) - η‖ ≤
      2 * ‖x - (ζ : EuclideanSpace ℝ (Fin d))‖ := by
  have hδ := one_sub_norm_le_norm_sub_sphere (x := x) ζ
  have ht : ‖(ζ : EuclideanSpace ℝ (Fin d)) - η‖ ≤
      ‖(ζ : EuclideanSpace ℝ (Fin d)) - x‖ + ‖x - (η : EuclideanSpace ℝ (Fin d))‖ := by
    have he : (ζ : EuclideanSpace ℝ (Fin d)) - η = (ζ - x) + (x - η) := by abel
    rw [he]
    exact norm_add_le _ _
  rw [norm_sub_rev (ζ : EuclideanSpace ℝ (Fin d)) x, hη] at ht
  linarith

/-- The weighted Hessian remainder is integrable on the sphere. -/
theorem integrable_poisson_hessianRemainder {σ : ℝ} (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Integrable (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      ‖(ζ : EuclideanSpace ℝ (Fin d)) - η‖ ^ (2 + σ) *
        ‖x - ζ‖ ^ (-(d : ℝ) - 2))
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have h1 : Continuous (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      ‖(ζ : EuclideanSpace ℝ (Fin d)) - η‖ ^ (2 + σ)) := by
    exact (continuous_subtype_val.sub continuous_const).norm.rpow_const
      (fun _ => Or.inr (by linarith))
  have h2 : Continuous (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      ‖x - (ζ : EuclideanSpace ℝ (Fin d))‖ ^ (-(d : ℝ) - 2)) := by
    apply (continuous_const.sub continuous_subtype_val).norm.rpow_const
    intro ζ
    left
    have h := one_sub_norm_le_norm_sub_sphere (x := x) ζ
    exact (lt_of_lt_of_le (by linarith : 0 < 1 - ‖x‖) h).ne'
  exact (h1.mul h2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Pointwise reduction of the weighted remainder to a negative radial power. -/
theorem poisson_hessianRemainder_le_radial {σ : ℝ} (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 1)
    (η ζ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hη : ‖x - (η : EuclideanSpace ℝ (Fin d))‖ = 1 - ‖x‖) :
    ‖(ζ : EuclideanSpace ℝ (Fin d)) - η‖ ^ (2 + σ) * ‖x - ζ‖ ^ (-(d : ℝ) - 2) ≤
      2 ^ (2 + σ) * ‖x - ζ‖ ^ (σ - (d : ℝ)) := by
  let r : ℝ := ‖x - (ζ : EuclideanSpace ℝ (Fin d))‖
  have hr : 0 < r := lt_of_lt_of_le (by linarith : 0 < 1 - ‖x‖)
    (one_sub_norm_le_norm_sub_sphere (x := x) ζ)
  have hc := norm_sphere_sub_le_two_mul_norm_sub η ζ hη
  have hp := Real.rpow_le_rpow (norm_nonneg ((ζ : EuclideanSpace ℝ (Fin d)) - η)) hc
    (show 0 ≤ 2 + σ by linarith)
  have hs := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hr.le (-(d : ℝ) - 2))
  calc
    _ ≤ (2 * r) ^ (2 + σ) * r ^ (-(d : ℝ) - 2) := hs
    _ = 2 ^ (2 + σ) * r ^ (σ - (d : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc, ← Real.rpow_add hr]
      rw [show 2 + σ + (-(d : ℝ) - 2) = σ - (d : ℝ) by ring]

/-- Every radius above `δ` lies between two consecutive dyadic multiples of `δ`. -/
theorem exists_dyadic_radius {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    ∃ k : ℕ, (2 : ℝ) ^ k * δ ≤ t ∧ t < (2 : ℝ) ^ (k + 1) * δ := by
  have hex : ∃ k : ℕ, t < (2 : ℝ) ^ (k + 1) * δ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / δ) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨n, ?_⟩
    have h := (div_lt_iff₀ hδ).mp hn
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    rw [pow_succ]
    nlinarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simpa only [h, pow_zero, one_mul] using ht
  | succ n =>
    have hn := Nat.find_min hex (show n < Nat.find hex by rw [h]; omega)
    exact le_of_not_gt hn

/-- A dyadic negative-power series has an explicit finite geometric sum. -/
theorem tsum_ofReal_mul_dyadic_rpow {K δ β : ℝ} (hK : 0 ≤ K)
    (hδ : 0 < δ) (hβ : β < 0) :
    ∑' k : ℕ, ENNReal.ofReal (K * ((2 : ℝ) ^ k * δ) ^ β) =
      ENNReal.ofReal (K * δ ^ β * (1 - (2 : ℝ) ^ β)⁻¹) := by
  have hq0 : 0 ≤ (2 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  have hq1 : (2 : ℝ) ^ β < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
  have hKδ : 0 ≤ K * δ ^ β := mul_nonneg hK (Real.rpow_nonneg hδ.le _)
  have h (k : ℕ) : ENNReal.ofReal (K * ((2 : ℝ) ^ k * δ) ^ β) =
      ENNReal.ofReal (K * δ ^ β) * ENNReal.ofReal ((2 : ℝ) ^ β) ^ k := by
    have he : ((2 : ℝ) ^ k * δ) ^ β = δ ^ β * ((2 : ℝ) ^ β) ^ k := by
      rw [Real.mul_rpow (by positivity) hδ.le, ← Real.rpow_pow_comm (by norm_num)]
      ring
    rw [he, ← mul_assoc, ENNReal.ofReal_mul hKδ, ENNReal.ofReal_pow hq0]
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ hq0, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq1),
    ← ENNReal.ofReal_mul hKδ]

/-- A cap growth bound controls a negative power above a positive radial scale. -/
theorem lintegral_rpow_le_of_cap_growth {α : Type*} [MeasurableSpace α] [MetricSpace α]
    [BorelSpace α] (μ : Measure α) (η : α) (t : α → ℝ)
    {δ K q : ℝ} {n : ℕ} (hδ : 0 < δ) (hK : 0 ≤ K) (hq : q ≤ 0)
    (hqn : q + (n : ℝ) < 0) (ht : ∀ z, δ ≤ t z)
    (hgeom : ∀ z, dist z η ≤ 2 * t z)
    (hcap : ∀ r : ℝ, 0 < r → μ (ball η r) ≤ ENNReal.ofReal (K * r ^ n)) :
    ∫⁻ z, ENNReal.ofReal (t z ^ q) ∂μ ≤
      ENNReal.ofReal (K * 4 ^ n * δ ^ (q + (n : ℝ)) *
        (1 - (2 : ℝ) ^ (q + (n : ℝ)))⁻¹) := by
  classical
  let T : ℕ → ℝ := fun k => (2 : ℝ) ^ k * δ
  have hT (k : ℕ) : 0 < T k := mul_pos (by positivity) hδ
  let A : ℕ → Set α := fun k => ball η (4 * T k)
  have hpoint (z : α) : ENNReal.ofReal (t z ^ q) ≤
      ∑' k : ℕ, (A k).indicator (fun _ => ENNReal.ofReal (T k ^ q)) z := by
    obtain ⟨k, hklo, hkhi⟩ := exists_dyadic_radius hδ (ht z)
    have hdist : dist z η < 4 * T k := by
      have hh := hgeom z
      dsimp only [T]
      rw [pow_succ] at hkhi
      nlinarith
    have hmem : z ∈ A k := hdist
    calc
      _ ≤ ENNReal.ofReal (T k ^ q) := ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (hT k) hklo hq)
      _ = (A k).indicator (fun _ => ENNReal.ofReal (T k ^ q)) z := by
        symm
        exact indicator_of_mem hmem (fun _ : α => ENNReal.ofReal (T k ^ q))
      _ ≤ _ := ENNReal.le_tsum (f := fun j =>
        (A j).indicator (fun _ => ENNReal.ofReal (T j ^ q)) z) k
  have hcap' (k : ℕ) :
      ENNReal.ofReal (T k ^ q) * μ (A k) ≤
        ENNReal.ofReal ((K * 4 ^ n) * T k ^ (q + (n : ℝ))) := by
    have hc := hcap (4 * T k) (by positivity)
    calc
      _ ≤ ENNReal.ofReal (T k ^ q) * ENNReal.ofReal (K * (4 * T k) ^ n) :=
        mul_le_mul_of_nonneg_left hc zero_le
      _ = ENNReal.ofReal (T k ^ q * (K * (4 * T k) ^ n)) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hT k).le _)]
      _ = _ := by
        congr 1
        calc
          T k ^ q * (K * (4 * T k) ^ n) =
              (K * 4 ^ n) * (T k ^ q * (T k) ^ n) := by rw [mul_pow]; ring
          _ = _ := by rw [← Real.rpow_natCast (T k) n, ← Real.rpow_add (hT k)]
  calc
    _ ≤ ∫⁻ z, ∑' k : ℕ, (A k).indicator (fun _ => ENNReal.ofReal (T k ^ q)) z ∂μ :=
      lintegral_mono hpoint
    _ = ∑' k : ℕ, ENNReal.ofReal (T k ^ q) * μ (A k) := by
      rw [lintegral_tsum fun k => (measurable_const.indicator measurableSet_ball).aemeasurable]
      exact tsum_congr fun k => lintegral_indicator_const measurableSet_ball _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((K * 4 ^ n) * T k ^ (q + (n : ℝ))) :=
      ENNReal.tsum_le_tsum hcap'
    _ = _ := tsum_ofReal_mul_dyadic_rpow (mul_nonneg hK (by positivity)) hδ hqn

/-- The weighted Hessian remainder has the boundary-scale surface integral bound. -/
theorem exists_integral_poisson_hessianRemainder_le {d : ℕ} (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : EuclideanSpace ℝ (Fin d)}, ‖x‖ < 1 →
      ∀ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖x - (η : EuclideanSpace ℝ (Fin d))‖ = 1 - ‖x‖ →
        (∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖(ζ : EuclideanSpace ℝ (Fin d)) - η‖ ^ (2 + σ) *
            ‖x - ζ‖ ^ (-(d : ℝ) - 2) ∂(volume : Measure _).toSphere) ≤
          C * (1 - ‖x‖) ^ (σ - 1) := by
  classical
  let F := EuclideanSpace ℝ (Fin d)
  let μ : Measure (sphere (0 : F) 1) := (volume : Measure F).toSphere
  let K : ℝ := (d : ℝ) * 2 ^ d * (volume : Measure F).real (ball 0 1)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hqn : σ - (d : ℝ) + ((d - 1 : ℕ) : ℝ) = σ - 1 := by
    rw [Nat.cast_sub hd]
    push_cast
    ring
  have hq : σ - (d : ℝ) ≤ 0 := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hqneg : σ - (d : ℝ) + ((d - 1 : ℕ) : ℝ) < 0 := by rw [hqn]; linarith
  let D : ℝ := K * 4 ^ (d - 1) * (1 - (2 : ℝ) ^ (σ - 1))⁻¹
  let C : ℝ := 2 ^ (2 + σ) * D
  have hD : 0 ≤ D := by
    have hh : (2 : ℝ) ^ (σ - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    dsimp [D]
    positivity
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hD
  refine ⟨C, hC, ?_⟩
  intro x hx η hη
  let δ : ℝ := 1 - ‖x‖
  have hδ : 0 < δ := sub_pos.mpr hx
  let t : sphere (0 : F) 1 → ℝ := fun ζ => ‖x - (ζ : F)‖
  have ht : ∀ ζ, δ ≤ t ζ := fun ζ => one_sub_norm_le_norm_sub_sphere ζ
  have hgeom : ∀ ζ, dist ζ η ≤ 2 * t ζ := by
    intro ζ
    simpa only [Subtype.dist_eq, dist_eq_norm, t] using
      norm_sphere_sub_le_two_mul_norm_sub η ζ hη
  have hcap (r : ℝ) (hr : 0 < r) : μ (ball η r) ≤ ENNReal.ofReal (K * r ^ (d - 1)) := by
    have h := toSphere_real_ball_le (volume : Measure F) η hr
    have hreal : μ.real (ball η r) ≤ K * r ^ (d - 1) := by
      simpa only [μ, K, F, finrank_euclideanSpace_fin] using h
    calc
      _ = ENNReal.ofReal (μ.real (ball η r)) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  have hrad := lintegral_rpow_le_of_cap_growth μ η t hδ hK hq hqneg ht hgeom hcap
  have hrad' : ∫⁻ ζ, ENNReal.ofReal (t ζ ^ (σ - (d : ℝ))) ∂μ ≤
      ENNReal.ofReal (D * δ ^ (σ - 1)) := by
    rw [hqn] at hrad
    convert hrad using 1
    congr 1
    dsimp [D]
    ring
  let f : sphere (0 : F) 1 → ℝ := fun ζ =>
    ‖(ζ : F) - η‖ ^ (2 + σ) * ‖x - ζ‖ ^ (-(d : ℝ) - 2)
  have hf : Integrable f μ := integrable_poisson_hessianRemainder hσ hx η
  have hfn : ∀ ζ, 0 ≤ f ζ := fun ζ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hlin : ∫⁻ ζ, ENNReal.ofReal (f ζ) ∂μ ≤ ENNReal.ofReal (C * δ ^ (σ - 1)) := by
    calc
      _ ≤ ∫⁻ ζ, ENNReal.ofReal (2 ^ (2 + σ)) *
          ENNReal.ofReal (t ζ ^ (σ - (d : ℝ))) ∂μ := by
        apply lintegral_mono
        intro ζ
        change ENNReal.ofReal (f ζ) ≤ ENNReal.ofReal (2 ^ (2 + σ)) *
          ENNReal.ofReal (t ζ ^ (σ - (d : ℝ)))
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        exact ENNReal.ofReal_le_ofReal (poisson_hessianRemainder_le_radial hσ hx η ζ hη)
      _ = ENNReal.ofReal (2 ^ (2 + σ)) *
          ∫⁻ ζ, ENNReal.ofReal (t ζ ^ (σ - (d : ℝ))) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ (2 + σ)) * ENNReal.ofReal (D * δ ^ (σ - 1)) :=
        mul_le_mul_of_nonneg_left hrad' zero_le
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        dsimp [C]
        congr 1
        ring
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hfn)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.rpow_nonneg hδ.le _))).mp hlin

end
end LatticeProb.Analysis.Schauder
