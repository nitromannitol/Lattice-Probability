import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# A dyadic cover of an open semicircle

Each angular layer can be covered by a fixed finite number of balls whose
radii are proportional to their heights. This is the geometric input in the
upper bound of Alberts and Kozdron, arXiv:0707.3163, Theorem 3.2.
-/

open Set Metric

namespace QuantumZipper.Thm18Asm.LWFar

private theorem exists_mem_dyadic_interval {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < u ∧ u ≤ (1 / 2 : ℝ) ^ k := by
  have h : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < u :=
    exists_pow_lt_of_lt_one hu (by norm_num)
  have hpos : 0 < Nat.find h := by
    by_contra! hn
    have hh := Nat.find_spec h
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hh
    exact (not_lt_of_ge hu') hh
  obtain ⟨k, hk⟩ : ∃ k, Nat.find h = k + 1 := ⟨Nat.find h - 1, by omega⟩
  exact ⟨k, hk ▸ Nat.find_spec h,
    le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega))⟩

/-- A single finite set of normalized angles suffices for every dyadic angular layer. -/
theorem exists_semicircle_dyadic_cover (c : ℝ) (hc : 0 < c) :
    ∃ (S : Finset (Icc (1 / 2 : ℝ) 1)),
      ∀ (x r : ℝ), 0 < r →
        ∃ z : ℕ → Bool → S → ℂ,
          (∀ k b v, 0 < (z k b v).im ∧
            (z k b v).im ≤ r * (Real.pi / 2) * (1 / 2 : ℝ) ^ k ∧
            |x| - r ≤ ‖z k b v‖) ∧
          ∀ w : ℂ, ‖w - (x : ℂ)‖ = r → 0 < w.im →
            ∃ k b v, dist w (z k b v) < c * (z k b v).im := by
  classical
  let e := c / (2 * Real.pi)
  have he : 0 < e := div_pos hc (by positivity)
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).elim_finite_subcover
    (fun t : Icc (1 / 2 : ℝ) 1 => ball (t : ℝ) e) (fun _ => isOpen_ball)
    (by
      intro t ht
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self he⟩)
  refine ⟨S, fun x r hr => ?_⟩
  let a (k : ℕ) := (Real.pi / 2) * (1 / 2 : ℝ) ^ k
  have ha0 (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hale (k : ℕ) : a k ≤ Real.pi / 2 :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  let angle (k : ℕ) (v : ℝ) (b : Bool) := if b then Real.pi - a k * v else a k * v
  let z (k : ℕ) (b : Bool) (v : S) := circleMap (x : ℂ) r (angle k v.1.1 b)
  have him (θ : ℝ) : (circleMap (x : ℂ) r θ).im = r * Real.sin θ := by
    simp [circleMap]
  have hsin (k : ℕ) (v : ℝ) (b : Bool) : Real.sin (angle k v b) = Real.sin (a k * v) := by
    cases b <;> simp [angle, Real.sin_pi_sub]
  have hz (k : ℕ) (b : Bool) (v : S) :
      r * a k / Real.pi ≤ (z k b v).im ∧ (z k b v).im ≤ r * a k := by
    have hv := v.1.2
    have hp : 0 ≤ a k * (v.1.1 : ℝ) := mul_nonneg (ha0 k).le (by linarith [hv.1])
    have hv1 : a k * (v.1.1 : ℝ) ≤ a k := mul_le_of_le_one_right (ha0 k).le hv.2
    have hlower := Real.mul_le_sin hp (hv1.trans (hale k))
    have ha : a k / Real.pi ≤ 2 / Real.pi * (a k * (v.1.1 : ℝ)) := by
      calc
        a k / Real.pi = 2 / Real.pi * (a k * (1 / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hv.1 (ha0 k).le) (by positivity)
    change _ ≤ (circleMap (x : ℂ) r (angle k v.1.1 b)).im ∧ _
    rw [him, hsin]
    exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (ha.trans hlower) hr.le,
      mul_le_mul_of_nonneg_left ((Real.sin_le hp).trans hv1) hr.le⟩
  refine ⟨z, fun k b v => ⟨lt_of_lt_of_le (by positivity) (hz k b v).1, ?_, ?_⟩, ?_⟩
  · simpa only [a, mul_assoc] using (hz k b v).2
  · have h : ‖z k b v - (x : ℂ)‖ = r := by
      simp [z, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    have hh := norm_add_le (z k b v) ((x : ℂ) - z k b v)
    have heq : z k b v + ((x : ℂ) - z k b v) = x := by abel
    rw [heq, norm_sub_rev, h, Complex.norm_real, Real.norm_eq_abs] at hh
    linarith
  intro w hw hwim
  have hw' : w ∈ sphere (x : ℂ) |r| := by
    rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos hr]
    exact hw
  rw [← image_circleMap_Ioc] at hw'
  obtain ⟨θ, hθ, rfl⟩ := hw'
  rw [him] at hwim
  have hθ' : θ < Real.pi := by
    by_contra! hn
    have hh : Real.sin θ ≤ 0 := by
      rw [show θ = Real.pi + (θ - Real.pi) by ring, Real.sin_add, Real.sin_pi, Real.cos_pi]
      have h := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hn)
        (by linarith [hθ.2])
      linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le hh)) hwim
  let b : Bool := decide (Real.pi / 2 < θ)
  let t : ℝ := if b then Real.pi - θ else θ
  have ht0 : 0 < t := by
    by_cases hh : Real.pi / 2 < θ <;> simp [t, b, hh, sub_pos.mpr hθ', hθ.1]
  have htle : t ≤ Real.pi / 2 := by
    by_cases hh : Real.pi / 2 < θ
    · simp only [t, b, decide_eq_true_eq.mpr hh, ite_true]
      linarith
    · simpa [t, b, hh] using le_of_not_gt hh
  have hθt : θ = if b then Real.pi - t else t := by
    by_cases hh : Real.pi / 2 < θ <;> simp [t, b, hh]
  let u := t / (Real.pi / 2)
  obtain ⟨k, hk₁, hk₂⟩ := exists_mem_dyadic_interval
    (show 0 < u from div_pos ht0 (by positivity))
    (show u ≤ 1 from (div_le_one (by positivity)).2 htle)
  have htlo : a k / 2 ≤ t := by
    have h := (lt_div_iff₀ (show 0 < Real.pi / 2 by positivity)).1 hk₁
    rw [pow_succ] at h
    dsimp only [a]
    nlinarith
  have hthi : t ≤ a k := by
    have h := (div_le_iff₀ (show 0 < Real.pi / 2 by positivity)).1 hk₂
    simpa [a, mul_comm] using h
  have htu : t / a k ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨(le_div_iff₀ (ha0 k)).2 (by linarith), (div_le_one (ha0 k)).2 hthi⟩
  obtain ⟨v, hv⟩ := mem_iUnion.mp (hS htu)
  obtain ⟨hvS, hv⟩ := mem_iUnion.mp hv
  refine ⟨k, b, ⟨v, hvS⟩, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hv
  have hdiff : |t - a k * (v : ℝ)| < a k * e := by
    have h := mul_lt_mul_of_pos_left hv (ha0 k)
    have hmul : a k * (t / a k) = t := by field_simp [(ha0 k).ne']
    calc
      |t - a k * (v : ℝ)| = a k * |t / a k - (v : ℝ)| := by
        rw [← abs_of_pos (ha0 k), ← abs_mul, abs_of_pos (ha0 k), mul_sub, hmul]
      _ < _ := h
  have hangle : |θ - angle k v.1 b| = |t - a k * (v : ℝ)| := by
    rw [hθt]
    cases b <;> simp [angle, abs_sub_comm, sub_sub_sub_cancel_left]
  have hd := (lipschitzWith_circleMap (x : ℂ) r).dist_le_mul θ (angle k v.1 b)
  rw [Real.dist_eq, hangle, Real.coe_nnabs, abs_of_pos hr] at hd
  refine hd.trans_lt ((mul_lt_mul_of_pos_left hdiff hr).trans_le ?_)
  have hbound := mul_le_mul_of_nonneg_left (hz k b (⟨v, hvS⟩ : S)).1 hc.le
  have hb : r * (a k * e) ≤ c * (r * a k / Real.pi) := by
    have heq : r * (a k * e) = (c * (r * a k / Real.pi)) / 2 := by
      dsimp only [e]
      field_simp [Real.pi_ne_zero]
    rw [heq]
    exact half_le_self (by positivity)
  exact hb.trans hbound

end QuantumZipper.Thm18Asm.LWFar
