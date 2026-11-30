import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWSemicircleCover
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Semicircle hitting from interior ball estimates

A ball of radius proportional to its height has hitting probability of order
`(height / norm) ^ β`. A fixed number of balls at each dyadic height gives the
same bound for the whole open semicircle. The geometric sum applies for
every positive exponent.
-/

open Set Metric MeasureTheory
open scoped ENNReal

namespace QuantumZipper.Thm18Asm.LWFar

/-- An interior ball hitting estimate bounds the probability of hitting an
open semicircle, with a constant depending only on the ball estimate. -/
theorem exists_measure_trace_hits_open_semicircle_le {c β A : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (η : Ω → ℝ → ℂ),
        (∀ z : ℂ, 0 < z.im →
          P {ω | ∃ t : ℝ, 0 ≤ t ∧ dist (η ω t) z < c * z.im} ≤
            ENNReal.ofReal (A * (z.im / ‖z‖) ^ β)) →
        ∀ (x r : ℝ), 0 < r → 2 * r ≤ |x| →
          P {ω | ∃ t : ℝ, 0 ≤ t ∧ ‖η ω t - (x : ℂ)‖ = r ∧ 0 < (η ω t).im} ≤
            ENNReal.ofReal (C * (r / |x|) ^ β) := by
  classical
  obtain ⟨S, hS⟩ := exists_semicircle_dyadic_cover c hc
  let N : ℝ := Fintype.card (Bool × S)
  let q := (1 / 2 : ℝ) ^ β
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  let C := N * A * Real.pi ^ β * (1 - q)⁻¹
  have hN : 0 ≤ N := by positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω _ P η hball x r hr hrx
  obtain ⟨z, hz, hcover⟩ := hS x r hr
  let E (k : ℕ) (j : Bool × S) :=
    {ω | ∃ t : ℝ, 0 ≤ t ∧ dist (η ω t) (z k j.1 j.2) < c * (z k j.1 j.2).im}
  let H := {ω | ∃ t : ℝ, 0 ≤ t ∧ ‖η ω t - (x : ℂ)‖ = r ∧ 0 < (η ω t).im}
  have hsubset : H ⊆ ⋃ k : ℕ, ⋃ j : Bool × S, E k j := by
    rintro ω ⟨t, ht, heq, him⟩
    obtain ⟨k, b, v, hdist⟩ := hcover (η ω t) heq him
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨(b, v), t, ht, hdist⟩⟩
  let B := A * Real.pi ^ β * (r / |x|) ^ β
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbdd (k : ℕ) (j : Bool × S) :
      P (E k j) ≤ ENNReal.ofReal (B * q ^ k) := by
    obtain ⟨hi, hupper, hlower⟩ := hz k j.1 j.2
    have hx : 0 < |x| := by linarith
    have hdenom : |x| / 2 ≤ ‖z k j.1 j.2‖ := by linarith
    have hratio : (z k j.1 j.2).im / ‖z k j.1 j.2‖ ≤
        Real.pi * (r / |x|) * (1 / 2 : ℝ) ^ k := by
      calc
        _ ≤ (r * (Real.pi / 2) * (1 / 2 : ℝ) ^ k) / (|x| / 2) :=
          (div_le_div_of_nonneg_right hupper (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom)
        _ = _ := by field_simp [hx.ne']
    refine (hball _ hi).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ A * (Real.pi * (r / |x|) * (1 / 2 : ℝ) ^ k) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio hβ.le) hA
      _ = B * q ^ k := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow Real.pi_pos.le (by positivity),
          ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
          mul_comm (k : ℝ) β, Real.rpow_mul_natCast (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        simp only [B, q, mul_assoc]
  have hk (k : ℕ) : P (⋃ j : Bool × S, E k j) ≤ ENNReal.ofReal (N * B * q ^ k) := by
    calc
      _ ≤ ∑' j : Bool × S, P (E k j) := measure_iUnion_le _
      _ ≤ ∑' _j : Bool × S, ENNReal.ofReal (B * q ^ k) := ENNReal.tsum_le_tsum (hbdd k)
      _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_assoc N B, ENNReal.ofReal_mul hN]
        simp [N]
  have hgeom : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
  calc
    P H ≤ P (⋃ k : ℕ, ⋃ j : Bool × S, E k j) := measure_mono hsubset
    _ ≤ ∑' k : ℕ, P (⋃ j : Bool × S, E k j) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (N * B * q ^ k) := ENNReal.tsum_le_tsum hk
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hgeom.mul_left (N * B)),
        hgeom.tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
      congr 1
      dsimp [B, C]
      ring

end QuantumZipper.Thm18Asm.LWFar
