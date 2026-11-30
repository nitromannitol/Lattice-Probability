import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWFarDefs

/-!
# Boundary hitting estimates in the large-radius and nonpositive-exponent regimes

A probability bound gives the large-radius part of the boundary hitting estimate.
It also proves the literal statement when its exponent is nonpositive.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace QuantumZipper.Thm18Asm.LWFar

/-- A continuous path entering a disk from outside crosses its boundary, including real endpoints. -/
theorem exists_circle_crossing_of_enters_ball {γ : ℝ → ℂ} {x : ℂ} {r t : ℝ}
    (ht : 0 ≤ t) (hγ : ContinuousOn γ (Icc 0 t))
    (hstart : r ≤ ‖γ 0 - x‖) (hend : ‖γ t - x‖ ≤ r) :
    ∃ s ∈ Icc 0 t, ‖γ s - x‖ = r := by
  have hc : ContinuousOn (fun s => ‖γ s - x‖) (Icc 0 t) :=
    (hγ.sub continuousOn_const).norm
  exact intermediate_value_Icc' ht hc ⟨hend, hstart⟩

/-- A path in the closed upper half-plane entering a boundary disk crosses its closed semicircle. -/
theorem exists_closed_semicircle_crossing {γ : ℝ → ℂ} {x r t : ℝ}
    (ht : 0 ≤ t) (hγ : ContinuousOn γ (Icc 0 t)) (hγ0 : γ 0 = 0)
    (him : ∀ s ∈ Icc 0 t, 0 ≤ (γ s).im) (hxr : r ≤ |x|)
    (hend : ‖γ t - (x : ℂ)‖ ≤ r) :
    ∃ s ∈ Icc 0 t, ‖γ s - (x : ℂ)‖ = r ∧ 0 ≤ (γ s).im := by
  have hstart : r ≤ ‖γ 0 - (x : ℂ)‖ := by
    simpa only [hγ0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] using hxr
  obtain ⟨s, hs, heq⟩ := exists_circle_crossing_of_enters_ball ht hγ hstart hend
  exact ⟨s, hs, heq, him s hs⟩

/-- A probability is bounded by the boundary power when the radius ratio is at least one third. -/
theorem measure_le_boundary_power_of_one_third_le
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) {q β : ℝ} (hq : 1 / 3 ≤ q) (hβ : 0 ≤ β) :
    P A ≤ ENNReal.ofReal (3 ^ β * q ^ β) := by
  have hq0 : 0 ≤ q := by linarith
  have hp : (1 : ℝ) ≤ 3 ^ β * q ^ β := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hq0]
    exact Real.one_le_rpow (by linarith) hβ
  calc
    P A ≤ 1 := by simpa using (measure_mono (μ := P) (show A ⊆ Set.univ from subset_univ A))
    _ = ENNReal.ofReal 1 := by norm_num
    _ ≤ ENNReal.ofReal (3 ^ β * q ^ β) := ENNReal.ofReal_le_ofReal hp

/-- The boundary hitting statement is automatic when its exponent is nonpositive. -/
theorem bdryHitStmt_of_exponent_nonpos {κ : ℝ} (hβ : 8 / κ - 1 ≤ 0) : BdryHitStmt κ := by
  refine ⟨1, by norm_num, ?_⟩
  intro Ω _ P _ B _hB x r hr hrx
  have hx : 0 < |x| := by linarith
  have hq0 : 0 < r / |x| := div_pos hr hx
  have hq1 : r / |x| ≤ 1 := by
    apply (div_le_one hx).2
    linarith
  have hp : (1 : ℝ) ≤ (r / |x|) ^ (8 / κ - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 hq1 hβ
  calc
    P {ω | ∃ t : ℝ, 0 ≤ t ∧ ‖sleTrace κ B ω t - x‖ < r} ≤ 1 := by
      simpa using (measure_mono (μ := P) (show {ω | ∃ t : ℝ, 0 ≤ t ∧
        ‖sleTrace κ B ω t - x‖ < r} ⊆ Set.univ from subset_univ _))
    _ = ENNReal.ofReal 1 := by norm_num
    _ ≤ ENNReal.ofReal (1 * (r / |x|) ^ (8 / κ - 1)) := by
      simpa only [one_mul] using ENNReal.ofReal_le_ofReal hp

/-- In particular, the nonpositive-parameter and at-least-eight regimes are automatic. -/
theorem bdryHitStmt_of_nonpos_or_eight_le {κ : ℝ} (hκ : κ ≤ 0 ∨ 8 ≤ κ) : BdryHitStmt κ := by
  apply bdryHitStmt_of_exponent_nonpos
  rcases hκ with hκ | hκ
  · have : 8 / κ ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hκ
    linarith
  · have hκ0 : 0 < κ := by linarith
    have : 8 / κ ≤ 1 := (div_le_one hκ0).2 hκ
    linarith

end QuantumZipper.Thm18Asm.LWFar
