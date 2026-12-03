import Mathlib
import LatticeProb.Prob.CubeKilledStopping.Support.ExplKilledValue
import LatticeProb.Prob.CubeKilledStopping.Support.StopMeasurable

/-!
# Localization of the Brownian value in a large cube

For a Brownian motion `B` started at `x` with continuous paths and measurable coordinates, and a
bounded continuous reward `|G| ≤ M`, the unkilled discount exceeds the discount killed on leaving
the cube of half-width `A` about `x` by at most `2M` times the probability that `B` reaches
distance `A` from `x` before the horizon (`brownianDiscount_le_brownianDiscountCube_add`).

The proof caps an admissible stopping time `τ ≤ T` at the exit time of the closed Euclidean ball
of radius `A` about `x`, stopped at `T`.  The capped time is a natural stopping time which has not
left the ball, hence not the cube, strictly before it stops
(`min_ballExitTime_mem_ballStoppingPayoffs`, `ballStoppingPayoffs_subset_cube`).  Off the event
`{∃ s ≤ T, A ≤ ‖B_s - x‖}` the exit time exceeds `T`, so the cap changes nothing; on that event the
two payoffs differ by at most `2M`.

The exit probability tends to zero as `A → ∞` at a fixed horizon, since a continuous path is
bounded on `[0, T]` (`tendsto_measureReal_exists_le_le_norm`), so the cube-killed value approaches
the unkilled value (`exists_brownianDiscount_le_brownianDiscountCube_add`).  No rate is needed,
and the argument works on a realization space of any universe.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace LatticeProb.CubeKilledStopping.Continuum

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- **Localization of the Brownian value in a cube.**  For a Brownian motion with continuous paths
and measurable coordinates, started at `x`, and a continuous reward bounded by `M`,
`𝒟(T) ≤ 𝒟_□(T, A) + 2M·P(∃ s ≤ T, ‖B_s - x‖ ≥ A)`, where `𝒟_□(T, A)` is the value killed on
leaving the cube of half-width `A` about `x`. -/
theorem brownianDiscount_le_brownianDiscountCube_add {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Space d} {B : ℝ≥0 → Ω → Space d} (hB : IsBrownian d x B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0)
    (G : ℝ → Space d → ℝ) (hGc : Continuous fun p : ℝ × Space d => G p.1 p.2)
    (M : ℝ) (hG : ∀ s z, |G s z| ≤ M) (A : ℝ) :
    brownianDiscount B P (fun s z => -G s z) T ≤
      brownianDiscountCube B P (fun s z => -G s z) T A x +
        2 * M * P.real {ω | ∃ s ≤ T, A ≤ ‖B s ω - x‖} := by
  have hEm : MeasurableSet {ω | ∃ s ≤ T, A ≤ ‖B s ω - x‖} :=
    LatticeProb.measurableSet_exists_le_le_norm B hm hc x A T
  have hhm : Measurable fun q : ℝ × Space d => -G q.1 q.2 := hGc.measurable.neg
  have hbdd : BddAbove (cubeStoppingPayoffs B P (fun s z => -G s z) T A x) := by
    refine ⟨M, ?_⟩
    rintro a ⟨σ, -, -, -, rfl⟩
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => -(-G ((T : ℝ) - σ ω) (B (σ ω) ω))) (C := M)
      (Filter.Eventually.of_forall fun ω => by
        simpa only [neg_neg, Real.norm_eq_abs] using hG _ _)
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using h)
  have hne : (stoppingPayoffs B P (fun s z => -G s z) T).Nonempty :=
    ⟨_, fun _ => 0, isBrownianStopping_const B 0, fun ω => by simp, rfl⟩
  rw [brownianDiscount_eq_sSup]
  refine csSup_le hne ?_
  rintro v ⟨τ, hτ, hτT, rfl⟩
  have hσ : IsBrownianStopping B fun ω => min (τ ω) (ballExitTime B x A T ω) :=
    isBrownianStopping_min hτ (isBrownianStopping_exitTimeTrunc hc x A (T : ℝ).toNNReal)
  have hle : (∫ ω, -(fun s z => -G s z) ((T : ℝ) -
        ((min (τ ω) (ballExitTime B x A T ω) : ℝ≥0) : ℝ))
        (B (min (τ ω) (ballExitTime B x A T ω)) ω) ∂P) ≤
      brownianDiscountCube B P (fun s z => -G s z) T A x :=
    le_csSup hbdd (ballStoppingPayoffs_subset_cube B P _ T A A le_rfl x
      (min_ballExitTime_mem_ballStoppingPayoffs B P (fun s z => -G s z) T A x hc τ hτ hτT))
  have hfi : Integrable (fun ω => -(fun s z => -G s z) ((T : ℝ) - τ ω) (B (τ ω) ω)) P :=
    integrable_brownian_payoff hB hτ (fun s z => -G s z) hhm T M
      (Filter.Eventually.of_forall fun ω => by simpa only [abs_neg] using hG _ _)
  have hgi : Integrable (fun ω => -(fun s z => -G s z) ((T : ℝ) -
        ((min (τ ω) (ballExitTime B x A T ω) : ℝ≥0) : ℝ))
        (B (min (τ ω) (ballExitTime B x A T ω)) ω)) P :=
    integrable_brownian_payoff hB hσ (fun s z => -G s z) hhm T M
      (Filter.Eventually.of_forall fun ω => by simpa only [abs_neg] using hG _ _)
  have hpt : ∀ ω, -(fun s z => -G s z) ((T : ℝ) - τ ω) (B (τ ω) ω) -
      -(fun s z => -G s z) ((T : ℝ) - ((min (τ ω) (ballExitTime B x A T ω) : ℝ≥0) : ℝ))
        (B (min (τ ω) (ballExitTime B x A T ω)) ω) ≤
      {ω | ∃ s ≤ T, A ≤ ‖B s ω - x‖}.indicator (fun _ => 2 * M) ω := by
    classical
    intro ω
    by_cases hω : ω ∈ {ω | ∃ s ≤ T, A ≤ ‖B s ω - x‖}
    · rw [Set.indicator_apply, ite_eq_left hω]
      have h1 := abs_le.1 (hG ((T : ℝ) - τ ω) (B (τ ω) ω))
      have h2 := abs_le.1 (hG ((T : ℝ) - ((min (τ ω) (ballExitTime B x A T ω) : ℝ≥0) : ℝ))
        (B (min (τ ω) (ballExitTime B x A T ω)) ω))
      simp only [neg_neg]
      linarith [h1.1, h1.2, h2.1, h2.2]
    · have hnot : ¬ LatticeProb.exitTime B x A ω ≤ (T : ℝ≥0∞) :=
        fun h => hω ((LatticeProb.exitTime_le_iff hc x A ω T).1 h)
      have htrunc : ballExitTime B x A T ω = T := by
        have h1 := LatticeProb.coe_exitTimeTrunc B x A (T : ℝ).toNNReal ω
        rw [Real.toNNReal_coe, inf_eq_right.2 (not_le.1 hnot).le] at h1
        change LatticeProb.exitTimeTrunc B x A (T : ℝ).toNNReal ω = T
        rw [Real.toNNReal_coe]
        exact ENNReal.coe_injective h1
      have hmin : min (τ ω) (ballExitTime B x A T ω) = τ ω := by
        rw [htrunc]
        exact min_eq_left (NNReal.coe_le_coe.1 (hτT ω))
      rw [hmin, sub_self, Set.indicator_apply, ite_eq_right hω]
  have hint : ∫ ω, (-(fun s z => -G s z) ((T : ℝ) - τ ω) (B (τ ω) ω) -
      -(fun s z => -G s z) ((T : ℝ) - ((min (τ ω) (ballExitTime B x A T ω) : ℝ≥0) : ℝ))
        (B (min (τ ω) (ballExitTime B x A T ω)) ω)) ∂P ≤
      ∫ ω, {ω | ∃ s ≤ T, A ≤ ‖B s ω - x‖}.indicator (fun _ => 2 * M) ω ∂P :=
    integral_mono (hfi.sub hgi) ((integrable_const (2 * M)).indicator hEm) hpt
  rw [integral_sub hfi hgi, integral_indicator_const _ hEm, smul_eq_mul] at hint
  linarith

/-- At a fixed horizon, the probability that a process with continuous paths and measurable
coordinates reaches distance `n` from `x` before `T` tends to zero as `n → ∞`. -/
theorem tendsto_measureReal_exists_le_le_norm (P : Measure Ω) [IsFiniteMeasure P]
    {B : ℝ≥0 → Ω → Space d} (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)
    (x : Space d) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => P.real {ω | ∃ s ≤ T, (n : ℝ) ≤ ‖B s ω - x‖}) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | ∃ s ≤ T, (n : ℝ) ≤ ‖B s ω - x‖} := fun n =>
    LatticeProb.measurableSet_exists_le_le_norm B hm hc x n T
  have hanti : Antitone fun n : ℕ => {ω | ∃ s ≤ T, (n : ℝ) ≤ ‖B s ω - x‖} := by
    intro m n hmn ω hω
    obtain ⟨s, hs, h⟩ := hω
    exact ⟨s, hs, le_trans (Nat.cast_le.2 hmn) h⟩
  have hempty : (⋂ n : ℕ, {ω | ∃ s ≤ T, (n : ℝ) ≤ ‖B s ω - x‖}) = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hω
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image
      (((hc ω).sub continuous_const).norm.continuousOn)
    obtain ⟨n, hn⟩ := exists_nat_gt C
    obtain ⟨s, hs, h⟩ := Set.mem_iInter.1 hω n
    have hsC : ‖B s ω - x‖ ≤ C := hC ⟨s, ⟨zero_le, hs⟩, rfl⟩
    linarith
  have h := tendsto_measure_iInter_atTop (μ := P) (fun n => (hmeas n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top P _⟩
  rw [hempty, measure_empty] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, measureReal_def] using h2

/-- **The cube-killed value approaches the unkilled value.**  For a Brownian motion with
continuous paths and measurable coordinates and a bounded continuous reward, at a fixed horizon,
every accuracy `ε > 0` is reached by the value killed on leaving a large enough cube. -/
theorem exists_brownianDiscount_le_brownianDiscountCube_add {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Space d} {B : ℝ≥0 → Ω → Space d} (hB : IsBrownian d x B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0)
    (G : ℝ → Space d → ℝ) (hGc : Continuous fun p : ℝ × Space d => G p.1 p.2)
    (M : ℝ) (hG : ∀ s z, |G s z| ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ ℓ : ℝ≥0, ℓ ≠ 0 ∧ brownianDiscount B P (fun s z => -G s z) T ≤
      brownianDiscountCube B P (fun s z => -G s z) T ℓ x + ε := by
  have htail := (tendsto_measureReal_exists_le_le_norm P hm hc x T).const_mul (2 * M)
  rw [mul_zero] at htail
  obtain ⟨n, hn, hn1⟩ :=
    ((htail.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  refine ⟨n, Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn1), ?_⟩
  have h := brownianDiscount_le_brownianDiscountCube_add hB hm hc T G hGc M hG n
  rw [NNReal.coe_natCast]
  linarith

end LatticeProb.CubeKilledStopping.Continuum
