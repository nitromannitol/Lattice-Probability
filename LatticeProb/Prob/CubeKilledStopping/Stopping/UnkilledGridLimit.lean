import Mathlib
import LatticeProb.Prob.CubeKilledStopping.Stopping.BrownianScaling
import LatticeProb.Prob.CubeKilledStopping.Stopping.CubeLocalization
import LatticeProb.Prob.CubeKilledStopping.Stopping.BrownianCubeGeneralLower
import LatticeProb.Prob.CubeKilledStopping.Stopping.WalkBrownianUpper
import LatticeProb.Prob.CubeKilledStopping.Stopping.KilledRewardApproximation
import LatticeProb.Prob.CubeKilledStopping.Stopping.UnkilledStepValue
import LatticeProb.Prob.CubeKilledStopping.Stopping.BrownianContinuousVersion
import LatticeProb.Prob.CubeKilledStopping.Stopping.IndistinguishableStoppingValue

/-!
# Convergence of the unkilled lattice stopping values

Along diverging scales `R n`, rescaled starting sites converging to `a` and horizons `H n`
converging to `T > 0`, the unkilled lattice values
`stoppingSup ⌊R n² H n⌋ (q n) F_n`, at the rescaled reward
`F_n(k, X) = G((⌊R n² H n⌋ - k) / R n², X_k / R n)`, converge to the Brownian value
`sup_{τ ≤ T} E_a[G(T - τ, B_τ)]` for every bounded continuous `G`
(`tendsto_grid_value_of_tendsto_horizon`).

The upper half is `eventually_grid_value_le_brownian_of_tendsto_horizon`.  The lower half
(`eventually_brownian_le_grid_value_of_tendsto_horizon`) is reduced to the cube-killed lower bound
`eventually_killed_grid_value_ge_brownian_cube_of_bounded_reward` in four exact steps:

1. replace the motion by a continuous version, which has the same value;
2. localize it in the cube of half-width `ℓ` about `a`, at a cost below `ε / 2` once `ℓ` is large
   (`Continuum.exists_brownianDiscount_le_brownianDiscountCube_add`);
3. rescale by `ℓ` (`Continuum.brownianDiscountCube_le_scaledMotion`): the cube of half-width `ℓ`
   becomes the unit cube, the horizon `T` becomes `T / ℓ²` and the reward becomes
   `(s, z) ↦ G(ℓ² s, ℓ z)`; at the lattice scale `ℓ R n` and horizon `H n / ℓ²` this reward is,
   step for step, the reward `F_n` at scale `R n`, and the number of steps is the same;
4. drop the killing on the lattice box, which can only raise the value
   (`killedStoppingSup_le_stoppingSup`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace LatticeProb.CubeKilledStopping.Stopping

/-- For a bounded reward the killed lattice value is at most the unkilled one: the killed payoffs
are among the unkilled payoffs, and the latter are bounded. -/
theorem killedStoppingSup_le_stoppingSup {d : ℕ} [NeZero d] (D : Set (Site d)) (N : ℕ)
    (x : Site d) (F : ℕ → (ℕ → Site d) → ℝ) (M : ℝ) (hF : ∀ k X, |F k X| ≤ M) :
    killedStoppingSup D N x F ≤ stoppingSup N x F := by
  rw [killedStoppingSup_eq_sSup]
  unfold stoppingSup
  refine csSup_le_csSup ⟨M, ?_⟩ (killedSet_nonempty D N x F) (killedSet_subset D N x F)
  rintro a ⟨τ, -, -, rfl⟩
  have h := norm_integral_le_of_norm_le_const (μ := walkLaw d x) (f := fun X => F (τ X) X)
    (C := M) (Filter.Eventually.of_forall fun X => by
      simpa only [Real.norm_eq_abs] using hF (τ X) X)
  exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using h)

/-- Uniformly close bounded rewards have close unkilled lattice values; the approximating reward
need not be measurable. -/
theorem abs_gridReward_sub_le_of_uniform {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R) (x : Site d)
    (T M ε : ℝ) (hT : 0 ≤ T) (G H : ℝ → Continuum.Space d → ℝ)
    (hG : ∀ s z, |G s z| ≤ M) (hH : ∀ s z, |H s z| ≤ M)
    (hGH : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z, |G s z - H s z| ≤ ε) :
    |stoppingSup ⌊R ^ 2 * T⌋₊ x (fun k X =>
        G (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2) (Lclt.scaledSite R (X k))) -
      stoppingSup ⌊R ^ 2 * T⌋₊ x (fun k X =>
        H (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2) (Lclt.scaledSite R (X k)))| ≤ ε := by
  simpa only [killedStoppingSup_univ] using
    abs_killedGridReward_sub_le_of_uniform hR Set.univ x T M ε hT G H hG hH hGH

/-- **The Brownian lower bound for unkilled lattice values.**  Along diverging scales, converging
rescaled starts and converging positive horizons, the Brownian value of a bounded continuous
reward is eventually at most the unkilled lattice value plus `ε`. -/
theorem eventually_brownian_le_grid_value_of_tendsto_horizon
    {d : ℕ} [NeZero d] (R : ℕ → ℝ) (q : ℕ → Site d)
    (hRpos : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    (a : Continuum.Space d)
    (hstart : Tendsto (fun n => Lclt.scaledSite (R n) (q n)) atTop (𝓝 a))
    {ΩB : Type*} [MeasurableSpace ΩB] (PB : Measure ΩB) [IsProbabilityMeasure PB]
    (B : ℝ≥0 → ΩB → Continuum.Space d) (hB : Continuum.IsBrownian d a B PB)
    (T : ℝ≥0) (hT : 0 < T) (H : ℕ → ℝ≥0) (hH : Tendsto H atTop (𝓝 T))
    (G : ℝ → Continuum.Space d → ℝ)
    (hGc : Continuous (fun p : ℝ × Continuum.Space d => G p.1 p.2))
    (M : ℝ) (hG : ∀ s z, |G s z| ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Continuum.brownianDiscount B PB (fun s z => -G s z) T ≤
      stoppingSup ⌊R n ^ 2 * (H n : ℝ)⌋₊ (q n) (fun k X =>
        G (((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) - (k : ℝ)) / R n ^ 2)
          (Lclt.scaledSite (R n) (X k))) + ε := by
  obtain ⟨C, hCm, hCc, hBC, hC⟩ := exists_continuous_sandpile_brownian_version hB
  rw [brownianDiscount_eq_of_indistinguishable hB hC hBC T G hGc M hG]
  obtain ⟨ℓ, hℓ, hloc⟩ := Continuum.exists_brownianDiscount_le_brownianDiscountCube_add hC hCm
    hCc T G hGc M hG (ε / 2) (by positivity)
  have hL : (ℓ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hℓ
  have hLpos : (0 : ℝ) < ℓ := lt_of_le_of_ne ℓ.coe_nonneg (Ne.symm hL)
  have hL2 : (ℓ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hℓ2 : 0 < ℓ ^ 2 := pow_pos (pos_iff_ne_zero.2 hℓ) 2
  let G' : ℝ → Continuum.Space d → ℝ := fun s z => G ((ℓ : ℝ) ^ 2 * s) ((ℓ : ℝ) • z)
  have hG'c : Continuous (fun p : ℝ × Continuum.Space d => G' p.1 p.2) := by
    have hf : Continuous (fun p : ℝ × Continuum.Space d => ((ℓ : ℝ) ^ 2 * p.1, (ℓ : ℝ) • p.2)) :=
      by fun_prop
    exact hGc.comp hf
  have hTcoe : ((T / ℓ ^ 2 : ℝ≥0) : ℝ) = (T : ℝ) / (ℓ : ℝ) ^ 2 := by
    rw [NNReal.coe_div, NNReal.coe_pow]
  have hscale : Continuum.brownianDiscountCube C PB (fun s z => -G s z) T ℓ a ≤
      Continuum.brownianDiscountCube (Continuum.scaledMotion ℓ C) PB (fun s z => -G' s z)
        ((T / ℓ ^ 2 : ℝ≥0) : ℝ) 1 ((ℓ : ℝ)⁻¹ • a) := by
    rw [hTcoe]
    exact Continuum.brownianDiscountCube_le_scaledMotion C PB G M hG T T.coe_nonneg hℓ a
  have hstart' : Tendsto (fun n => Lclt.scaledSite ((ℓ : ℝ) * R n) (q n)) atTop
      (𝓝 ((ℓ : ℝ)⁻¹ • a)) := by
    simp only [Lclt.scaledSite_mul]
    exact hstart.const_smul _
  have hlow := eventually_killed_grid_value_ge_brownian_cube_of_bounded_reward
    (fun n => (ℓ : ℝ) * R n) q (fun n => mul_pos hLpos (hRpos n)) (hR.const_mul_atTop hLpos)
    ((ℓ : ℝ)⁻¹ • a) hstart' PB (Continuum.scaledMotion ℓ C) (hC.scaledMotion hℓ)
    (T / ℓ ^ 2) (div_pos hT hℓ2) (fun n => H n / ℓ ^ 2) (hH.div_const _) G' hG'c M
    (fun s z => hG _ _) (ε / 2) (by positivity)
  filter_upwards [hlow] with n hn
  have hfloor : ((ℓ : ℝ) * R n) ^ 2 * ((H n / ℓ ^ 2 : ℝ≥0) : ℝ) = R n ^ 2 * (H n : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_pow]
    calc ((ℓ : ℝ) * R n) ^ 2 * ((H n : ℝ) / (ℓ : ℝ) ^ 2)
        = R n ^ 2 * (H n : ℝ) * ((ℓ : ℝ) ^ 2 / (ℓ : ℝ) ^ 2) := by ring
      _ = R n ^ 2 * (H n : ℝ) := by rw [div_self hL2, mul_one]
  have hreward : ∀ (k : ℕ) (X : ℕ → Site d),
      G' ((((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) / ((ℓ : ℝ) * R n) ^ 2)
          (Lclt.scaledSite ((ℓ : ℝ) * R n) (X k)) =
        G ((((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) / R n ^ 2)
          (Lclt.scaledSite (R n) (X k)) := by
    intro k X
    have htime : (ℓ : ℝ) ^ 2 * ((((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) /
        ((ℓ : ℝ) * R n) ^ 2) = (((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) / R n ^ 2 := by
      calc (ℓ : ℝ) ^ 2 * ((((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) /
            ((ℓ : ℝ) * R n) ^ 2)
          = (((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) / R n ^ 2 *
              ((ℓ : ℝ) ^ 2 / (ℓ : ℝ) ^ 2) := by ring
        _ = (((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) / R n ^ 2 := by
          rw [div_self hL2, mul_one]
    have hspace : (ℓ : ℝ) • Lclt.scaledSite ((ℓ : ℝ) * R n) (X k) =
        Lclt.scaledSite (R n) (X k) := by
      rw [Lclt.scaledSite_mul, smul_smul, mul_inv_cancel₀ hL, one_smul]
    simp only [G']
    rw [htime, hspace]
  have hkilled : killedStoppingSup (supBox (q n) ((ℓ : ℝ) * R n))
      ⌊((ℓ : ℝ) * R n) ^ 2 * ((H n / ℓ ^ 2 : ℝ≥0) : ℝ)⌋₊ (q n) (fun k X =>
        G' ((((⌊((ℓ : ℝ) * R n) ^ 2 * ((H n / ℓ ^ 2 : ℝ≥0) : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) /
            ((ℓ : ℝ) * R n) ^ 2)
          (Lclt.scaledSite ((ℓ : ℝ) * R n) (X k))) =
      killedStoppingSup (supBox (q n) ((ℓ : ℝ) * R n)) ⌊R n ^ 2 * (H n : ℝ)⌋₊ (q n)
        (fun k X => G ((((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) / R n ^ 2)
          (Lclt.scaledSite (R n) (X k))) := by
    rw [hfloor]
    congr 1
    funext k X
    exact hreward k X
  have hku := killedStoppingSup_le_stoppingSup (supBox (q n) ((ℓ : ℝ) * R n))
    ⌊R n ^ 2 * (H n : ℝ)⌋₊ (q n) (fun k X =>
      G ((((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) / R n ^ 2)
        (Lclt.scaledSite (R n) (X k))) M (fun k X => hG _ _)
  have h3 : Continuum.brownianDiscountCube (Continuum.scaledMotion ℓ C) PB
      (fun s z => -G' s z) ((T / ℓ ^ 2 : ℝ≥0) : ℝ) 1 ((ℓ : ℝ)⁻¹ • a) ≤
      killedStoppingSup (supBox (q n) ((ℓ : ℝ) * R n)) ⌊R n ^ 2 * (H n : ℝ)⌋₊ (q n)
        (fun k X => G ((((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) : ℝ) - (k : ℝ)) / R n ^ 2)
          (Lclt.scaledSite (R n) (X k))) + ε / 2 := by
    rw [← hkilled]
    exact hn
  linarith [hloc, hscale, h3, hku]

/-- **Convergence of the unkilled lattice values.**  Along diverging scales, converging rescaled
starts and converging positive horizons, the unkilled lattice values of a bounded continuous
reward converge to the Brownian value. -/
theorem tendsto_grid_value_of_tendsto_horizon
    {d : ℕ} [NeZero d] (R : ℕ → ℝ) (q : ℕ → Site d)
    (hRpos : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    (a : Continuum.Space d)
    (hstart : Tendsto (fun n => Lclt.scaledSite (R n) (q n)) atTop (𝓝 a))
    {ΩB : Type*} [MeasurableSpace ΩB] (PB : Measure ΩB) [IsProbabilityMeasure PB]
    (B : ℝ≥0 → ΩB → Continuum.Space d) (hB : Continuum.IsBrownian d a B PB)
    (T : ℝ≥0) (hT : 0 < T) (H : ℕ → ℝ≥0) (hH : Tendsto H atTop (𝓝 T))
    (G : ℝ → Continuum.Space d → ℝ)
    (hGc : Continuous (fun p : ℝ × Continuum.Space d => G p.1 p.2))
    (M : ℝ) (hG : ∀ s z, |G s z| ≤ M) :
    Tendsto (fun n => stoppingSup ⌊R n ^ 2 * (H n : ℝ)⌋₊ (q n) (fun k X =>
        G (((⌊R n ^ 2 * (H n : ℝ)⌋₊ : ℕ) - (k : ℝ)) / R n ^ 2)
          (Lclt.scaledSite (R n) (X k))))
      atTop (𝓝 (Continuum.brownianDiscount B PB (fun s z => -G s z) T)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_brownian_le_grid_value_of_tendsto_horizon R q hRpos hR a hstart
      PB B hB T hT H hH G hGc M hG _ (half_pos (sub_pos.2 hb))] with n hn
    linarith
  · filter_upwards [eventually_grid_value_le_brownian_of_tendsto_horizon R q hRpos hR a hstart
      PB B hB T H hH G hGc M hG _ (half_pos (sub_pos.2 hb))] with n hn
    linarith

end LatticeProb.CubeKilledStopping.Stopping
