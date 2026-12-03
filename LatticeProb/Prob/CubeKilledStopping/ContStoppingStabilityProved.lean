import Mathlib
import LatticeProb.Prob.CubeKilledStopping.ContStoppingStability
import LatticeProb.Prob.CubeKilledStopping.Stopping.UnkilledGridLimit
import LatticeProb.Prob.CubeKilledStopping.Stopping.CompactUniformReduction
import LatticeProb.Prob.CubeKilledStopping.Stopping.ScaledFloorStart

/-!
# Optimal-stopping value stability on all of `ℝ^d`, proved

This module proves the cited input `LatticeProb.CubeKilledStopping.ContinuumStoppingStability`
(Coquet and Toldo, Theorem 3 and Corollary 4, in the form cited at `sandpile.tex:1900-1907`), as
`LatticeProb.CubeKilledStopping.continuumStoppingStability_holds`, for a realization space of the
Brownian family in every universe.

Write `W_R(T, x)` for the lattice value of the statement at scale `R`, horizon `T` and start `x`,
with the reward `G' R`, and `V(T, x)` for the Brownian value of the limit reward `G`.

1. Along every sequence `R n → ∞`, `(T_n, x_n) → (T, x)` in `[T₀, T₁] × K`, the lattice values
   `W_{R n}(T_n, x_n)` converge to `V(T, x)`.  With the limit reward `G` in place of `G' (R n)`
   this is `Stopping.tendsto_grid_value_of_tendsto_horizon` (whose lower half goes through the
   cube-killed lower bound, Brownian localization in a large cube and parabolic scaling); the
   uniform convergence of the rewards changes the lattice values by at most the uniform distance
   (`Stopping.abs_gridReward_sub_le_of_uniform`).
2. `V` is continuous on `[T₀, T₁] × K`: this follows from 1 by a diagonal choice of scales
   (`Stopping.tendsto_limit_of_tendsto_scale_sequences`).
3. By compactness of `[T₀, T₁] × K`, `W_R - V` tends to zero uniformly
   (`Stopping.exists_large_scale_uniform_of_compact_sequences`).

The proof does not use the cube-killed statement `LatticeProb.CubeKilledStopping.CubeStoppingStability`
itself, whose realization space is bound at `Type`; it uses the sequential bounds of its proof,
which hold in every universe.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

universe u

namespace LatticeProb.CubeKilledStopping

namespace Stopping

/-- **Continuity of a limit from convergence along sequences.**  If `W (R n) (z n)` tends to
`V p` whenever `R n → ∞` and `z n → p` within `J`, then `V (z n)` tends to `V p` whenever
`z n → p` within `J`: choose for each `n` a scale `k n ≥ n` at which `W (k n) (z n)` is within
`1 / (n + 1)` of `V (z n)`, and apply the hypothesis to the diagonal sequence. -/
theorem tendsto_limit_of_tendsto_scale_sequences {X : Type*} [TopologicalSpace X] (J : Set X)
    (W : ℝ → X → ℝ) (V : X → ℝ)
    (h : ∀ (R : ℕ → ℝ) (z : ℕ → X) (p : X), Tendsto R atTop atTop → (∀ n, z n ∈ J) →
      Tendsto z atTop (𝓝 p) → Tendsto (fun n => W (R n) (z n)) atTop (𝓝 (V p)))
    (z : ℕ → X) (p : X) (hz : ∀ n, z n ∈ J) (hzp : Tendsto z atTop (𝓝 p)) :
    Tendsto (fun n => V (z n)) atTop (𝓝 (V p)) := by
  have hpt : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ |W k (z n) - V (z n)| < 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 := h (fun k : ℕ => (k : ℝ)) (fun _ => z n) (z n) tendsto_natCast_atTop_atTop
      (fun _ => hz n) tendsto_const_nhds
    have h2 := (h1.eventually (Metric.ball_mem_nhds (V (z n))
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))).and (eventually_ge_atTop n)
    obtain ⟨k, hk, hkn⟩ := h2.exists
    exact ⟨k, hkn, by simpa only [Metric.mem_ball, Real.dist_eq] using hk⟩
  choose k hkn hk using hpt
  have hR : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hkn tendsto_id)
  have hW := h (fun n => (k n : ℝ)) z p hR hz hzp
  have herr : Tendsto (fun n => V (z n) - W (k n) (z n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hk n).le
  have h3 := hW.add herr
  rw [add_zero] at h3
  exact h3.congr fun n => add_sub_cancel _ _

end Stopping

/-- **Stability of optimal-stopping values under uniform convergence of bounded rewards,
together with the invariance principle for the stopped walk** (Coquet-Toldo, Theorem 3 and
Corollary 4; `sandpile.tex:1900-1907`): for every Brownian family on a probability space of any
universe, every compact set of starts, every interval of positive horizons and every family of
bounded rewards converging uniformly to a bounded continuous reward, the lattice values converge
to the Brownian value uniformly in the start and the horizon. -/
theorem continuumStoppingStability_holds : ContinuumStoppingStability.{u} := by
  intro d hd ΩB _ PB _ B hB T₀ T₁ hT₀ hT K hK G hGc G' M hG hG' happrox ε hε
  have : NeZero d := ⟨by omega⟩
  let V : ℝ × Continuum.Space d → ℝ := fun p =>
    Continuum.brownianDiscount (B p.2) PB (fun s y => -G s y) p.1
  let W : ℝ → ℝ × Continuum.Space d → ℝ := fun R p =>
    stoppingSup ⌊R ^ 2 * p.1⌋₊ (fun i => ⌊R * p.2 i⌋) (fun k X =>
      G' R (((⌊R ^ 2 * p.1⌋₊ : ℕ) - (k : ℝ)) / R ^ 2) (Lclt.scaledSite R (X k)))
  let J : Set (ℝ × Continuum.Space d) := Set.Icc T₀ T₁ ×ˢ K
  have hJ : IsCompact J := isCompact_Icc.prod hK
  have hWlim : ∀ (R : ℕ → ℝ) (z : ℕ → ℝ × Continuum.Space d) (p : ℝ × Continuum.Space d),
      Tendsto R atTop atTop → (∀ n, z n ∈ J) → Tendsto z atTop (𝓝 p) →
      Tendsto (fun n => W (R n) (z n)) atTop (𝓝 (V p)) := by
    intro R z p hR hz hzp
    have hp : p ∈ J := hJ.isClosed.mem_of_tendsto hzp (Eventually.of_forall hz)
    have hpT : 0 < p.1 := hT₀.trans_le hp.1.1
    have hz0 : ∀ n, 0 ≤ (z n).1 := fun n => hT₀.le.trans (hz n).1.1
    let R' : ℕ → ℝ := fun n => max (R n) 1
    have hR' : Tendsto R' atTop atTop := tendsto_atTop_mono (fun n => le_max_left (R n) 1) hR
    have hRpos : ∀ n, 0 < R' n := fun n => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hzT : Tendsto (fun n => (z n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hzp
    have hzx : Tendsto (fun n => (z n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hzp
    have hstart := Stopping.tendsto_scaled_floor_start R' hR' (fun n => (z n).2) p.2 hzx
    have hH : Tendsto (fun n => Real.toNNReal (z n).1) atTop (𝓝 (Real.toNNReal p.1)) :=
      (continuous_real_toNNReal.tendsto _).comp hzT
    have hlim := Stopping.tendsto_grid_value_of_tendsto_horizon R'
      (fun n i => ⌊R' n * (z n).2 i⌋) hRpos hR' p.2 hstart PB (B p.2) (hB p.2)
      (Real.toNNReal p.1) (Real.toNNReal_pos.2 hpT) (fun n => Real.toNNReal (z n).1) hH
      G hGc M hG
    have hHc : ∀ n, ((Real.toNNReal (z n).1 : ℝ≥0) : ℝ) = (z n).1 :=
      fun n => Real.coe_toNNReal _ (hz0 n)
    simp only [hHc, Real.coe_toNNReal _ hpT.le] at hlim
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro η hη
    obtain ⟨N₁, hN₁⟩ := hlim (η / 2) (half_pos hη)
    obtain ⟨R₁, -, hR₁⟩ := happrox (η / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
      ((hR.eventually_ge_atTop 1).and (hR.eventually_ge_atTop R₁))
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_of_max_le_left hn)
    obtain ⟨hR1, hRR₁⟩ := hN₂ n (le_of_max_le_right hn)
    have hsame : R' n = R n := max_eq_left hR1
    rw [hsame, Real.dist_eq] at h1
    have h2 := Stopping.abs_gridReward_sub_le_of_uniform (lt_of_lt_of_le zero_lt_one hR1)
      (fun i => ⌊R n * (z n).2 i⌋) (z n).1 M (η / 4) (hz0 n) (G' (R n)) G (hG' (R n)) hG
      (fun s hs y => hR₁ (R n) hRR₁ s ⟨hs.1, hs.2.trans (hz n).1.2⟩ y)
    have h1' := abs_lt.1 h1
    have h2' := abs_le.1 h2
    simp only [W, V, Real.dist_eq]
    rw [abs_lt]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  have hVlim : ∀ (z : ℕ → ℝ × Continuum.Space d) (p : ℝ × Continuum.Space d),
      (∀ n, z n ∈ J) → Tendsto z atTop (𝓝 p) → Tendsto (fun n => V (z n)) atTop (𝓝 (V p)) :=
    fun z p hz hzp => Stopping.tendsto_limit_of_tendsto_scale_sequences J W V hWlim z p hz hzp
  obtain ⟨R₀, hR₀, h⟩ := Stopping.exists_large_scale_uniform_of_compact_sequences J hJ
    (fun R p => W R p - V p) (fun R z p hR hz hzp => by
      simpa only [sub_self] using (hWlim R z p hR hz hzp).sub (hVlim z p hz hzp)) ε hε
  exact ⟨R₀, hR₀, fun R hR T hTm x hx => h R hR (T, x) ⟨hTm, hx⟩⟩

end LatticeProb.CubeKilledStopping
