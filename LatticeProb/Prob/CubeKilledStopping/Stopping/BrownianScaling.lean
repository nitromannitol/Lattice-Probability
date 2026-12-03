import Mathlib
import LatticeProb.Prob.CubeKilledStopping.Support.ExplKilledValue
import LatticeProb.Prob.CubeKilledStopping.LocalCLT

/-!
# Parabolic scaling of Brownian motion and of the cube-killed value

For `ℓ ≠ 0` the process `t ↦ ℓ⁻¹ B(ℓ² t)` (`scaledMotion ℓ B`) is again a Brownian motion with
generator `Δ/(2d)`, started at `ℓ⁻¹ x` when `B` starts at `x` (`IsBrownian.scaledMotion`): each
coordinate is Mathlib's scaling of a real Brownian motion, `ProbabilityTheory.IsBrownianReal.smul`,
and the coordinates stay independent.  Its natural filtration at time `t` contains the natural
filtration of `B` at time `ℓ² t`, so a natural stopping time `τ` of `B` becomes the natural
stopping time `τ / ℓ²` of the rescaled motion (`IsBrownianStopping.scaledMotion`).

Under this change of time and space the cube of half-width `ℓ` about `u` becomes the cube of
half-width one about `ℓ⁻¹ u`, the horizon `T` becomes `T / ℓ²`, and the reward `G` becomes
`(s, z) ↦ G(ℓ² s, ℓ z)`.  Every payoff of the problem of `B` killed on leaving the cube of
half-width `ℓ` is a payoff of the rescaled problem killed on leaving the unit cube
(`cubeStoppingPayoffs_subset_scaledMotion`), so for a bounded reward the first value is at most
the second (`brownianDiscountCube_le_scaledMotion`).

On the lattice side the same change of scale is `Lclt.scaledSite_mul`: a site read at scale
`c R` is the site read at scale `R`, divided by `c`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LatticeProb.CubeKilledStopping

/-- Reading a lattice site at scale `c R` is reading it at scale `R` and dividing by `c`. -/
theorem Lclt.scaledSite_mul {d : ℕ} (c R : ℝ) (x : Site d) :
    Lclt.scaledSite (c * R) x = c⁻¹ • Lclt.scaledSite R x := by
  ext i
  change ((x i : ℤ) : ℝ) / (c * R) = c⁻¹ * (((x i : ℤ) : ℝ) / R)
  ring

namespace Continuum

variable {Ω : Type*} {d : ℕ}

/-- The parabolic rescaling `t ↦ ℓ⁻¹ B(ℓ² t)` of a process on `ℝ^d`. -/
noncomputable def scaledMotion (ℓ : ℝ≥0) (B : ℝ≥0 → Ω → Space d) : ℝ≥0 → Ω → Space d :=
  fun t ω => (ℓ : ℝ)⁻¹ • B (ℓ ^ 2 * t) ω

/-- `scaledMotion ℓ B` at time `t` is `ℓ⁻¹ B(ℓ² t)`, by definition. -/
theorem scaledMotion_apply (ℓ : ℝ≥0) (B : ℝ≥0 → Ω → Space d) (t : ℝ≥0) (ω : Ω) :
    scaledMotion ℓ B t ω = (ℓ : ℝ)⁻¹ • B (ℓ ^ 2 * t) ω := rfl

private theorem sq_mul_div_sq {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) (s : ℝ≥0) : ℓ ^ 2 * (s / ℓ ^ 2) = s := by
  rw [mul_div_assoc', mul_div_cancel_left₀ s (pow_ne_zero 2 hℓ)]

/-- Undoing the rescaling: `ℓ` times the rescaled process at time `s / ℓ²` is the process at
time `s`. -/
theorem smul_scaledMotion_div {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) (B : ℝ≥0 → Ω → Space d) (s : ℝ≥0)
    (ω : Ω) : (ℓ : ℝ) • scaledMotion ℓ B (s / ℓ ^ 2) ω = B s ω := by
  rw [scaledMotion_apply, smul_smul, mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hℓ), one_smul,
    sq_mul_div_sq hℓ]

/-- **Brownian scaling.**  If `B` is a Brownian motion with generator `Δ/(2d)` started at `x`,
then for `ℓ ≠ 0` the process `t ↦ ℓ⁻¹ B(ℓ² t)` is a Brownian motion with the same generator,
started at `ℓ⁻¹ x`. -/
theorem IsBrownian.scaledMotion [MeasurableSpace Ω] {P : Measure Ω} {x : Space d}
    {B : ℝ≥0 → Ω → Space d} (hB : IsBrownian d x B P) {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) :
    IsBrownian d ((ℓ : ℝ)⁻¹ • x) (Continuum.scaledMotion ℓ B) P where
  start := by
    filter_upwards [hB.start] with ω hω
    rw [scaledMotion_apply, mul_zero, hω]
  coord := by
    intro i
    have hc : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ
    convert (hB.coord i).smul hc using 1
    funext t ω
    simp only [scaledMotion_apply, PiLp.smul_apply, smul_eq_mul, NNReal.coe_pow,
      Real.sqrt_sq ℓ.coe_nonneg]
    ring
  indep := by
    have h := hB.indep.comp
      (fun (_ : Fin d) (f : ℝ≥0 → ℝ) (t : ℝ≥0) => (ℓ : ℝ)⁻¹ * f (ℓ ^ 2 * t))
      (fun _ => by fun_prop)
    convert h using 1
    funext i ω t
    simp only [Function.comp_apply, scaledMotion_apply, PiLp.smul_apply, smul_eq_mul]

/-- Rescaling time by `ℓ²` maps a natural stopping time `τ` of `B` to the natural stopping time
`τ / ℓ²` of the rescaled motion: the natural filtration of the rescaled motion at time `t`
contains that of `B` at time `ℓ² t`. -/
theorem IsBrownianStopping.scaledMotion {B : ℝ≥0 → Ω → Space d} {τ : Ω → ℝ≥0}
    (hτ : IsBrownianStopping B τ) {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) :
    IsBrownianStopping (Continuum.scaledMotion ℓ B) (fun ω => τ ω / ℓ ^ 2) := by
  have hc : 0 < ℓ ^ 2 := pow_pos (pos_iff_ne_zero.2 hℓ) 2
  intro t
  have hle : brownianFiltration B (ℓ ^ 2 * t) ≤
      brownianFiltration (Continuum.scaledMotion ℓ B) t := by
    apply brownianFiltration_le
    intro s hs
    have hst : s / ℓ ^ 2 ≤ t := by
      rw [div_le_iff₀ hc, mul_comm]
      exact hs
    have hm := (measurable_brownianFiltration (Continuum.scaledMotion ℓ B) (s / ℓ ^ 2) t
      hst).const_smul (ℓ : ℝ)
    convert hm using 1
    funext ω
    exact (smul_scaledMotion_div hℓ B s ω).symm
  have hset : {ω | ((τ ω / ℓ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ (t : ℝ≥0∞)} =
      {ω | (τ ω : ℝ≥0∞) ≤ ((ℓ ^ 2 * t : ℝ≥0) : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ENNReal.coe_le_coe]
    rw [div_le_iff₀ hc, mul_comm]
  change MeasurableSet[brownianFiltration (Continuum.scaledMotion ℓ B) t]
    {ω | ((τ ω / ℓ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ (t : ℝ≥0∞)}
  rw [hset]
  exact hle _ (hτ (ℓ ^ 2 * t))

/-- **The cube-killed payoffs under parabolic scaling.**  Every payoff of the problem of `B`
killed on leaving the cube of half-width `ℓ` about `u`, at horizon `T` and reward `G`, is a payoff
of the problem of `t ↦ ℓ⁻¹ B(ℓ² t)` killed on leaving the unit cube about `ℓ⁻¹ u`, at horizon
`T / ℓ²` and reward `(s, z) ↦ G(ℓ² s, ℓ z)`: the stopping time `τ` becomes `τ / ℓ²`. -/
theorem cubeStoppingPayoffs_subset_scaledMotion [MeasurableSpace Ω] (B : ℝ≥0 → Ω → Space d)
    (P : Measure Ω) (G : ℝ → Space d → ℝ) (T : ℝ) {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) (u : Space d) :
    cubeStoppingPayoffs B P (fun s z => -G s z) T ℓ u ⊆
      cubeStoppingPayoffs (Continuum.scaledMotion ℓ B) P
        (fun s z => -G ((ℓ : ℝ) ^ 2 * s) ((ℓ : ℝ) • z)) (T / (ℓ : ℝ) ^ 2) 1
        ((ℓ : ℝ)⁻¹ • u) := by
  have hL : (ℓ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hℓ
  have hLpos : (0 : ℝ) < ℓ := lt_of_le_of_ne ℓ.coe_nonneg (Ne.symm hL)
  have hL2 : (0 : ℝ) < (ℓ : ℝ) ^ 2 := pow_pos hLpos 2
  have hc : 0 < ℓ ^ 2 := pow_pos (pos_iff_ne_zero.2 hℓ) 2
  rintro a ⟨τ, hτ, hτT, hcube, rfl⟩
  refine ⟨fun ω => τ ω / ℓ ^ 2, hτ.scaledMotion hℓ, fun ω => ?_, ?_, ?_⟩
  · change ((τ ω / ℓ ^ 2 : ℝ≥0) : ℝ) ≤ T / (ℓ : ℝ) ^ 2
    rw [NNReal.coe_div, NNReal.coe_pow]
    exact div_le_div_of_nonneg_right (hτT ω) hL2.le
  · filter_upwards [hcube] with ω hω s hs i
    have hs2 : s < τ ω / ℓ ^ 2 := hs
    rw [lt_div_iff₀ hc, mul_comm] at hs2
    have h1 := hω (ℓ ^ 2 * s) hs2 i
    rw [scaledMotion_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
      abs_mul, abs_inv, abs_of_pos hLpos]
    calc (ℓ : ℝ)⁻¹ * |B (ℓ ^ 2 * s) ω i - u i| ≤ (ℓ : ℝ)⁻¹ * ℓ :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hLpos.le)
      _ = 1 := inv_mul_cancel₀ hL
  · congr 1
    funext ω
    have htime : (ℓ : ℝ) ^ 2 * (T / (ℓ : ℝ) ^ 2 - ((τ ω / ℓ ^ 2 : ℝ≥0) : ℝ)) = T - τ ω := by
      rw [NNReal.coe_div, NNReal.coe_pow, ← sub_div, mul_div_assoc',
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hL)]
    simp only [neg_neg]
    rw [htime, smul_scaledMotion_div hℓ B (τ ω) ω]

/-- **The cube-killed value under parabolic scaling.**  For a reward bounded by `M`, the value of
`B` killed on leaving the cube of half-width `ℓ` about `u` is at most the value of
`t ↦ ℓ⁻¹ B(ℓ² t)` killed on leaving the unit cube about `ℓ⁻¹ u`, at horizon `T / ℓ²` and reward
`(s, z) ↦ G(ℓ² s, ℓ z)`. -/
theorem brownianDiscountCube_le_scaledMotion [MeasurableSpace Ω] (B : ℝ≥0 → Ω → Space d)
    (P : Measure Ω) [IsProbabilityMeasure P] (G : ℝ → Space d → ℝ) (M : ℝ)
    (hG : ∀ s z, |G s z| ≤ M) (T : ℝ) (hT : 0 ≤ T) {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) (u : Space d) :
    brownianDiscountCube B P (fun s z => -G s z) T ℓ u ≤
      brownianDiscountCube (Continuum.scaledMotion ℓ B) P
        (fun s z => -G ((ℓ : ℝ) ^ 2 * s) ((ℓ : ℝ) • z)) (T / (ℓ : ℝ) ^ 2) 1
        ((ℓ : ℝ)⁻¹ • u) := by
  rw [brownianDiscountCube_eq_sSup, brownianDiscountCube_eq_sSup]
  refine csSup_le_csSup ⟨M, ?_⟩ (cubeStoppingPayoffs_nonempty B P _ T ℓ hT u)
    (cubeStoppingPayoffs_subset_scaledMotion B P G T hℓ u)
  rintro a ⟨σ, -, -, -, rfl⟩
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun ω => -(-G ((ℓ : ℝ) ^ 2 * (T / (ℓ : ℝ) ^ 2 - σ ω))
      ((ℓ : ℝ) • Continuum.scaledMotion ℓ B (σ ω) ω))) (C := M)
    (Filter.Eventually.of_forall fun ω => by
      simpa only [neg_neg, Real.norm_eq_abs] using hG _ _)
  exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using h)

end Continuum

end LatticeProb.CubeKilledStopping
