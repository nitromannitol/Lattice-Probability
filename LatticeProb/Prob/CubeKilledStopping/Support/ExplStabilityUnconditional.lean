import Mathlib
import LatticeProb.Prob.CubeKilledStopping.Support.ExplStability
import LatticeProb.Prob.CubeKilledStopping.ContStoppingStabilityProved

/-!
# The stability gap, unconditionally

The three lemmas of `LatticeProb.Prob.CubeKilledStopping.Support.ExplStability` that take the cited
input `LatticeProb.CubeKilledStopping.ContinuumStoppingStability` as a hypothesis, with that
hypothesis discharged by `LatticeProb.CubeKilledStopping.continuumStoppingStability_holds`.  The
statements are otherwise those of `stability_uniform_of_finite`, `stability_gap_of_near_finite`
and `stability_gap_of_close`, at the same universe of the realization space.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

universe u

namespace LatticeProb.CubeKilledStopping

/-- **One threshold serves a finite family of rewards**, without the cited stability input:
`stability_uniform_of_finite` with `continuumStoppingStability_holds`. -/
theorem stability_uniform_of_finite_unconditional
    (d : ℕ) (hd : 1 ≤ d)
    (ΩB : Type u) [MeasurableSpace ΩB] (PB : Measure ΩB) [IsProbabilityMeasure PB]
    (B : LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ≥0 → ΩB → LatticeProb.CubeKilledStopping.Continuum.Space d)
    (hB : ∀ y : LatticeProb.CubeKilledStopping.Continuum.Space d, LatticeProb.CubeKilledStopping.Continuum.IsBrownian d y (B y) PB)
    (T₀ T₁ : ℝ) (hT₀ : 0 < T₀) (hT : T₀ ≤ T₁)
    (K : Set (LatticeProb.CubeKilledStopping.Continuum.Space d)) (hK : IsCompact K)
    (N : ℕ) (G : Fin N → ℝ → LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ)
    (hGc : ∀ i, Continuous (fun p : ℝ × LatticeProb.CubeKilledStopping.Continuum.Space d => G i p.1 p.2))
    (M : ℝ) (hGM : ∀ (i : Fin N) (s : ℝ) (y : LatticeProb.CubeKilledStopping.Continuum.Space d), |G i s y| ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ i : Fin N,
      ∀ T ∈ Set.Icc T₀ T₁, ∀ x ∈ K,
        |LatticeProb.CubeKilledStopping.stoppingSup ⌊R ^ 2 * T⌋₊ (fun j => ⌊R * x j⌋)
              (fun (k : ℕ) (X : ℕ → LatticeProb.CubeKilledStopping.Site d) =>
                G i (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2)
                  (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X k))) -
            LatticeProb.CubeKilledStopping.Continuum.brownianDiscount (B x) PB (fun s y => -G i s y) T| ≤ ε :=
  stability_uniform_of_finite continuumStoppingStability_holds d hd ΩB PB B hB T₀ T₁ hT₀ hT K hK
    N G hGc M hGM ε hε

/-- **The stability gap at a reward near a finite family**, without the cited stability input:
`stability_gap_of_near_finite` with `continuumStoppingStability_holds`. -/
theorem stability_gap_of_near_finite_unconditional
    (d : ℕ) (hd : 1 ≤ d)
    (ΩB : Type u) [MeasurableSpace ΩB] (PB : Measure ΩB) [IsProbabilityMeasure PB]
    (B : LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ≥0 → ΩB → LatticeProb.CubeKilledStopping.Continuum.Space d)
    (hB : ∀ y : LatticeProb.CubeKilledStopping.Continuum.Space d, LatticeProb.CubeKilledStopping.Continuum.IsBrownian d y (B y) PB)
    (T₀ T₁ : ℝ) (hT₀ : 0 < T₀) (hT : T₀ ≤ T₁)
    (K : Set (LatticeProb.CubeKilledStopping.Continuum.Space d)) (hK : IsCompact K)
    (N : ℕ) (G : Fin N → ℝ → LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ)
    (hGc : ∀ i, Continuous (fun p : ℝ × LatticeProb.CubeKilledStopping.Continuum.Space d => G i p.1 p.2))
    (M : ℝ) (hGM : ∀ (i : Fin N) (s : ℝ) (y : LatticeProb.CubeKilledStopping.Continuum.Space d), |G i s y| ≤ M)
    (ε η : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ T ∈ Set.Icc T₀ T₁, ∀ x ∈ K,
      ∀ (F : ℝ → LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ) (i : Fin N),
        |LatticeProb.CubeKilledStopping.stoppingSup ⌊R ^ 2 * T⌋₊ (fun j => ⌊R * x j⌋)
              (fun (k : ℕ) (X : ℕ → LatticeProb.CubeKilledStopping.Site d) =>
                F (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2)
                  (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X k))) -
            LatticeProb.CubeKilledStopping.stoppingSup ⌊R ^ 2 * T⌋₊ (fun j => ⌊R * x j⌋)
              (fun (k : ℕ) (X : ℕ → LatticeProb.CubeKilledStopping.Site d) =>
                G i (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2)
                  (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X k)))| ≤ η →
        |LatticeProb.CubeKilledStopping.Continuum.brownianDiscount (B x) PB (fun s y => -F s y) T -
            LatticeProb.CubeKilledStopping.Continuum.brownianDiscount (B x) PB (fun s y => -G i s y) T| ≤ η →
        |LatticeProb.CubeKilledStopping.stoppingSup ⌊R ^ 2 * T⌋₊ (fun j => ⌊R * x j⌋)
              (fun (k : ℕ) (X : ℕ → LatticeProb.CubeKilledStopping.Site d) =>
                F (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2)
                  (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X k))) -
            LatticeProb.CubeKilledStopping.Continuum.brownianDiscount (B x) PB (fun s y => -F s y) T|
          ≤ ε + 2 * η :=
  stability_gap_of_near_finite continuumStoppingStability_holds d hd ΩB PB B hB T₀ T₁ hT₀ hT K hK
    N G hGc M hGM ε η hε

/-- **The stability gap `E₂` of the four-term bound**, without the cited stability input:
`stability_gap_of_close` with `continuumStoppingStability_holds`. -/
theorem stability_gap_of_close_unconditional
    (d : ℕ) (hd : 1 ≤ d)
    (ΩB : Type u) [MeasurableSpace ΩB] (PB : Measure ΩB) [IsProbabilityMeasure PB]
    (B : LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ≥0 → ΩB → LatticeProb.CubeKilledStopping.Continuum.Space d)
    (hB : ∀ y : LatticeProb.CubeKilledStopping.Continuum.Space d, LatticeProb.CubeKilledStopping.Continuum.IsBrownian d y (B y) PB)
    (T₀ T₁ : ℝ) (hT₀ : 0 < T₀) (hT : T₀ ≤ T₁)
    (K : Set (LatticeProb.CubeKilledStopping.Continuum.Space d)) (hK : IsCompact K)
    (N : ℕ) (G : Fin N → ℝ → LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ)
    (hGc : ∀ i, Continuous fun p : ℝ × LatticeProb.CubeKilledStopping.Continuum.Space d => G i p.1 p.2)
    (M : ℝ) (hGM : ∀ (i : Fin N) (s : ℝ) (y : LatticeProb.CubeKilledStopping.Continuum.Space d), |G i s y| ≤ M)
    (ε η : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → 0 < R → ∀ T ∈ Set.Icc T₀ T₁, ∀ x ∈ K,
      ∀ (F : ℝ → LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ) (i : Fin N),
        (∀ s ∈ Set.Icc (0 : ℝ) T₁, ∀ y : LatticeProb.CubeKilledStopping.Continuum.Space d, |F s y - G i s y| ≤ η) →
        BddAbove {a : ℝ | ∃ τ : (ℕ → LatticeProb.CubeKilledStopping.Site d) → ℕ, IsWalkStopping τ ∧
          (∀ X, τ X ≤ ⌊R ^ 2 * T⌋₊) ∧ a = ∫ X, F (((⌊R ^ 2 * T⌋₊ : ℕ) - ((τ X : ℕ) : ℝ)) / R ^ 2)
            (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X (τ X)))
            ∂(walkLaw d (fun j => ⌊R * x j⌋))} →
        BddAbove {a : ℝ | ∃ τ : (ℕ → LatticeProb.CubeKilledStopping.Site d) → ℕ, IsWalkStopping τ ∧
          (∀ X, τ X ≤ ⌊R ^ 2 * T⌋₊) ∧ a = ∫ X, G i (((⌊R ^ 2 * T⌋₊ : ℕ) - ((τ X : ℕ) : ℝ)) / R ^ 2)
            (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X (τ X)))
            ∂(walkLaw d (fun j => ⌊R * x j⌋))} →
        (∀ τ : (ℕ → LatticeProb.CubeKilledStopping.Site d) → ℕ, IsWalkStopping τ → (∀ X, τ X ≤ ⌊R ^ 2 * T⌋₊) →
          Integrable (fun X => F (((⌊R ^ 2 * T⌋₊ : ℕ) - ((τ X : ℕ) : ℝ)) / R ^ 2)
            (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X (τ X))))
            (walkLaw d (fun j => ⌊R * x j⌋))) →
        (∀ τ : (ℕ → LatticeProb.CubeKilledStopping.Site d) → ℕ, IsWalkStopping τ → (∀ X, τ X ≤ ⌊R ^ 2 * T⌋₊) →
          Integrable (fun X => G i (((⌊R ^ 2 * T⌋₊ : ℕ) - ((τ X : ℕ) : ℝ)) / R ^ 2)
            (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X (τ X))))
            (walkLaw d (fun j => ⌊R * x j⌋))) →
        BddAbove (LatticeProb.CubeKilledStopping.Continuum.stoppingPayoffs (B x) PB (fun s y => -F s y) T) →
        BddAbove (LatticeProb.CubeKilledStopping.Continuum.stoppingPayoffs (B x) PB (fun s y => -G i s y) T) →
        (∀ τ : ΩB → ℝ≥0, LatticeProb.CubeKilledStopping.Continuum.IsBrownianStopping (B x) τ →
          (∀ ω, (τ ω : ℝ) ≤ T) →
          Integrable (fun ω => -(fun s y => -F s y) (T - τ ω) (B x (τ ω) ω)) PB) →
        (∀ τ : ΩB → ℝ≥0, LatticeProb.CubeKilledStopping.Continuum.IsBrownianStopping (B x) τ →
          (∀ ω, (τ ω : ℝ) ≤ T) →
          Integrable (fun ω => -(fun s y => -G i s y) (T - τ ω) (B x (τ ω) ω)) PB) →
        |LatticeProb.CubeKilledStopping.stoppingSup ⌊R ^ 2 * T⌋₊ (fun j => ⌊R * x j⌋)
              (fun (k : ℕ) (X : ℕ → LatticeProb.CubeKilledStopping.Site d) =>
                F (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2)
                  (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X k))) -
            LatticeProb.CubeKilledStopping.Continuum.brownianDiscount (B x) PB (fun s y => -F s y) T|
          ≤ ε + 2 * η :=
  stability_gap_of_close continuumStoppingStability_holds d hd ΩB PB B hB T₀ T₁ hT₀ hT K hK
    N G hGc M hGM ε η hε

end LatticeProb.CubeKilledStopping
