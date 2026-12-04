import LatticeProb.Prob.CubeKilledStopping.Support.ContLcltPoint
import LatticeProb.Prob.CubeKilledStopping.LocalCLTProved

/-!
# The local central limit theorem applied to the double time sum, unconditional

`tendsto_scaled_time_sum_of_localCLT` and `tendsto_scaled_time_sum_meshSite` take the local
central limit theorem in parity form, `LatticeProb.CubeKilledStopping.LocalCLT`, as the explicit
hypothesis `hLCLT`.  That theorem is proved as `LatticeProb.CubeKilledStopping.localCLT`, so both
convergences hold without it.
-/

open MeasureTheory Filter Topology

namespace LatticeProb.CubeKilledStopping.Support

open LatticeProb.CubeKilledStopping LatticeProb.CubeKilledStopping.Continuum

variable {d : ℕ}

/-- **The scaled double time sum against the lattice kernel converges to the double time
integral against the Brownian kernel**, with no cited hypothesis: this is
`tendsto_scaled_time_sum_of_localCLT` with the local central limit theorem supplied by
`LatticeProb.CubeKilledStopping.localCLT`. -/
theorem tendsto_scaled_time_sum_of_localCLT_unconditional
    (hd : 1 ≤ d) {T δ C₀ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδT : δ < T)
    (g : ℝ → ℝ) (hg : Continuous g) (Q : ℝ) (hQ0 : 0 ≤ Q) (hQ : ∀ r, |g r| ≤ Q)
    (hg0 : ∀ r : ℝ, r < δ → g r = 0)
    (u v : Space d) (X Y : ℝ → LatticeProb.CubeKilledStopping.Site d)
    (hXY : ∀ᶠ R : ℝ in atTop, LatticeProb.CubeKilledStopping.Lclt.latticeDist (X R) (Y R) ≤ C₀ * R)
    (hnorm : Tendsto (fun R : ℝ =>
        ‖LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X R)
          - LatticeProb.CubeKilledStopping.Lclt.scaledSite R (Y R)‖ ^ 2) atTop (𝓝 (‖u - v‖ ^ 2))) :
    Tendsto (fun R : ℝ => R ^ ((d : ℝ) - 4) *
        ∑ a ∈ Finset.range ⌊R ^ 2 * T⌋₊, ∑ b ∈ Finset.range ⌊R ^ 2 * T⌋₊,
          g ((a : ℝ) * (R ^ 2)⁻¹) * g ((b : ℝ) * (R ^ 2)⁻¹) *
            LatticeProb.CubeKilledStopping.heatKernel d (a + b) (X R) (Y R))
      atTop (𝓝 (∫ r in Set.Ico (0 : ℝ) T, ∫ r' in Set.Ico (0 : ℝ) T,
        g r * g r' * heatKernelBM d (max (r + r') (2 * δ)) u v)) :=
  tendsto_scaled_time_sum_of_localCLT LatticeProb.CubeKilledStopping.localCLT hd hT hδ hδT g hg
    Q hQ0 hQ hg0 u v X Y hXY hnorm

/-- **The scaled double time sum read at the mesh sites of two points of a ball converges to the
double time integral against the Brownian kernel at those two points**, with no cited
hypothesis: this is `tendsto_scaled_time_sum_meshSite` with the local central limit theorem
supplied by `LatticeProb.CubeKilledStopping.localCLT`. -/
theorem tendsto_scaled_time_sum_meshSite_unconditional
    (hd : 1 ≤ d) {T δ L : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδT : δ < T)
    (g : ℝ → ℝ) (hg : Continuous g) (Q : ℝ) (hQ0 : 0 ≤ Q) (hQ : ∀ r, |g r| ≤ Q)
    (hg0 : ∀ r : ℝ, r < δ → g r = 0)
    {u v : Space d} (hu : ‖u‖ ≤ L) (hv : ‖v‖ ≤ L) :
    Tendsto (fun R : ℝ => R ^ ((d : ℝ) - 4) *
        ∑ a ∈ Finset.range ⌊R ^ 2 * T⌋₊, ∑ b ∈ Finset.range ⌊R ^ 2 * T⌋₊,
          g ((a : ℝ) * (R ^ 2)⁻¹) * g ((b : ℝ) * (R ^ 2)⁻¹) *
            LatticeProb.CubeKilledStopping.heatKernel d (a + b) (fun i => ⌊R * u i⌋)
              (fun i => ⌊R * v i⌋))
      atTop (𝓝 (∫ r in Set.Ico (0 : ℝ) T, ∫ r' in Set.Ico (0 : ℝ) T,
        g r * g r' * heatKernelBM d (max (r + r') (2 * δ)) u v)) :=
  tendsto_scaled_time_sum_meshSite LatticeProb.CubeKilledStopping.localCLT hd hT hδ hδT g hg
    Q hQ0 hQ hg0 hu hv

end LatticeProb.CubeKilledStopping.Support
