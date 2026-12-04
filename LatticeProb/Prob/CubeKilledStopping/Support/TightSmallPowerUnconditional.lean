import LatticeProb.Prob.CubeKilledStopping.Support.TightSmallPower
import LatticeProb.Prob.CubeKilledStopping.HeatKernelBoundsProved

/-!
# Small-power heat kernel bounds, unconditional

Two theorems of `LatticeProb/Prob/CubeKilledStopping/Support/TightSmallPower.lean` take the
heat-kernel estimates `LatticeProb.CubeKilledStopping.HeatKernelBounds` as the explicit
hypothesis `hHK`.  Those estimates are proved as `LatticeProb.CubeKilledStopping.heatKernelBounds`
(`LatticeProb/Prob/CubeKilledStopping/HeatKernelBoundsProved.lean`), so both theorems hold
without it.
-/

open MeasureTheory

namespace LatticeProb.CubeKilledStopping.Support

/-- The four-dimensional heat kernel bound splitting the time and space dependence,
`heatKernel 4 (a+b) x y ≤ C₂ (1+|x-y|²)^{-ε} (a+1)^{ε/2-1} (b+1)^{ε/2-1}`:
`exists_heatKernel_product_bound` with no cited hypothesis. -/
theorem exists_heatKernel_product_bound_unconditional
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (a b : ℕ) (x y : LatticeProb.CubeKilledStopping.Site 4),
      LatticeProb.CubeKilledStopping.heatKernel 4 (a + b) x y
        ≤ C₂ * (1 + LatticeProb.CubeKilledStopping.latticeDist x y ^ 2) ^ (-ε)
            * ((a : ℝ) + 1) ^ (ε / 2 - 1) * ((b : ℝ) + 1) ^ (ε / 2 - 1) :=
  exists_heatKernel_product_bound LatticeProb.CubeKilledStopping.heatKernelBounds ε hε hε1

/-- The small-power decay of the doubled Green kernel in dimension four,
`∑_z g_t(x,z) g_t(y,z) ≤ C t^ε (1+|x-y|²)^{-ε}` (`eq:d4-covariance-decay`):
`exists_green_product_small_power` with no cited hypothesis. -/
theorem exists_green_product_small_power_unconditional
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (t : ℕ) (x y : LatticeProb.CubeKilledStopping.Site 4),
      ∑' z : LatticeProb.CubeKilledStopping.Site 4,
          LatticeProb.CubeKilledStopping.greenTime 4 t x z
            * LatticeProb.CubeKilledStopping.greenTime 4 t y z
        ≤ C₃ * (t : ℝ) ^ ε * (1 + LatticeProb.CubeKilledStopping.latticeDist x y ^ 2) ^ (-ε) :=
  exists_green_product_small_power LatticeProb.CubeKilledStopping.heatKernelBounds ε hε hε1

end LatticeProb.CubeKilledStopping.Support
