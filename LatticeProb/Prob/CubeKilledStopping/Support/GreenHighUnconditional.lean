import LatticeProb.Prob.CubeKilledStopping.Support.GreenHigh
import LatticeProb.Prob.CubeKilledStopping.GreenBoundsHighProved

/-!
# Pointwise Green-function bounds above dimension four, unconditional

The four theorems of `LatticeProb/Prob/CubeKilledStopping/Support/GreenHigh.lean` take the
`d ≥ 5` Green estimates `LatticeProb.CubeKilledStopping.GreenBoundsHigh` as the explicit
hypothesis `hGH`.  Those estimates are proved as `LatticeProb.CubeKilledStopping.greenBoundsHigh`,
so each theorem holds without it.
-/

namespace LatticeProb.CubeKilledStopping

variable {d : ℕ}

/-- The heat kernel at a site is summable in time in dimension five and above:
`summable_heatKernel_high` with no cited hypothesis. -/
theorem summable_heatKernel_high_unconditional (hd : 5 ≤ d) (y : Site d) :
    Summable fun k : ℕ => heatKernel d k 0 y :=
  summable_heatKernel_high greenBoundsHigh hd y

/-- The finite-time Green function is below the Green function in dimension five and above:
`greenTime_le_green` with no cited hypothesis. -/
theorem greenTime_le_green_unconditional (hd : 5 ≤ d) (m : ℕ) (y : Site d) :
    greenTime d m 0 y ≤ green d 0 y :=
  greenTime_le_green greenBoundsHigh hd m y

/-- **The pointwise Green bound** `G(0,y) ≤ C_G (1+|y|)^{2-d}` at every site in dimension five
and above: `exists_green_pointwise` with no cited hypothesis. -/
theorem exists_green_pointwise_unconditional (hd : 5 ≤ d) :
    ∃ CG : ℝ, 0 < CG ∧ ∀ y : Site d,
      green d 0 y ≤ CG * (1 + LatticeProb.CubeKilledStopping.latticeNorm y) ^ (2 - (d : ℝ)) :=
  exists_green_pointwise greenBoundsHigh hd

/-- **Summability of a power of the Green function above the critical exponent**: for
`p > d/(d-2)` the family `G(0,y)^p` is summable over the lattice in dimension five and above.
This is `summable_green_rpow` with no cited hypothesis. -/
theorem summable_green_rpow_unconditional (hd : 5 ≤ d)
    (p : ℝ) (hp : (d : ℝ) / ((d : ℝ) - 2) < p) :
    Summable fun y : Site d => green d 0 y ^ p :=
  summable_green_rpow greenBoundsHigh hd p hp

end LatticeProb.CubeKilledStopping
