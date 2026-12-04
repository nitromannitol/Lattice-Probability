import LatticeProb.Sandpile.FLP.LowHeightOuter
import LatticeProb.Sandpile.LevinePeresShellProved

/-!
# The outer bound for low background height, unconditional

`LatticeProb.Sandpile.FLP.lowHeight_outer` takes the shell bound of Levine and Peres,
`LatticeProb.External.LevinePeresShellBound`, as the explicit hypothesis `hLP`.  That bound is
proved as `LatticeProb.External.levinePeresShellBound_holds`, so the outer bound holds without
it.  (The other consumer of the shell bound, `feyLevinePeresRadius_of_shell`, concludes
`LatticeProb.External.FeyLevinePeresRadius`, whose form without hypothesis is
`LatticeProb.External.feyLevinePeresRadius_holds`.)
-/

namespace LatticeProb.Sandpile.FLP

open LatticeProb LatticeProb.Sandpile

/-- **The outer bound for background height `d - 1`**, with no cited hypothesis: the
low-background odometer vanishes outside the asymptotic Euclidean outer radius
`(1 + ε/(2d)) (n/ω_d)^{1/d} - 1`.  This is `lowHeight_outer` with `hLP` supplied by
`LatticeProb.External.levinePeresShellBound_holds`. -/
theorem lowHeight_outer_unconditional (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ n1 : ℕ, ∀ n : ℕ, n1 ≤ n → ∀ t x,
      (1 + ε / (2 * d)) * ((n : ℝ) / omegaD d) ^ (1 / (d : ℝ)) - 1 ≤ euclidNorm x →
      podo (fun y : Site d => ((d : ℤ) - 1) + (n : ℤ) * dirac 0 y) t x = 0 :=
  lowHeight_outer LatticeProb.External.levinePeresShellBound_holds d hd ε hε

end LatticeProb.Sandpile.FLP
