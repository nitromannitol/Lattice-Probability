import LatticeProb.Sandpile.RadiusConsequences
import LatticeProb.Sandpile.FeyLevinePeresRadiusProved

/-!
# Radius consequences for the parallel toppling odometer, unconditional

`LatticeProb.Sandpile.flp_specialization` takes the radius bound of Fey, Levine and Peres,
`LatticeProb.External.FeyLevinePeresRadius`, as the explicit hypothesis `hFLP`.  That bound is
proved as `LatticeProb.External.feyLevinePeresRadius_holds`, so the specialization holds without
it.  The other consequence of the module, the terminal cube of the parallel process, already
has its form without hypothesis, `LatticeProb.Sandpile.fdbr_parallel_terminal_unconditional`.
-/

namespace LatticeProb.Sandpile

open LatticeProb MeasureTheory

/-- **Uniform outer radius of the parallel process**, with no cited hypothesis: for each
dimension `d ≥ 2` there are a constant `A > 0` and a threshold `N0 ≥ 2`, depending only on `d`,
such that for every `N ≥ N0` every site that topples at some time of the parallel process
started from `(2d - 2) + N δ₀` has every coordinate bounded by `A N^(1/d)` in absolute value.
This is `flp_specialization` with `hFLP` supplied by
`LatticeProb.External.feyLevinePeresRadius_holds`. -/
theorem flp_specialization_unconditional (d : ℕ) (hd : 2 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ x : Site d,
        (∃ t : ℕ, 0 < podo (fun y : Site d =>
          (2 * (d : ℤ) - 2) + (N : ℤ) * dirac (0 : Site d) y) t x) →
          ∀ i : Fin d, |(x i : ℝ)| ≤ A * (N : ℝ) ^ (1 / (d : ℝ)) :=
  flp_specialization LatticeProb.External.feyLevinePeresRadius_holds d hd

end LatticeProb.Sandpile
