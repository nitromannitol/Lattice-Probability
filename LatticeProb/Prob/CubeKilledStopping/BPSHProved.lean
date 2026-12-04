-- Ported from Divisible-Sandpile-Percolation, Sandpile/External/BPSHProved.lean, commit 061ca74e.
import Mathlib
import LatticeProb.Prob.CubeKilledStopping.BPSH
import LatticeProb.Graph.ZdRepresentation

/-! # Optimal-Stopping Representation, Proved

The optimal-stopping representation is proved here.

`LatticeProb/Prob/CubeKilledStopping/BPSH.lean` states it as a `Prop`, the form in
which a cited result is stated, and the statements whose paper proofs use it take that `Prop` as an
explicit hypothesis.  The shared library proves the
divisible sandpile's random-walk representation on a general graph, and its
specialization to `ℤ^d` is exactly that `Prop`, so it is discharged here.  The
`Prop` and its name are left untouched, so no frozen statement changes.

The only work is that the library's odometer and this one are the same recursion
written twice, so they are identified by induction; the stopping value, the
scenery sum, the optimal stopping index and the walk law are the same
definitions and need no bridge.
-/

/-- The shared library's `LatticeProb.Graph.Zd.zdOdometer` and this file's
`LatticeProb.CubeKilledStopping.odometerOf` are the same recursion written twice: proved equal for every `n` and `x`
by induction on `n`, unfolding `LatticeProb.CubeKilledStopping.avg`, `LatticeProb.walkOp`, and `LatticeProb.nbrSum`
to match the two neighbour-averaging formulas. -/
theorem LatticeProb.CubeKilledStopping.zdOdometer_eq {d : ℕ} (ζ : LatticeProb.CubeKilledStopping.Site d → ℝ) :
    ∀ (n : ℕ) (x : LatticeProb.CubeKilledStopping.Site d),
      LatticeProb.Graph.Zd.zdOdometer ζ n x = LatticeProb.CubeKilledStopping.odometerOf ζ n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ m ih =>
      intro x
      show max 0 (ζ x + LatticeProb.walkOp (LatticeProb.Graph.Zd.zdOdometer ζ m) x)
        = max 0 (ζ x + LatticeProb.CubeKilledStopping.avg (LatticeProb.CubeKilledStopping.odometerOf ζ m) x)
      congr 2
      unfold LatticeProb.CubeKilledStopping.avg LatticeProb.walkOp LatticeProb.nbrSum
      exact congrArg (fun u => (∑ i : Fin d, (u (x + LatticeProb.unit i)
        + u (x - LatticeProb.unit i))) / (2 * (d : ℝ))) (funext ih)

/-- The cited optimal-stopping representation, proved rather than assumed. -/
theorem LatticeProb.CubeKilledStopping.optimalStopping : LatticeProb.CubeKilledStopping.OptimalStopping
:= by
  intro d hd ζ n x
  have h := LatticeProb.Graph.Zd.sandpileOptimalStopping' d hd ζ n x
  rw [LatticeProb.CubeKilledStopping.zdOdometer_eq ζ n x] at h
  exact h
