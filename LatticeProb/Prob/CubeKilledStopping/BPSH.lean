-- Ported from Divisible-Sandpile-Percolation, Sandpile/External/BPSH.lean, commit 061ca74e.
import Mathlib
import LatticeProb.Prob.CubeKilledStopping.Walk

/-! # Optimal-Stopping Representation of the Odometer

External input: the optimal-stopping representation of the divisible sandpile
odometer, Theorem 3.2 of the work cited as `BPSH` in `sandpile.tex`, as the
paper restates it in `thm:RW` (`sandpile.tex:857-863`):

  "For all $n \geq 0$ and $x\in\Z^d$,
   $u_n(x) = v_n(x) = \mathbf E_x[S_{\tau_n^*}]$,
   where $\tau_n^* \coloneqq \min\{0 \leq k \leq n : v_{n-k}(X_k) = 0\}$."

Proved as `LatticeProb.CubeKilledStopping.optimalStopping`.  The paper's `u_n` written in the scenery is
`LatticeProb.CubeKilledStopping.odometerOf ζ n`, its `v_n` is `LatticeProb.CubeKilledStopping.stoppingValue ζ n`, its
`S_k` is `LatticeProb.CubeKilledStopping.sceneryPartialSum ζ k`, and `E_x` is the integral against
`LatticeProb.CubeKilledStopping.walkLaw d x`.  The scenery `ζ` is an arbitrary real field, which is
the paper's arbitrary initial configuration `σ` through `ζ = (σ - 1)/(2d)`.
The dimension carries `1 ≤ d`, since at `d = 0` the averaging operator behind
`odometerOf` is a junk zero.
-/

open MeasureTheory

/-- The optimal stopping time `τ_n^* = min{0 ≤ k ≤ n : v_{n-k}(X_k) = 0}` of
`thm:RW`.  The minimum is over a set of naturals containing `n`, because
`v_0 = 0` for every scenery and site, so this `sInf` is the paper's minimum and
is never the junk value of an empty infimum. -/
noncomputable def LatticeProb.CubeKilledStopping.optimalStop {d : ℕ} (ζ : LatticeProb.CubeKilledStopping.Site d → ℝ) (n : ℕ)
    (X : ℕ → LatticeProb.CubeKilledStopping.Site d) : ℕ :=
  sInf {k : ℕ | k ≤ n ∧ LatticeProb.CubeKilledStopping.stoppingValue ζ (n - k) (X k) = 0}

/-- Theorem 3.2 of `BPSH`, the optimal-stopping representation `thm:RW`.
Proved as `LatticeProb.CubeKilledStopping.optimalStopping`. -/
def LatticeProb.CubeKilledStopping.OptimalStopping : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ζ : LatticeProb.CubeKilledStopping.Site d → ℝ) (n : ℕ) (x : LatticeProb.CubeKilledStopping.Site d),
    LatticeProb.CubeKilledStopping.odometerOf ζ n x = LatticeProb.CubeKilledStopping.stoppingValue ζ n x ∧
      LatticeProb.CubeKilledStopping.stoppingValue ζ n x =
        ∫ X, LatticeProb.CubeKilledStopping.sceneryPartialSum ζ (LatticeProb.CubeKilledStopping.optimalStop ζ n X) X
          ∂(LatticeProb.CubeKilledStopping.walkLaw d x)
