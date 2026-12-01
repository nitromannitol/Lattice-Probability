-- Ported from Divisible-Sandpile-Percolation, Sandpile/Frozen/DifferenceRepresentation.lean, commit 061ca74e.
import Mathlib
import LatticeProb.Prob.CubeKilledStopping.BPSHProved
import LatticeProb.Prob.CubeKilledStopping.Support.Stopped

/-!
# The odometer minus the membrane as an optimal-stopping value

This file proves the frozen statement of `lem:difference-representation` (`sandpile.tex:928-936`):
for every fixed scenery `ζ`, dimension `d ≥ 1`, time `t`, and site `x`, the difference
`u_t(x) - V_t(x)` between the odometer and the membrane field equals the supremum over stopping
times `τ ≤ t` of the walk of `E_x[-V_{t-τ}(X_τ)]`, written here as `LatticeProb.CubeKilledStopping.stoppingSup t x` for
the payoff `(k, X) ↦ -V_{t-k}(X_k)`. The proof rewrites both sides through the optimal-stopping
representation of the odometer itself, `LatticeProb.CubeKilledStopping.optimalStopping`, which this repository
proves unconditionally rather than carrying as a cited hypothesis.
-/

open MeasureTheory ProbabilityTheory Filter Topology

theorem LatticeProb.CubeKilledStopping.difference_representation
    (d : ℕ) (hd : 1 ≤ d) (ζ : LatticeProb.CubeKilledStopping.Site d → ℝ) (t : ℕ) (x : LatticeProb.CubeKilledStopping.Site d) :
    LatticeProb.CubeKilledStopping.odometerOf ζ t x - LatticeProb.CubeKilledStopping.membrane ζ t x =
      LatticeProb.CubeKilledStopping.stoppingSup t x (fun k X => -(LatticeProb.CubeKilledStopping.membrane ζ (t - k) (X k)))
:= by
  rw [(LatticeProb.CubeKilledStopping.optimalStopping d hd ζ t x).1]
  show sSup {a : ℝ | ∃ τ : (ℕ → LatticeProb.CubeKilledStopping.Site d) → ℕ, LatticeProb.CubeKilledStopping.IsWalkStopping τ ∧
      (∀ X, τ X ≤ t) ∧ a = ∫ X, LatticeProb.CubeKilledStopping.sceneryPartialSum ζ (τ X) X
        ∂(LatticeProb.CubeKilledStopping.walkLaw d x)} - LatticeProb.CubeKilledStopping.membrane ζ t x = _
  set A : Set ℝ := {a : ℝ | ∃ τ : (ℕ → LatticeProb.CubeKilledStopping.Site d) → ℕ, LatticeProb.CubeKilledStopping.IsWalkStopping τ ∧
      (∀ X, τ X ≤ t) ∧ a = ∫ X, LatticeProb.CubeKilledStopping.sceneryPartialSum ζ (τ X) X
        ∂(LatticeProb.CubeKilledStopping.walkLaw d x)} with hAdef
  have hAne : A.Nonempty :=
    ⟨_, ⟨fun _ => 0, LatticeProb.CubeKilledStopping.isWalkStopping_zero, fun _ => Nat.zero_le t, rfl⟩⟩
  have hAbdd : BddAbove A := by
    refine ⟨t * LatticeProb.CubeKilledStopping.sceneryBound x t ζ, ?_⟩
    rintro a ⟨τ, hτ, hτt, rfl⟩
    exact le_trans (le_abs_self _)
      (LatticeProb.CubeKilledStopping.abs_integral_stoppedScenery_le hd x ζ t hτ hτt)
  have hB : {a : ℝ | ∃ τ : (ℕ → LatticeProb.CubeKilledStopping.Site d) → ℕ, LatticeProb.CubeKilledStopping.IsWalkStopping τ ∧
      (∀ X, τ X ≤ t) ∧ a = ∫ X, -(LatticeProb.CubeKilledStopping.membrane ζ (t - τ X) (X (τ X)))
        ∂(LatticeProb.CubeKilledStopping.walkLaw d x)} = (fun a => a - LatticeProb.CubeKilledStopping.membrane ζ t x) '' A := by
    ext a
    constructor
    · rintro ⟨τ, hτ, hτt, rfl⟩
      exact ⟨_, ⟨τ, hτ, hτt, rfl⟩,
        (LatticeProb.CubeKilledStopping.integral_neg_stoppedMembrane hd x ζ t hτ hτt).symm⟩
    · rintro ⟨b, ⟨τ, hτ, hτt, rfl⟩, rfl⟩
      exact ⟨τ, hτ, hτt, (LatticeProb.CubeKilledStopping.integral_neg_stoppedMembrane hd x ζ t hτ hτt).symm⟩
  show _ = sSup {a : ℝ | ∃ τ : (ℕ → LatticeProb.CubeKilledStopping.Site d) → ℕ, LatticeProb.CubeKilledStopping.IsWalkStopping τ ∧
      (∀ X, τ X ≤ t) ∧ a = ∫ X, -(LatticeProb.CubeKilledStopping.membrane ζ (t - τ X) (X (τ X)))
        ∂(LatticeProb.CubeKilledStopping.walkLaw d x)}
  rw [hB, LatticeProb.CubeKilledStopping.sSup_image_sub A hAne hAbdd]
