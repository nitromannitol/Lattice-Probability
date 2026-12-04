import LatticeProb.Prob.CubeKilledStopping.Support.Localization

/-!
# The localized odometer compared to the odometer, unconditional

Four theorems of `LatticeProb/Prob/CubeKilledStopping/Support/Localization.lean` take the
optimal-stopping representation of the odometer (Theorem 3.2 of the work cited as `BPSH`),
`LatticeProb.CubeKilledStopping.OptimalStopping`, as the explicit hypothesis `hOS`.  That
representation is proved as `LatticeProb.CubeKilledStopping.optimalStopping`
(`LatticeProb/Prob/CubeKilledStopping/BPSHProved.lean`), so each theorem holds without it.
-/

open MeasureTheory

namespace LatticeProb.CubeKilledStopping

variable {d : ℕ}

/-- The localized value never exceeds the odometer (the first half of
`lem:localization-killing`): `localizedOdometer_le` with no cited hypothesis. -/
theorem localizedOdometer_le_unconditional (hd : 1 ≤ d)
    (D : Set (Site d)) (ζ : Site d → ℝ) (t : ℕ) (x : Site d) (hx : x ∈ D) :
    localizedOdometer D ζ t x ≤ odometerOf ζ t x :=
  localizedOdometer_le optimalStopping hd D ζ t x hx

/-- Every competitor in the optimal-stopping problem is at most the odometer:
`integral_stoppedScenery_le_odometer` with no cited hypothesis. -/
theorem integral_stoppedScenery_le_odometer_unconditional (hd : 1 ≤ d)
    (ζ : Site d → ℝ) (t : ℕ) (y : Site d) {ρ : (ℕ → Site d) → ℕ}
    (hρ : IsWalkStopping ρ) (hρt : ∀ Y, ρ Y ≤ t) :
    ∫ Y, sceneryPartialSum ζ (ρ Y) Y ∂(walkLaw d y) ≤ odometerOf ζ t y :=
  integral_stoppedScenery_le_odometer optimalStopping hd ζ t y hρ hρt

/-- The reward collected between `τ ∧ τ_D` and `τ` is at most the expected reward at the exit:
`integral_stopped_sub_le` with no cited hypothesis. -/
theorem integral_stopped_sub_le_unconditional (hd : 1 ≤ d)
    (D : Set (Site d)) (ζ : Site d → ℝ) (t : ℕ) (x : Site d)
    {τ : (ℕ → Site d) → ℕ} (hτ : IsWalkStopping τ) (hτt : ∀ X, τ X ≤ t) :
    (∫ X, sceneryPartialSum ζ (τ X) X ∂(walkLaw d x))
        - (∫ X, sceneryPartialSum ζ (stopBeforeExit D t τ X) X ∂(walkLaw d x))
      ≤ ∫ X, exitReward D ζ t X ∂(walkLaw d x) :=
  integral_stopped_sub_le optimalStopping hd D ζ t x hτ hτt

/-- The odometer exceeds its localized version by at most the expected odometer at the exit
(the second half of `lem:localization-killing`): `odometerOf_sub_localizedOdometer_le` with no
cited hypothesis. -/
theorem odometerOf_sub_localizedOdometer_le_unconditional (hd : 1 ≤ d)
    (D : Set (Site d)) (ζ : Site d → ℝ) (t : ℕ) (x : Site d) (hx : x ∈ D) :
    odometerOf ζ t x - localizedOdometer D ζ t x
      ≤ ∫ X, exitReward D ζ t X ∂(walkLaw d x) :=
  odometerOf_sub_localizedOdometer_le optimalStopping hd D ζ t x hx

end LatticeProb.CubeKilledStopping
