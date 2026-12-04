import LatticeProb.Prob.CubeKilledStopping.Support.TightWeightedMembrane
import LatticeProb.Prob.CubeKilledStopping.GreenBoundsHighProved
import LatticeProb.Prob.CubeKilledStopping.ContinuumBesovTightnessProved

/-!
# Tightness of the time-weighted membrane field, unconditional

The theorems of `LatticeProb/Prob/CubeKilledStopping/Support/TightWeightedMembrane.lean` take the
`d ≥ 5` Green estimates `LatticeProb.CubeKilledStopping.GreenBoundsHigh` as the explicit
hypothesis `hGH`, and the three tightness statements also take the tightness criterion of Furlan
and Mourrat, `LatticeProb.CubeKilledStopping.ContinuumBesovTightness`, as `hBesov`.  Both are
proved, as `LatticeProb.CubeKilledStopping.greenBoundsHigh` and
`LatticeProb.CubeKilledStopping.continuumBesovTightness_holds`, so each theorem holds without
them.
-/

open LatticeProb

open MeasureTheory ProbabilityTheory Filter Topology

namespace LatticeProb.CubeKilledStopping.Support

variable {d : ℕ}

/-- The finite-time Green kernel is below the Green function at every base point in dimension
five and above: `greenTime_le_green_shift` with no cited hypothesis. -/
theorem greenTime_le_green_shift_unconditional
    (hd : 5 ≤ d) (t : ℕ) (x z : LatticeProb.CubeKilledStopping.Site d) :
    LatticeProb.CubeKilledStopping.greenTime d t x z
      ≤ LatticeProb.CubeKilledStopping.green d x z :=
  greenTime_le_green_shift LatticeProb.CubeKilledStopping.greenBoundsHigh hd t x z

/-- The covariance of the time-weighted membrane field decays like `(1+|x-y|)^{-(d-4)}`,
uniformly in the time and in the weight bounded by `Q`, in dimension five and above:
`exists_weighted_membrane_covariance_decay` with no cited hypothesis. -/
theorem exists_weighted_membrane_covariance_decay_unconditional
    (hd : 5 ≤ d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsq : MemLp (id : ℝ → ℝ) 2 ν)
    (Q : ℝ) (hQ0 : 0 ≤ Q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ → ℝ) (t : ℕ), (∀ j ∈ Finset.range t, |q j| ≤ Q) →
      ∀ x y : LatticeProb.CubeKilledStopping.Site d,
        |covariance (fun ζ => weightedField q t ζ x) (fun ζ => weightedField q t ζ y)
            (LatticeProb.iidLaw d ν)|
          ≤ K * (1 + LatticeProb.CubeKilledStopping.SobolevTightness.latticeDist x y)
            ^ (-((d : ℝ) - 4)) :=
  exists_weighted_membrane_covariance_decay LatticeProb.CubeKilledStopping.greenBoundsHigh hd ν
    hsq Q hQ0

/-- **The tightness half of `prop:weighted-membrane-limit`**, with no cited hypothesis: the
time-weighted membrane fields, at the normalization `R^{(d-4)/2}`, are tight in
`H^{-s}_loc(ℝ^d)` for every `s > (d-4)/2`, in dimension five and above.  This is
`weighted_membrane_tight` with `hGH` and `hBesov` supplied by their proofs. -/
theorem weighted_membrane_tight_unconditional
    (hd : 5 ≤ d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsq : MemLp (id : ℝ → ℝ) 2 ν)
    (hmean : ∫ z, z ∂ν = 0) (T : ℝ) (hT : 0 < T) (q : ℝ → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hQ : ∀ r ∈ Set.Icc (0 : ℝ) T, |q r| ≤ Q) (s : ℝ) (hs : ((d : ℝ) - 4) / 2 < s) :
    LatticeProb.CubeKilledStopping.Continuum.TightInNegSobolev d s
      (LatticeProb.CubeKilledStopping.centeredMassLaw d ν)
      (fun (R : ℝ) (σ : LatticeProb.CubeKilledStopping.Site d → ℝ)
          (φ : LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ) =>
        R ^ (((d : ℝ) - 4) / 2) *
          LatticeProb.CubeKilledStopping.Continuum.latticePairing R
            (fun x => ∑ j ∈ Finset.range ⌊R ^ 2 * T⌋₊,
              q ((j : ℝ) / R ^ 2) * (LatticeProb.CubeKilledStopping.avg^[j]
                (LatticeProb.CubeKilledStopping.scenery d σ)) x) φ) :=
  weighted_membrane_tight LatticeProb.CubeKilledStopping.greenBoundsHigh
    (LatticeProb.CubeKilledStopping.continuumBesovTightness_holds _) hd ν hsq hmean T hT q Q hQ0
    hQ s hs

/-- The covariance of the odometer in dimension five and above decays like
`(1+|x-y|)^{-(d-4)}`, uniformly in the time: `exists_dgt4_odometer_covariance_decay` with no
cited hypothesis. -/
theorem exists_dgt4_odometer_covariance_decay_unconditional
    (hd : 5 ≤ d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsq : Integrable (fun z => z ^ 2) ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (x y : LatticeProb.CubeKilledStopping.Site d),
      |covariance (fun σ => LatticeProb.CubeKilledStopping.odometer σ n x)
          (fun σ => LatticeProb.CubeKilledStopping.odometer σ n y)
          (LatticeProb.CubeKilledStopping.centeredMassLaw d ν)|
        ≤ K * (1 + LatticeProb.CubeKilledStopping.SobolevTightness.latticeDist x y)
          ^ (-((d : ℝ) - 4)) :=
  exists_dgt4_odometer_covariance_decay LatticeProb.CubeKilledStopping.greenBoundsHigh hd ν hsq

/-- **The diffusively scaled odometer fluctuation in dimension five and above is tight in
`H^{-s}_loc(ℝ^d)`** for every `s > (d-4)/2`, with no cited hypothesis: `dgt4_odometer_tight`
with `hGH` and `hBesov` supplied by their proofs. -/
theorem dgt4_odometer_tight_unconditional
    (hd : 5 ≤ d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsq : Integrable (fun z => z ^ 2) ν) (hpos : Integrable (fun z => max z 0) ν)
    (T : ℝ) (hT : 0 < T) (s : ℝ) (hs : ((d : ℝ) - 4) / 2 < s) :
    LatticeProb.CubeKilledStopping.Continuum.TightInNegSobolev d s
      (LatticeProb.CubeKilledStopping.centeredMassLaw d ν)
      (fun (R : ℝ) (σ : LatticeProb.CubeKilledStopping.Site d → ℝ)
          (φ : LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ) =>
        R ^ (((d : ℝ) - 4) / 2) *
          LatticeProb.CubeKilledStopping.Continuum.latticePairing R
            (fun x => LatticeProb.CubeKilledStopping.odometer σ ⌊R ^ 2 * T⌋₊ x -
              LatticeProb.CubeKilledStopping.meanOdometer
                (LatticeProb.CubeKilledStopping.centeredMassLaw d ν) ⌊R ^ 2 * T⌋₊) φ) :=
  dgt4_odometer_tight LatticeProb.CubeKilledStopping.greenBoundsHigh
    (LatticeProb.CubeKilledStopping.continuumBesovTightness_holds _) hd ν hsq hpos T hT s hs

/-- The same tightness with the time written as `⌊T R²⌋`: `dgt4_odometer_tight'` with no cited
hypothesis. -/
theorem dgt4_odometer_tight'_unconditional
    (hd : 5 ≤ d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsq : Integrable (fun z => z ^ 2) ν) (hpos : Integrable (fun z => max z 0) ν)
    (T : ℝ) (hT : 0 < T) (s : ℝ) (hs : ((d : ℝ) - 4) / 2 < s) :
    LatticeProb.CubeKilledStopping.Continuum.TightInNegSobolev d s
      (LatticeProb.CubeKilledStopping.centeredMassLaw d ν)
      (fun (R : ℝ) (σ : LatticeProb.CubeKilledStopping.Site d → ℝ)
          (φ : LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ) =>
        R ^ (((d : ℝ) - 4) / 2) *
          LatticeProb.CubeKilledStopping.Continuum.latticePairing R
            (fun x => LatticeProb.CubeKilledStopping.odometer σ ⌊T * R ^ 2⌋₊ x -
              LatticeProb.CubeKilledStopping.meanOdometer
                (LatticeProb.CubeKilledStopping.centeredMassLaw d ν) ⌊T * R ^ 2⌋₊) φ) :=
  dgt4_odometer_tight' LatticeProb.CubeKilledStopping.greenBoundsHigh
    (LatticeProb.CubeKilledStopping.continuumBesovTightness_holds _) hd ν hsq hpos T hT s hs

end LatticeProb.CubeKilledStopping.Support
