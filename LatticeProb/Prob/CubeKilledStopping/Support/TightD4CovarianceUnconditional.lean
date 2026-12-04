import LatticeProb.Prob.CubeKilledStopping.Support.TightD4Covariance
import LatticeProb.Prob.CubeKilledStopping.HeatKernelBoundsProved

/-!
# Four-dimensional odometer covariance decay, unconditional

`exists_d4_covariance_decay` takes the heat-kernel estimates
`LatticeProb.CubeKilledStopping.HeatKernelBounds` as the explicit hypothesis `hHK`.  Those
estimates are proved as `LatticeProb.CubeKilledStopping.heatKernelBounds`, so the covariance
decay holds without it.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace LatticeProb.CubeKilledStopping.Support

/-- **The covariance decay of the diffusively scaled four-dimensional odometer**
(`eq:d4-covariance-decay`), with no cited hypothesis: after the normalization `R^{-ε}`, the
covariance of the odometer at time `⌊TR²⌋` decays like `(1+|x-y|)^{-2ε}` with a constant that
does not depend on `R`.  This is `exists_d4_covariance_decay` with `hHK` supplied by
`LatticeProb.CubeKilledStopping.heatKernelBounds`. -/
theorem exists_d4_covariance_decay_unconditional
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsq : Integrable (fun z => z ^ 2) ν)
    (hpos : Integrable (fun z => max z 0) ν)
    (T : ℝ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ x y : Site 4,
      |covariance
          (fun σ => R ^ (-ε) * (LatticeProb.CubeKilledStopping.odometer σ ⌊T * R ^ 2⌋₊ x -
            meanOdometer (centeredMassLaw 4 ν) ⌊T * R ^ 2⌋₊))
          (fun σ => R ^ (-ε) * (LatticeProb.CubeKilledStopping.odometer σ ⌊T * R ^ 2⌋₊ y -
            meanOdometer (centeredMassLaw 4 ν) ⌊T * R ^ 2⌋₊))
          (centeredMassLaw 4 ν)|
        ≤ K * (1 + LatticeProb.CubeKilledStopping.SobolevTightness.latticeDist x y) ^ (-(2 * ε)) :=
  exists_d4_covariance_decay LatticeProb.CubeKilledStopping.heatKernelBounds ν hsq hpos T hT ε hε
    hε1

end LatticeProb.CubeKilledStopping.Support
