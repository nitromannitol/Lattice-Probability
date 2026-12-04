import LatticeProb.Analysis.Schauder.UnitBallDirichletInverse
import LatticeProb.Analysis.Elliptic.GilbargTrudingerSchauderEstimateProved

/-!
# The Dirichlet Laplacian inverse on the unit ball, unconditional

`LatticeProb.Analysis.Schauder.surjective_dirichletLaplacian_euclidean_unitBall` takes the
Schauder estimate of Gilbarg–Trudinger, Theorem 6.6,
`LatticeProb.External.GilbargTrudingerSchauderEstimate`, as the explicit hypothesis
`hSchauder`.  That estimate is proved as
`LatticeProb.Elliptic.gilbargTrudingerSchauderEstimate_holds`, so the surjectivity holds without
it, under the remaining Poisson-kernel hypotheses `hker` and `hsphere`.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter LatticeProb.Elliptic LatticeProb.Euclidean.Lattice LatticeProb.Ishii
open MeasureTheory Metric
open scoped ENNReal Topology

variable {d : ℕ}
private abbrev Sphere := sphere (0 : Euc d) 1

/-- **The unit-ball Laplacian is onto the scalar Hölder data space**, with no cited hypothesis:
`surjective_dirichletLaplacian_euclidean_unitBall` with `hSchauder` supplied by
`gilbargTrudingerSchauderEstimate_holds`. -/
theorem surjective_dirichletLaplacian_euclidean_unitBall_unconditional (hd : 2 ≤ d)
    {σ K M : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hker : ∀ {x : Euc d}, ‖x‖ < 1 → ∀ ζ : Sphere (d := d),
      ‖iteratedFDeriv ℝ 3 (fun y => poissonKernel y ζ) x‖ ≤ K * ‖x - (ζ : Euc d)‖ ^ (-(d : ℝ) - 2))
    (hsphere : ∀ {x : Euc d}, ‖x‖ < 1 → ∀ η : Sphere (d := d),
      ‖x - (η : Euc d)‖ = 1 - ‖x‖ →
      (∫ ζ : Sphere (d := d), ‖(ζ : Euc d) - η‖ ^ (2 + σ) *
        ‖x - (ζ : Euc d)‖ ^ (-(d : ℝ) - 2) ∂(volume : Measure (Euc d)).toSphere) ≤
          M * (1 - ‖x‖) ^ (σ - 1)) :
    Function.Surjective (dirichletLaplacian σ
      ((isC2HolderDomain_euclidean_unitBall (d := d) σ).1)) :=
  surjective_dirichletLaplacian_euclidean_unitBall gilbargTrudingerSchauderEstimate_holds hd hσ
    hσ' hK hM hker hsphere

end LatticeProb.Analysis.Schauder
