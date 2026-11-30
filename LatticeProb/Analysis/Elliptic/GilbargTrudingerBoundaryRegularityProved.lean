import LatticeProb.Analysis.Elliptic.BallRoundingSmallness
import LatticeProb.Analysis.Elliptic.GilbargTrudingerSchauderEstimateProved
import LatticeProb.Analysis.Elliptic.ScaledSchauderCutoff
import LatticeProb.Analysis.Schauder.GlobalBoundaryRegularity
import LatticeProb.Analysis.Schauder.PoissonKernelDerivativeBound
import LatticeProb.Analysis.Schauder.PoissonSphereMoment
import LatticeProb.Analysis.Schauder.RoundedBoundaryRegularity
import LatticeProb.Analysis.Schauder.UnitBallDirichletInverse

/-!
# Boundary regularity for the constant-coefficient Dirichlet equation

Use the Poisson and heat potentials to invert the unit-ball Laplacian.
The rounded-chart Dirichlet theory gives the required finite Hölder
norm near the boundary, and compactness gives the global conclusion.
-/

namespace LatticeProb.Elliptic

open Set Metric LatticeProb.Analysis.Schauder LatticeProb.Ishii

/-- Gilbarg–Trudinger Theorem 6.19 for the operator and data in the frozen statement. -/
theorem gilbargTrudingerBoundaryRegularity_holds : LatticeProb.External.GilbargTrudingerBoundaryRegularity := by
  apply gilbargTrudingerBoundaryRegularity_of_local
  intro d hd σ hσ hσ' U hU μ hμ f u hf hu p hp
  obtain ⟨K, hK, hker⟩ := exists_norm_iteratedFDeriv_poissonKernel_le (d := d) 3 (by decide)
  obtain ⟨M, hM, hsphere⟩ := exists_integral_poisson_hessianRemainder_le
    (d := d) (show 1 ≤ d by omega) hσ hσ'
  have hker' {x : Euc d} (hx : ‖x‖ < 1) (ζ : sphere (0 : Euc d) 1) :
      ‖iteratedFDeriv ℝ 3 (fun y => poissonKernel y ζ) x‖ ≤
        K * ‖x - (ζ : Euc d)‖ ^ (-(d : ℝ) - 2) := by
    have h := hker hx (mem_sphere_zero_iff_norm.mp ζ.property)
    rw [show 1 - (d : ℝ) - ((3 : ℕ) : ℝ) = -(d : ℝ) - 2 by norm_num; ring] at h
    exact h
  have hL := surjective_dirichletLaplacian_euclidean_unitBall
    gilbargTrudingerSchauderEstimate_holds hd hσ hσ' hK hM hker' hsphere
  obtain ⟨C, hC, hcut⟩ := exists_scaled_schauder_cutoff (d := d) hσ hσ'
  refine exists_c2HolderNorm_boundary_patch_lt_top_of_ball
    gilbargTrudingerSchauderEstimate_holds hd hσ hσ' hL hC hcut ?_ hU hμ hf hu hp
  intro i ε hε
  obtain ⟨g, r, hg, hr, hg₀, hnormal, _, hopen, hclosed, hsphere, hlocal, hsmall⟩ :=
    exists_sphere_bottom_shear_small i hσ hσ' hε
  exact ⟨g, r, hr, hg, hg₀, hnormal, hopen, hclosed, hsphere, hlocal, hsmall⟩

end LatticeProb.Elliptic
