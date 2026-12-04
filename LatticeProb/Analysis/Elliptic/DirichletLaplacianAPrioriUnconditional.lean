import LatticeProb.Analysis.Elliptic.DirichletLaplacianAPriori
import LatticeProb.Analysis.Elliptic.GilbargTrudingerSchauderEstimateProved

/-!
# The a priori bound for the bounded Dirichlet Laplacian, unconditional

`LatticeProb.Elliptic.exists_norm_le_norm_dirichletLaplacian` takes the Schauder estimate of
Gilbarg–Trudinger, Theorem 6.6, `LatticeProb.External.GilbargTrudingerSchauderEstimate`, as the
explicit hypothesis `hSchauder`.  That estimate is proved as
`LatticeProb.Elliptic.gilbargTrudingerSchauderEstimate_holds`, so the bound holds without it.
-/

namespace LatticeProb.Elliptic

open Set HolderExtension.PatchAssembly
open scoped ENNReal

variable {d : ℕ}

/-- **The a priori bound for the bounded Dirichlet Laplacian**, with no cited hypothesis: on a
`C^{2,σ}` domain, the Dirichlet Hölder representative is bounded by a constant times its
Laplacian.  This is `exists_norm_le_norm_dirichletLaplacian` with `hSchauder` supplied by
`gilbargTrudingerSchauderEstimate_holds`. -/
theorem exists_norm_le_norm_dirichletLaplacian_unconditional (hd : 2 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) {S : Set (Fin d → ℝ)} (hS : IsC2HolderDomain σ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : dirichletHolderSubmodule σ hS.1,
      ‖z‖ ≤ C * ‖dirichletLaplacian σ hS.1 z‖ :=
  exists_norm_le_norm_dirichletLaplacian gilbargTrudingerSchauderEstimate_holds hd hσ hσ' hS

end LatticeProb.Elliptic
