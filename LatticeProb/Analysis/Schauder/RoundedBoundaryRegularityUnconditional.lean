import LatticeProb.Analysis.Schauder.RoundedBoundaryRegularity
import LatticeProb.Analysis.Elliptic.GilbargTrudingerSchauderEstimateProved

/-!
# Boundary regularity in rounded coordinates, unconditional

`LatticeProb.Analysis.Schauder.exists_c2HolderNorm_boundary_patch_lt_top_of_ball` takes the
Schauder estimate of Gilbarg–Trudinger, Theorem 6.6,
`LatticeProb.External.GilbargTrudingerSchauderEstimate`, as the explicit hypothesis `hGT`.  That
estimate is proved as `LatticeProb.Elliptic.gilbargTrudingerSchauderEstimate_holds`, so the local
boundary regularity holds without it, under the remaining hypotheses `hL` (surjectivity of the
unit-ball Dirichlet Laplacian), `hcut` (the scaled cutoffs) and `hround` (the rounded charts).
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Euclidean.Lattice
open scoped ENNReal NNReal Topology ContDiff

variable {d : ℕ}

/-- Local Dirichlet regularity by rounding an aligned graph chart, applying the ball estimate,
and returning to the original coordinates, with no cited hypothesis:
`exists_c2HolderNorm_boundary_patch_lt_top_of_ball` with `hGT` supplied by
`gilbargTrudingerSchauderEstimate_holds`. -/
theorem exists_c2HolderNorm_boundary_patch_lt_top_of_ball_unconditional
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hL : Function.Surjective
      (dirichletLaplacian σ (isC2HolderDomain_euclidean_unitBall (d := d) σ).1))
    {M : ℝ} (hM : 0 ≤ M)
    (hcut : ∀ (p : E d) {r : ℝ}, 0 < r → r ≤ 1 → ∃ χ : E d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ closedBall p (r / 2) ∧ (∀ x ∈ ball p (r / 4), χ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ c0HolderNorm σ univ χ ≤ ENNReal.ofReal (M * r⁻¹ ^ 3) ∧
      (∀ i, c0HolderNorm σ univ (partialDeriv i χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3)) ∧
      (∀ i j, c0HolderNorm σ univ (secondPartial i j χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3)))
    (hround : ∀ (i : Fin d) (ε : ℝ), 0 < ε → ∃ (g : E d → ℝ) (ρ : ℝ),
      0 < ρ ∧ ContDiff ℝ ∞ g ∧ g 0 = 0 ∧
      (∀ x t, g (Function.update x i t) = g x) ∧
      (∀ z, radius (z - Pi.single i 1) < 1 → 0 < flattenGraph i 1 g z i) ∧
      (∀ z, radius (z - Pi.single i 1) ≤ 1 → 0 ≤ flattenGraph i 1 g z i) ∧
      (∀ z, radius (z - Pi.single i 1) = 1 → ‖z‖ < ρ → flattenGraph i 1 g z i = 0) ∧
      (∀ z, ‖z‖ < ρ → (radius (z - Pi.single i 1) < 1 ↔ 0 < flattenGraph i 1 g z i)) ∧
      ∀ j, c0HolderNorm σ univ (partialDeriv j g) ≤ ENNReal.ofReal ε)
    {U : Set (E d)} (hU : IsC2HolderDomain σ U) {μ : ℝ} (hμ : 0 ≤ μ)
    {f u : E d → ℝ} (hf : c0HolderNorm σ (closure U) f < ⊤)
    (hu : IsClassicalDirichletSolution U μ 1 f u) {p : E d} (hp : p ∈ frontier U) :
    ∃ r : ℝ, 0 < r ∧ c2HolderNorm σ (U ∩ ball p r) u < ⊤ :=
  exists_c2HolderNorm_boundary_patch_lt_top_of_ball gilbargTrudingerSchauderEstimate_holds hd hσ
    hσ' hL hM hcut hround hU hμ hf hu hp

end LatticeProb.Analysis.Schauder
