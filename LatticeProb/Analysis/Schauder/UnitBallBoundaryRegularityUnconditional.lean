import LatticeProb.Analysis.Schauder.UnitBallBoundaryRegularity
import LatticeProb.Analysis.Elliptic.GilbargTrudingerSchauderEstimateProved

/-!
# Boundary regularity for a small principal perturbation on a ball, unconditional

`LatticeProb.Analysis.Schauder.exists_unitBall_boundary_regularity_of_small_principal` takes the
Schauder estimate of Gilbarg–Trudinger, Theorem 6.6,
`LatticeProb.External.GilbargTrudingerSchauderEstimate`, as the explicit hypothesis `hGT`.  That
estimate is proved as `LatticeProb.Elliptic.gilbargTrudingerSchauderEstimate_holds`, so the
boundary regularity holds without it, under the remaining hypotheses `hL` (surjectivity of the
unit-ball Dirichlet Laplacian) and `hcut` (the scaled cutoffs).
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly LatticeProb.Euclidean.Lattice
open scoped ENNReal ContDiff

variable {d : ℕ} {ι : Type*} [Fintype ι]
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

/-- Small principal perturbations preserve local boundary regularity on a cap where the
classical solution has zero boundary values, with no cited hypothesis:
`exists_unitBall_boundary_regularity_of_small_principal` with `hGT` supplied by
`gilbargTrudingerSchauderEstimate_holds`. -/
theorem exists_unitBall_boundary_regularity_of_small_principal_unconditional
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hL : Function.Surjective
      (dirichletLaplacian σ (isC2HolderDomain_euclidean_unitBall (d := d) σ).1))
    {M : ℝ} (hM : 0 ≤ M)
    (hcut : ∀ (p : E d) {r : ℝ}, 0 < r → r ≤ 1 → ∃ χ : E d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ closedBall p (r / 2) ∧ (∀ x ∈ ball p (r / 4), χ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ c0HolderNorm σ univ χ ≤ ENNReal.ofReal (M * r⁻¹ ^ 3) ∧
      (∀ i, c0HolderNorm σ univ (partialDeriv i χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3)) ∧
      (∀ i j, c0HolderNorm σ univ (secondPartial i j χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : E d → ι → E d} {b : E d → E d} {c f v : E d → ℝ},
        (∀ i j, c0HolderNorm σ (Ball d) (principalError V i j) ≤ ENNReal.ofReal δ) →
        (∀ i, c0HolderNorm σ (Ball d) (fun x => b x i) < ⊤) →
        c0HolderNorm σ (Ball d) c < ⊤ → (∀ x ∈ Ball d, 0 ≤ c x) →
        c0HolderNorm σ (Ball d) f < ⊤ → ContDiffOn ℝ 2 v (Ball d) →
        ContinuousOn v (closure (Ball d)) → EqOn (linearEllipticOperator V b c v) f (Ball d) →
        ∀ p ∈ frontier (Ball d), ∀ R > (0 : ℝ),
          (∀ x ∈ frontier (Ball d) ∩ ball p R, v x = 0) →
          ∃ r : ℝ, 0 < r ∧ c2HolderNorm σ (Ball d ∩ ball p r) v < ⊤ :=
  exists_unitBall_boundary_regularity_of_small_principal gilbargTrudingerSchauderEstimate_holds hd
    hσ hσ' hL hM hcut

end LatticeProb.Analysis.Schauder
