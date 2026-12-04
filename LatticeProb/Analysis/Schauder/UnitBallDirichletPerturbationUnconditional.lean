import LatticeProb.Analysis.Schauder.UnitBallDirichletPerturbation
import LatticeProb.Analysis.Elliptic.GilbargTrudingerSchauderEstimateProved

/-!
# Dirichlet solvability for a perturbed unit-ball Laplacian, unconditional

`LatticeProb.Analysis.Schauder.exists_unitBall_dirichlet_of_small_principal` takes the Schauder
estimate of Gilbarg–Trudinger, Theorem 6.6,
`LatticeProb.External.GilbargTrudingerSchauderEstimate`, as the explicit hypothesis
`hSchauder`.  That estimate is proved as
`LatticeProb.Elliptic.gilbargTrudingerSchauderEstimate_holds`, so the solvability holds without
it, under the remaining hypothesis `hL`, the surjectivity of the unit-ball Dirichlet Laplacian.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

/-- Solvability with zero boundary values for a factorized operator with small principal error
and bounded Hölder drift and mass, with no cited hypothesis:
`exists_unitBall_dirichlet_of_small_principal` with `hSchauder` supplied by
`gilbargTrudingerSchauderEstimate_holds`. -/
theorem exists_unitBall_dirichlet_of_small_principal_unconditional
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hL : Function.Surjective
      (dirichletLaplacian σ (isC2HolderDomain_euclidean_unitBall (d := d) σ).1)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : E d → ι → E d) (b : E d → E d) (c : E d → ℝ),
        (∀ i j, ContinuousOn (principalError V i j) (Ball d)) →
        (∀ i, ContinuousOn (fun x => b x i) (Ball d)) → ContinuousOn c (Ball d) →
        (∀ i j, c0HolderNorm σ (Ball d) (principalError V i j) ≤ ENNReal.ofReal δ) →
        (∀ i, c0HolderNorm σ (Ball d) (fun x => b x i) < ⊤) →
        c0HolderNorm σ (Ball d) c < ⊤ →
        (∀ x ∈ Ball d, 0 ≤ c x) →
        (∃ (i : Fin d) (lam : ℝ), 0 < lam ∧ lam ≤ 1 ∧
          ∀ x ∈ Ball d, lam ≤ ∑ k, (V x k i) ^ 2) →
        ∀ {f : E d → ℝ}, ContinuousOn f (Ball d) → c0HolderNorm σ (Ball d) f < ⊤ →
        ∃ u : E d → ℝ, ContDiffOn ℝ 2 u (Ball d) ∧ ContinuousOn u (closure (Ball d)) ∧
          (∀ x ∈ frontier (Ball d), u x = 0) ∧ c2HolderNorm σ (Ball d) u < ⊤ ∧
          EqOn (linearEllipticOperator V b c u) f (Ball d) :=
  exists_unitBall_dirichlet_of_small_principal gilbargTrudingerSchauderEstimate_holds hd hσ hσ' hL

end LatticeProb.Analysis.Schauder
