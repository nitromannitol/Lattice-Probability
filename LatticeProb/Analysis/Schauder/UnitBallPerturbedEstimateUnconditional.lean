import LatticeProb.Analysis.Schauder.UnitBallPerturbedEstimate
import LatticeProb.Analysis.Elliptic.GilbargTrudingerSchauderEstimateProved

/-!
# The Schauder bound for perturbations of the unit-ball Laplacian, unconditional

The two theorems of `LatticeProb/Analysis/Schauder/UnitBallPerturbedEstimate.lean` take the
Schauder estimate of Gilbarg–Trudinger, Theorem 6.6,
`LatticeProb.External.GilbargTrudingerSchauderEstimate`, as the explicit hypothesis
`hSchauder`.  That estimate is proved as
`LatticeProb.Elliptic.gilbargTrudingerSchauderEstimate_holds`, so both hold without it.
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension LatticeProb.Euclidean.Lattice
open LatticeProb.Elliptic.HolderExtension.PatchAssembly
open scoped ENNReal

variable {d : ℕ}
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

/-- The Schauder estimate for the unit-ball Laplacian with forcing data on the open ball, with
no cited hypothesis: `exists_c2HolderNorm_unitBall_le_of_laplacian` with `hSchauder` supplied
by `gilbargTrudingerSchauderEstimate_holds`. -/
theorem exists_c2HolderNorm_unitBall_le_of_laplacian_unconditional
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E d → ℝ},
      ContDiffOn ℝ 2 u (Ball d) → ContinuousOn u (closure (Ball d)) →
      (∀ x ∈ frontier (Ball d), u x = 0) → c2HolderNorm σ (Ball d) u < ⊤ →
      c2HolderNorm σ (Ball d) u ≤
        ENNReal.ofReal K * (supNorm (Ball d) u + c0HolderNorm σ (Ball d) (laplacian u)) :=
  exists_c2HolderNorm_unitBall_le_of_laplacian gilbargTrudingerSchauderEstimate_holds hd hσ hσ'

/-- Uniform Schauder estimates for operators with small leading errors on the unit ball, with
no cited hypothesis: `exists_c2HolderNorm_unitBall_le_of_small_principal` with `hSchauder`
supplied by `gilbargTrudingerSchauderEstimate_holds`. -/
theorem exists_c2HolderNorm_unitBall_le_of_small_principal_unconditional
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ {u f : E d → ℝ}, ContDiffOn ℝ 2 u (Ball d) → ContinuousOn u (closure (Ball d)) →
      (∀ x ∈ frontier (Ball d), u x = 0) → c2HolderNorm σ (Ball d) u < ⊤ →
      ∀ (a : Fin d → Fin d → E d → ℝ) (b : Fin d → E d → ℝ) (c : E d → ℝ),
      (∀ i j, c0HolderNorm σ (Ball d) (a i j) ≤ ENNReal.ofReal δ) →
      (∀ i, c0HolderNorm σ (Ball d) (b i) ≤ ENNReal.ofReal B) →
      c0HolderNorm σ (Ball d) c ≤ ENNReal.ofReal B →
      EqOn (laplacian u + coordinateEllipticOperator a b c u) f (Ball d) →
      c2HolderNorm σ (Ball d) u ≤
        ENNReal.ofReal C * (supNorm (Ball d) u + c0HolderNorm σ (Ball d) f) :=
  exists_c2HolderNorm_unitBall_le_of_small_principal gilbargTrudingerSchauderEstimate_holds hd hσ
    hσ'

end LatticeProb.Analysis.Schauder
