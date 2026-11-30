import LatticeProb.Analysis.Elliptic.CoordinateEllipticOperator
import LatticeProb.Analysis.Elliptic.HalfSpaceCoefficientAbsorption
import LatticeProb.Analysis.Elliptic.HolderBallInterpolation
import LatticeProb.Analysis.Elliptic.HolderPatchAssembly
import LatticeProb.Analysis.Elliptic.HolderNormExtension
import LatticeProb.External.GilbargTrudinger

/-!
# The Schauder bound for perturbations of the unit-ball Laplacian

The Dirichlet estimate for the Laplacian absorbs sufficiently small
leading errors. Lower-order terms are absorbed by interpolation,
with no smallness requirement on their Hölder norms.
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension LatticeProb.Euclidean.Lattice
open LatticeProb.Elliptic.HolderExtension.PatchAssembly
open scoped ENNReal

variable {d : ℕ}
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

/-- The estimate for the unit-ball Laplacian only needs forcing data on the open ball. -/
theorem exists_c2HolderNorm_unitBall_le_of_laplacian
    (hSchauder : LatticeProb.External.GilbargTrudingerSchauderEstimate)
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E d → ℝ},
      ContDiffOn ℝ 2 u (Ball d) → ContinuousOn u (closure (Ball d)) →
      (∀ x ∈ frontier (Ball d), u x = 0) → c2HolderNorm σ (Ball d) u < ⊤ →
      c2HolderNorm σ (Ball d) u ≤
        ENNReal.ofReal K * (supNorm (Ball d) u + c0HolderNorm σ (Ball d) (laplacian u)) := by
  let U := Ball d
  obtain ⟨K, hK, hest⟩ := hSchauder d hd σ hσ hσ' U
    (isC2HolderDomain_euclidean_unitBall σ) 1 le_rfl
  refine ⟨K, hK, ?_⟩
  intro u hu huc hu0 hun
  let G := -laplacian u
  have hG : c0HolderNorm σ U G = c0HolderNorm σ U (laplacian u) := by
    have he : G = (-1 : ℝ) • laplacian u := by ext x; simp [G]
    simp only [he, c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
  have hΔ := (c0HolderNorm_laplacian_le (σ := σ) U u).trans_lt hun
  obtain ⟨f, _, hfEq, hfN⟩ := exists_c0HolderNorm_extension hσ hσ'.le (hG.symm ▸ hΔ)
  have hfc : c0HolderNorm σ (closure U) f ≤ c0HolderNorm σ U (laplacian u) :=
    (add_le_add (supNorm_mono (subset_univ _) f) (holderSeminorm_mono σ (subset_univ _) f)).trans
      (hfN.trans_eq hG)
  have hsol : IsClassicalDirichletSolution U 0 1 f u := by
    refine ⟨hu, huc, hu0, fun x hx => ?_⟩
    rw [hfEq hx]
    simp [G]
  exact (hest 1 0 (by norm_num) (by norm_num) f u (hfc.trans_lt hΔ) hsol hun).trans
    (mul_le_mul' le_rfl (add_le_add le_rfl hfc))

/-- Uniform estimates for operators with small leading errors on the unit ball. -/
theorem exists_c2HolderNorm_unitBall_le_of_small_principal
    (hSchauder : LatticeProb.External.GilbargTrudingerSchauderEstimate)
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
        ENNReal.ofReal C * (supNorm (Ball d) u + c0HolderNorm σ (Ball d) f) := by
  obtain ⟨K, hK, hKest⟩ := exists_c2HolderNorm_unitBall_le_of_laplacian hSchauder hd hσ hσ'
  let δ := 1 / (4 * K)
  refine ⟨δ, by dsimp [δ]; positivity, ?_⟩
  intro B hB
  obtain ⟨C, hC, hCest⟩ := exists_c2HolderNorm_le_of_coefficient_errors
    (S := Ball d) (σ := σ) hK hB (fun _ hε => exists_c0HolderNorm_lower_order_le_of_unitBall hσ hσ' hε)
  refine ⟨C, hC, ?_⟩
  intro u f hu huc hu0 hun a b c ha hb hc heq
  have hneg (g : E d → ℝ) : c0HolderNorm σ (Ball d) (-g) = c0HolderNorm σ (Ball d) g := by
    have he : -g = (-1 : ℝ) • g := by ext x; simp
    simp only [he, c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
  apply hCest hu hun (fun i j => -a i j) (fun i => -b i) c
  · simpa only [hneg] using ha
  · simpa only [hneg] using hb
  · exact hc
  · exact hKest hu huc hu0 hun
  · intro x hx
    have h := heq hx
    simp only [Pi.add_apply, coordinateEllipticOperator, Finset.sum_apply, Pi.mul_apply,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h ⊢
    linarith

end LatticeProb.Analysis.Schauder
