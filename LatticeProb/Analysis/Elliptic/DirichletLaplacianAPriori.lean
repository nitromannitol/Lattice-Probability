import LatticeProb.Analysis.Elliptic.DirichletLaplacianMap
import LatticeProb.Analysis.Elliptic.HolderNormExtension
import LatticeProb.Analysis.Elliptic.HolderNormAlgebra
import LatticeProb.Analysis.Elliptic.HolderPatchAssembly
import LatticeProb.Analysis.Elliptic.SupEstimateProved

/-!
# The a priori bound for the bounded Dirichlet Laplacian

The classical supremum and Schauder estimates together bound the
Dirichlet Hölder representative by its Laplacian datum.
-/

namespace LatticeProb.Elliptic

open Set HolderExtension.PatchAssembly
open scoped ENNReal

variable {d : ℕ}

/-- The frozen Schauder estimate yields the lower operator bound on Dirichlet Hölder data. -/
theorem exists_norm_le_norm_dirichletLaplacian
    (hSchauder : LatticeProb.External.GilbargTrudingerSchauderEstimate) (hd : 2 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) {S : Set (Fin d → ℝ)} (hS : IsC2HolderDomain σ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : dirichletHolderSubmodule σ hS.1,
      ‖z‖ ≤ C * ‖dirichletLaplacian σ hS.1 z‖ := by
  obtain ⟨A, hA, hSup⟩ := LatticeProb.External.gilbargTrudingerSupEstimate_holds
    d hd S hS.1 hS.2.1 hS.2.2.1
  obtain ⟨B, hB, hEst⟩ := hSchauder d hd σ hσ hσ' S hS 1 le_rfl
  let D : ℝ := 2 + (d : ℝ) + (d : ℝ) ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D * (B * (A + 1) * 2), by positivity, ?_⟩
  intro z
  let u := dirichletHolderValue z
  let w := dirichletLaplacian σ hS.1 z
  let G := -laplacian u
  have hu := contDiffOn_dirichletHolderValue z
  obtain ⟨huc, hu0⟩ := dirichletHolderValue_boundary z
  have hun := (c2HolderNorm_dirichletHolderValue_le z).trans_lt ENNReal.ofReal_lt_top
  have hΔ : c0HolderNorm σ S (laplacian u) ≤ ENNReal.ofReal (2 * ‖w‖) :=
    c0HolderNorm_le_of_holderData w (fun x => dirichletLaplacian_apply_val z x)
  have hG : c0HolderNorm σ S G ≤ ENNReal.ofReal (2 * ‖w‖) := by
    have he : G = (-1 : ℝ) • laplacian u := by ext x; simp [G]
    simpa only [he, c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using hΔ
  obtain ⟨f, _, hfEq, hfN⟩ := exists_c0HolderNorm_extension hσ hσ'.le (hG.trans_lt ENNReal.ofReal_lt_top)
  have hfc : c0HolderNorm σ (closure S) f ≤ ENNReal.ofReal (2 * ‖w‖) :=
    (add_le_add (supNorm_mono (subset_univ _) f) (holderSeminorm_mono σ (subset_univ _) f)).trans
      (hfN.trans hG)
  have hff := hfc.trans_lt ENNReal.ofReal_lt_top
  have hsol : IsClassicalDirichletSolution S 0 1 f u := by
    refine ⟨hu, huc, hu0, ?_⟩
    intro x hx
    rw [hfEq hx]
    simp [G]
  have hfsup : supNorm S f ≤ ENNReal.ofReal (2 * ‖w‖) :=
    ((supNorm_mono subset_closure f).trans le_self_add).trans hfc
  have hUsup : supNorm S u ≤ ENNReal.ofReal A * ENNReal.ofReal (2 * ‖w‖) := by
    have h := hSup 1 0 zero_lt_one le_rfl f u (hfsup.trans_lt ENNReal.ofReal_lt_top) hsol
    rw [div_one] at h
    exact h.trans (mul_le_mul' le_rfl hfsup)
  have hU : c2HolderNorm σ S u ≤ ENNReal.ofReal (B * (A + 1) * 2 * ‖w‖) := by
    have h := hEst 1 0 (by norm_num) (by norm_num) f u hff hsol hun
    have hprod : ENNReal.ofReal (B * (A + 1) * 2 * ‖w‖) =
        ENNReal.ofReal B * (ENNReal.ofReal A * ENNReal.ofReal (2 * ‖w‖) +
          ENNReal.ofReal (2 * ‖w‖)) := by
      rw [mul_assoc (B * (A + 1)) 2 ‖w‖, ENNReal.ofReal_mul (by positivity : 0 ≤ B * (A + 1)),
        ENNReal.ofReal_mul hB.le, ENNReal.ofReal_add hA.le zero_le_one, ENNReal.ofReal_one,
        mul_assoc, add_mul, one_mul]
    exact h.trans ((mul_le_mul' le_rfl (add_le_add hUsup hfc)).trans_eq hprod.symm)
  obtain ⟨z', hz', hz'Norm⟩ := exists_dirichletHolder_of_c2HolderNorm_lt_top hσ.le hS.1 hu huc hu0 hun
  have he : z' = z := dirichletHolder_ext hz'
  rw [he] at hz'Norm
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  simpa only [mul_assoc] using hz'Norm.trans (mul_le_mul_of_nonneg_left h hD)

end LatticeProb.Elliptic
