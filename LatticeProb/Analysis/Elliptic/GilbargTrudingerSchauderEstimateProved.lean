import LatticeProb.Analysis.Elliptic.BoundaryLiftBoundedTrace
import LatticeProb.Analysis.Elliptic.WholeSpaceHolderInterpolation
import LatticeProb.Analysis.Schauder.BoundarySchauderEstimate
import LatticeProb.Analysis.Schauder.GlobalDirichletSchauder
import LatticeProb.Analysis.Schauder.HalfSpaceLaplacianEstimate
import LatticeProb.Analysis.Schauder.InteriorSchauderEstimate

/-!
# The Dirichlet Schauder estimate

Patch the whole-space and flat-boundary estimates on a finite cover
of the closure of the domain.
-/

namespace LatticeProb.Elliptic

open Set HolderExtension LatticeProb.Analysis.Schauder
open scoped ENNReal

/-- Gilbarg–Trudinger Theorem 6.6 for the operator and data in the frozen statement. -/
theorem gilbargTrudingerSchauderEstimate_holds : LatticeProb.External.GilbargTrudingerSchauderEstimate := by
  apply gilbargTrudingerSchauderEstimate_of_normalized
  intro d hd σ hσ hσ' U hU M hM
  have hinterp (ε : ℝ) (hε : 0 < ε) (B : ℝ) (hB : 0 ≤ B) :
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (v : (Fin d → ℝ) → ℝ) (b : Fin d → (Fin d → ℝ) → ℝ) (c : (Fin d → ℝ) → ℝ),
          ContDiff ℝ 2 v → c2HolderNorm σ univ v < ⊤ →
          (∀ j, c0HolderNorm σ univ (b j) ≤ ENNReal.ofReal B) →
          c0HolderNorm σ univ c ≤ ENNReal.ofReal B →
          c0HolderNorm σ univ ((∑ j, b j * partialDeriv j v) + c * v) ≤
            ENNReal.ofReal C * supNorm univ v + ENNReal.ofReal ε * c2HolderNorm σ univ v := by
    have hI (α : ℝ) (hα : 0 < α) :=
      exists_c0HolderNorm_lower_order_le_of_univ (by omega : 0 < d) hσ hσ' hα
    obtain ⟨C, hC, hest⟩ := exists_c0HolderNorm_linear_lower_order_le
      (S := (univ : Set (Fin d → ℝ))) hε hB (σ := σ) (fun α hα => by
        obtain ⟨A, hA, ha⟩ := hI α hα
        exact ⟨A, hA, fun h => ha (contDiffOn_univ.mp h)⟩)
    refine ⟨C, hC, ?_⟩
    intro v b c hv hvn hb hc
    exact hest (v := v) b c hv.contDiffOn hvn hb hc
  obtain ⟨Cflat, hCflat, hflat⟩ := exists_c2HolderNorm_halfSpace_le_of_bounded_trace_lifts
    (d := d) hσ hσ' (exists_boundaryLift_of_bounded_laplacian_trace (d := d) hσ hσ')
  apply exists_c2HolderNorm_dirichlet_le_of_local hσ hσ' hU M
  intro p hp
  by_cases hpU : p ∈ U
  · exact exists_c2HolderNorm_interior_ball_le hd hσ hσ' hinterp hU hpU hM
  · have hfront : p ∈ frontier U := by
      rw [hU.1.frontier_eq]
      exact ⟨hp, hpU⟩
    exact exists_c2HolderNorm_boundary_ball_le hd hσ hσ' ⟨Cflat, hCflat, hflat⟩ hU hfront hM

end LatticeProb.Elliptic
