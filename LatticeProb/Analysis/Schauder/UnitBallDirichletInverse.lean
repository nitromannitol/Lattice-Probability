import LatticeProb.Analysis.Elliptic.ApproximateLinearInverse
import LatticeProb.Analysis.Elliptic.DirichletLaplacianAPriori
import LatticeProb.Analysis.Schauder.CoordinateBallApproximateInverse

/-!
# The Dirichlet Laplacian inverse on the unit ball

The approximate inverse reduces the residual in Hölder norm. The
a priori estimate makes the range closed, giving an exact solution.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter LatticeProb.Elliptic LatticeProb.Euclidean.Lattice LatticeProb.Ishii
open MeasureTheory Metric
open scoped ENNReal Topology

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000

variable {d : ℕ}
private abbrev Sphere := sphere (0 : Euc d) 1
private abbrev U := {x : Fin d → ℝ | radius x < 1}

/-- The unit-ball Laplacian is onto the scalar Hölder data space. -/
theorem surjective_dirichletLaplacian_euclidean_unitBall
    (hSchauder : LatticeProb.External.GilbargTrudingerSchauderEstimate) (hd : 2 ≤ d)
    {σ K M : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hker : ∀ {x : Euc d}, ‖x‖ < 1 → ∀ ζ : Sphere (d := d),
      ‖iteratedFDeriv ℝ 3 (fun y => poissonKernel y ζ) x‖ ≤ K * ‖x - (ζ : Euc d)‖ ^ (-(d : ℝ) - 2))
    (hsphere : ∀ {x : Euc d}, ‖x‖ < 1 → ∀ η : Sphere (d := d),
      ‖x - (η : Euc d)‖ = 1 - ‖x‖ →
      (∫ ζ : Sphere (d := d), ‖(ζ : Euc d) - η‖ ^ (2 + σ) *
        ‖x - (ζ : Euc d)‖ ^ (-(d : ℝ) - 2) ∂(volume : Measure (Euc d)).toSphere) ≤
          M * (1 - ‖x‖) ^ (σ - 1)) :
    Function.Surjective (dirichletLaplacian σ
      ((isC2HolderDomain_euclidean_unitBall (d := d) σ).1)) := by
  let hU : IsC2HolderDomain σ (U (d := d)) := isC2HolderDomain_euclidean_unitBall σ
  let : CompleteSpace (dirichletHolderSubmodule σ hU.1) := completeSpace_dirichletHolder σ hU.1
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_norm_dirichletLaplacian hSchauder hd hσ hσ' hU
  let L := dirichletLaplacian σ hU.1
  apply surjective_of_norm_le_and_residual_half L hC hbound
  intro F
  let f := ambientValue F.1.1
  have hfeq (x : U (d := d)) : F.1.1 x = f x := (ambientValue_coe (⇑F.1.1) x).symm
  have hf := c0HolderNorm_le_of_holderData F hfeq
  have hff := hf.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨u, hu, huc, hu0, hun, hres⟩ :=
    exists_c2Holder_approximate_unitBall_inverse (show 1 ≤ d by omega) hσ hσ' hK hM hker hsphere hff
  obtain ⟨z, hzu, _⟩ := exists_dirichletHolder_of_c2HolderNorm_lt_top hσ.le hU.1 hu huc hu0 hun
  refine ⟨z, ?_⟩
  have hΔ (x : U (d := d)) : (L z).1.1 x = laplacian u x := by
    have he : dirichletHolderValue z =ᶠ[𝓝 (x : Fin d → ℝ)] u := by
      filter_upwards [hU.1.mem_nhds x.property] with y hy
      exact hzu (subset_closure hy)
    rw [dirichletLaplacian_apply_val]
    simp only [laplacian, secondPartial, (he.iteratedFDeriv ℝ 2).eq_of_nhds]
  have hval (x : U (d := d)) : (F - L z).1.1 x = (f - laplacian u) x := by
    change F.1.1 x - (L z).1.1 x = _
    rw [hfeq x, hΔ x]
    rfl
  have hneg : f - laplacian u = (-1 : ℝ) • (laplacian u - f) := by
    ext x
    simp [sub_eq_add_neg, add_comm]
  have hRes : c0HolderNorm σ U (f - laplacian u) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ‖F‖) := by
    rw [hneg, c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    refine hres.trans ((mul_le_mul' le_rfl hf).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hN := norm_holderData_le_c0HolderNorm hσ.le (F - L z) hval (hRes.trans_lt ENNReal.ofReal_lt_top)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRes
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact hN.trans h

end LatticeProb.Analysis.Schauder
