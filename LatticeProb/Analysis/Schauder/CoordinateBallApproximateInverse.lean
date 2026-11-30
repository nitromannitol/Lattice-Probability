import LatticeProb.Analysis.Elliptic.CompactHolderExtension
import LatticeProb.Analysis.Elliptic.EuclideanBallDomain
import LatticeProb.Analysis.Elliptic.FrozenCoefficientAbsorption
import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation
import LatticeProb.Analysis.Schauder.ApproximateBallDirichlet
import LatticeProb.Analysis.Schauder.EuclideanBallHolderNorm
import LatticeProb.Analysis.Schauder.SmallTerminalHeatAverage

/-!
# An approximate Dirichlet inverse in coordinate Hölder norms

Extend the data to a compact support fixed in advance. A common heat time
makes the residual small, and the Poisson correction preserves the
quantitative class and the zero boundary condition.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric MeasureTheory LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Euclidean.Lattice LatticeProb.Ishii
open scoped ENNReal Laplacian

variable {d : ℕ}
private abbrev Sphere := sphere (0 : Euc d) 1
private abbrev U := {x : Fin d → ℝ | radius x < 1}

/-- The heat potential and Poisson correction reduce the scalar Hölder residual to one quarter. -/
theorem exists_c2Holder_approximate_unitBall_inverse (hd : 1 ≤ d)
    {σ K M₀ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀)
    (hker : ∀ {x : Euc d}, ‖x‖ < 1 → ∀ ζ : Sphere (d := d),
      ‖iteratedFDeriv ℝ 3 (fun y => poissonKernel y ζ) x‖ ≤ K * ‖x - (ζ : Euc d)‖ ^ (-(d : ℝ) - 2))
    (hsphere : ∀ {x : Euc d}, ‖x‖ < 1 → ∀ η : Sphere (d := d),
      ‖x - (η : Euc d)‖ = 1 - ‖x‖ →
      (∫ ζ : Sphere (d := d), ‖(ζ : Euc d) - η‖ ^ (2 + σ) *
        ‖x - (ζ : Euc d)‖ ^ (-(d : ℝ) - 2) ∂(volume : Measure (Euc d)).toSphere) ≤
          M₀ * (1 - ‖x‖) ^ (σ - 1))
    {f : (Fin d → ℝ) → ℝ} (hf : c0HolderNorm σ (U (d := d)) f < ⊤) :
    ∃ u : (Fin d → ℝ) → ℝ, ContDiffOn ℝ 2 u U ∧ ContinuousOn u (closure U) ∧
      (∀ x ∈ frontier U, u x = 0) ∧ c2HolderNorm σ U u < ⊤ ∧
      c0HolderNorm σ U (laplacian u - f) ≤ ENNReal.ofReal (1 / 4 : ℝ) * c0HolderNorm σ U f := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  have hdomain : IsC2HolderDomain σ (U (d := d)) := isC2HolderDomain_euclidean_unitBall σ
  obtain ⟨R, C, _, hC, hExt⟩ := exists_compact_c0HolderNorm_extension hσ hσ' hdomain.2.2.1
  let S := e ⁻¹' closedBall 0 R
  have hS : IsCompact S := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  let ε := 1 / (16 * (C + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨T, hT, hTs⟩ := exists_heatAverage_abs_add_norm_fderiv_le (Nat.succ_le_iff.mp hd) hS hε
  obtain ⟨F, hF, hFs, hFeq, hFn⟩ := hExt hf
  let g := F ∘ e
  have hg : Continuous g := hF.comp e.continuous
  have hgs : tsupport g ⊆ S := by
    change tsupport (F ∘ e.toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage F e.toHomeomorph]
    exact preimage_mono hFs
  have hgc : HasCompactSupport g := hS.of_isClosed_subset (isClosed_tsupport g) hgs
  have hFbound : ENNReal.ofReal C * c0HolderNorm σ U f < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
  have hFfin := hFn.trans_lt hFbound
  let N := (c0HolderNorm σ U f).toReal
  let M := C * N
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := mul_nonneg hC hN
  have hFnReal : (c0HolderNorm σ univ F).toReal ≤ M := by
    have h := ENNReal.toReal_mono hFbound.ne hFn
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, M, N] using h
  have hSup (x : Euc d) : |g x| ≤ M :=
    (abs_le_supNorm_toReal_of_c0HolderNorm_lt_top hFfin (mem_univ (e x))).trans
      ((ENNReal.toReal_mono hFfin.ne le_self_add).trans hFnReal)
  have hInc (x y : Euc d) : |g (x - y) - g x| ≤ M * ‖y‖ ^ σ := by
    have h := abs_sub_le_holderSeminorm_toReal hFfin (mem_univ (e (x - y))) (mem_univ (e x))
    rw [← e.map_sub, radius_norm] at h
    change |F (e (x - y)) - F (e x)| ≤
      (holderSeminorm σ univ F).toReal * ‖e.symm (e (x - y - x))‖ ^ σ at h
    rw [e.symm_apply_apply, sub_sub_cancel_left, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((ENNReal.toReal_mono hFfin.ne le_add_self).trans hFnReal) (by positivity))
  obtain ⟨v, hv, hvc, hv0, hvEq, B, hB, hVB⟩ :=
    exists_approximate_unitBall_dirichlet hd hσ hσ' hK hM₀ hker hsphere hM hT
      hg hgc hSup hInc
  let u := v ∘ e.symm
  have hu : ContDiffOn ℝ 2 u U := hv.comp e.symm.contDiff.contDiffOn (by
    simpa only [radius_lt_one_eq_preimage_ball] using
      (mapsTo_preimage e.symm (ball (0 : Euc d) 1)))
  have huc : ContinuousOn u (closure U) := hvc.comp e.symm.continuous.continuousOn (by
    rw [closure_radius_lt_one_eq_preimage_closedBall]
    exact mapsTo_preimage _ _)
  have hu0 (x : Fin d → ℝ) (hx : x ∈ frontier U) : u x = 0 := by
    rw [frontier_radius_lt_one_eq_preimage_sphere] at hx
    exact hv0 _ hx
  have hun : c2HolderNorm σ U u < ⊤ :=
    c2HolderNorm_euclidean_unitBall_lt_top hσ.le (mul_nonneg hB hM) hv hVB
  let h := heatAverage T g
  let R₁ := h ∘ e.symm
  have hTs' (x : Euc d) : |h x| + ‖fderiv ℝ h x‖ ≤ ε * M := hTs hg hgs hSup x
  have hsupR (x : Fin d → ℝ) (_ : x ∈ U) : |R₁ x| ≤ ε * M :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hTs' (e.symm x))
  have hh : Differentiable ℝ h := by
    have hdif : ContDiffOn ℝ 1 h univ :=
      (contDiffOn_heatAverage_pos hg hgc).of_le (by simp) |>.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => hT)
    exact (contDiffOn_univ.mp hdif).differentiable one_ne_zero
  have hlip (x : Fin d → ℝ) (_ : x ∈ U) (y : Fin d → ℝ) (_ : y ∈ U) :
      |R₁ x - R₁ y| ≤ (ε * M) * radius (x - y) := by
    have he := (convex_univ : Convex ℝ (univ : Set (Euc d))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hh z) (fun z _ => (le_add_of_nonneg_left (abs_nonneg _)).trans (hTs' z))
      (mem_univ (e.symm y)) (mem_univ (e.symm x))
    rw [← e.symm.map_sub, ← radius_norm, Real.norm_eq_abs] at he
    exact he
  have hpow : 0 ≤ ε * M := mul_nonneg hε.le hM
  have hseminorm := holderSeminorm_le_of_abs_and_radius_lipschitz hσ hσ'
    (r := 1) zero_lt_one hpow hpow hsupR hlip
  simp only [Real.one_rpow, div_one, one_mul] at hseminorm
  have hrnorm : c0HolderNorm σ U R₁ ≤ ENNReal.ofReal (4 * ε * M) := by
    refine (add_le_add (supNorm_le_of_abs_bound hsupR) hseminorm).trans_eq ?_
    rw [← ENNReal.ofReal_add hpow (by positivity)]
    congr 1
    ring
  have heq : EqOn (laplacian u - f) (-R₁) U := by
    intro x hx
    have hx' : e.symm x ∈ ball (0 : Euc d) 1 := by
      change x ∈ {x : Fin d → ℝ | radius x < 1} at hx
      rw [radius_lt_one_eq_preimage_ball] at hx
      exact hx
    change laplacian (v ∘ e.symm) x - f x = -h (e.symm x)
    rw [laplacian_comp_euclideanSpace_equiv_symm, laplacianSum_eq_laplacian, hvEq _ hx']
    change F (e (e.symm x)) - h (e.symm x) - f x = _
    rw [e.apply_symm_apply, hFeq hx]
    ring
  refine ⟨u, hu, huc, hu0, hun, ?_⟩
  rw [c0HolderNorm_congr heq]
  have hneg : -R₁ = (-1 : ℝ) • R₁ := by ext x; simp
  rw [hneg, c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
  refine hrnorm.trans ?_
  have hcoeff : 4 * ε * C ≤ 1 / 4 := by
    dsimp [ε]
    have hC' : 0 < C + 1 := by positivity
    field_simp [hC'.ne']
    linarith
  have h : 4 * ε * M ≤ (1 / 4 : ℝ) * N := by
    rw [show 4 * ε * M = (4 * ε * C) * N by dsimp [M]; ring]
    exact mul_le_mul_of_nonneg_right hcoeff hN
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  dsimp only [N]
  rw [ENNReal.ofReal_toReal hf.ne]

end LatticeProb.Analysis.Schauder
