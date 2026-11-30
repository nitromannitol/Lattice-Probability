import LatticeProb.Analysis.Schauder.HeatPotentialEquation
import LatticeProb.Analysis.Schauder.HeatPotentialHolder
import LatticeProb.Analysis.Schauder.PoissonBallHolder
import LatticeProb.Analysis.Schauder.CoordinateLaplacian

/-!
# A particular solution on the unit ball with a small heat residual

The Poisson integral cancels the boundary values of the heat potential.
The remaining right-hand side is the datum minus its terminal heat average.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric MeasureTheory Filter LatticeProb.Ishii
open scoped Laplacian Topology

variable {d : ℕ}
private abbrev Sphere := sphere (0 : Euc d) 1

private theorem norm_sub_sub_le {F : Type*} [NormedAddCommGroup F]
    (a b c d : F) {X Y : ℝ} (h₁ : ‖a - c‖ ≤ X) (h₂ : ‖d - b‖ ≤ Y) :
    ‖(a - b) - (c - d)‖ ≤ X + Y := by
  rw [show (a - b) - (c - d) = (a - c) + (d - b) by abel]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- A regular Dirichlet solution for the datum minus its terminal heat
average, using the unit-sphere kernel estimates. -/
theorem exists_approximate_unitBall_dirichlet
    (hd : 1 ≤ d) {σ K M₀ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀)
    (hker : ∀ {x : Euc d}, ‖x‖ < 1 → ∀ ζ : Sphere (d := d),
      ‖iteratedFDeriv ℝ 3 (fun y => poissonKernel y ζ) x‖ ≤ K * ‖x - (ζ : Euc d)‖ ^ (-(d : ℝ) - 2))
    (hsphere : ∀ {x : Euc d}, ‖x‖ < 1 → ∀ η : Sphere (d := d),
      ‖x - (η : Euc d)‖ = 1 - ‖x‖ →
      (∫ ζ : Sphere (d := d), ‖(ζ : Euc d) - η‖ ^ (2 + σ) *
        ‖x - (ζ : Euc d)‖ ^ (-(d : ℝ) - 2) ∂(volume : Measure (Euc d)).toSphere) ≤
          M₀ * (1 - ‖x‖) ^ (σ - 1))
    {H M T : ℝ} (hH : 0 ≤ H) (hT : 0 < T) {f : Euc d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hM : ∀ x, |f x| ≤ M)
    (hinc : ∀ x y, |f (x - y) - f x| ≤ H * ‖y‖ ^ σ) :
    ∃ u : Euc d → ℝ, ContDiffOn ℝ 2 u (ball 0 1) ∧ ContinuousOn u (closedBall 0 1) ∧
      (∀ x ∈ sphere 0 1, u x = 0) ∧
      (∀ x ∈ ball 0 1, Δ u x = f x - heatAverage T f x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * H * ‖x - y‖ ^ σ := by
  classical
  let V := heatPotential T f
  have hV : ContDiff ℝ 2 V := (contDiff_two_heatPotential hσ hσ'.le hH hT hf hfc hM hinc).1
  obtain ⟨A, hA, hAV⟩ := exists_abs_sub_hessian_heatPotential_le (d := d) hσ hσ'
  let D (x : Euc d) := fderiv ℝ (fderiv ℝ V) x
  have hD (x y : Euc d) : ‖D x - D y‖ ≤ A * H * ‖x - y‖ ^ σ := by
    let R := A * H * ‖x - y‖ ^ σ
    have hR : 0 ≤ R := by dsimp [R]; positivity
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hR
    intro a ha
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hR
    intro b hb
    simpa only [sub_apply, Real.norm_eq_abs, D, V, R] using
      hAV hH hT hf hfc hM hinc a b ha.le hb.le x y
  have hD₂ (x y : Euc d) : ‖iteratedFDeriv ℝ 2 V x - iteratedFDeriv ℝ 2 V y‖ ≤
      A * H * ‖x - y‖ ^ σ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    simp only [sub_apply, iteratedFDeriv_two_apply, Fin.prod_univ_two]
    have h := ((D x - D y) (m 0)).le_opNorm (m 1)
    change ‖fderiv ℝ (fderiv ℝ V) x (m 0) (m 1) -
      fderiv ℝ (fderiv ℝ V) y (m 0) (m 1)‖ ≤ _ at h
    rw [← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right
      (((D x - D y).le_opNorm (m 0)).trans
        (mul_le_mul_of_nonneg_right (hD x y) (norm_nonneg _))) (norm_nonneg _))
  obtain ⟨B, hB, hBV⟩ := exists_norm_sub_hessian_poissonIntegral_le hd hσ hσ' hK hM₀ hker hsphere
    (fun _ _ => hV.contDiffAt) (mul_nonneg hA hH) (fun x _ y _ => hD₂ x y)
  let W := piecewise (ball 0 1) (poissonIntegral V) V
  let u := W - V
  have hWc : ContinuousOn W (closedBall 0 1) :=
    continuousOn_piecewise_poissonIntegral hd hV.continuous.continuousOn
  have hWV : EqOn W (poissonIntegral V) (ball 0 1) :=
    fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hW₂ : ContDiffOn ℝ 2 W (ball 0 1) :=
    (contDiffOn_congr (fun _ hx => hWV hx)).mpr ((contDiffOn_poissonIntegral_infty
      hV.continuous.continuousOn).of_le (by simp))
  refine ⟨u, hW₂.sub hV.contDiffOn, hWc.sub hV.continuous.continuousOn, ?_, ?_, ?_⟩
  · intro x hx
    have hxb : x ∉ ball (0 : Euc d) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]
      exact lt_irrefl _
    have hWx : W x = V x := piecewise_eq_of_notMem _ _ _ hxb
    change W x - V x = 0
    rw [hWx, sub_self]
  · intro x hx
    have he : W =ᶠ[𝓝 x] poissonIntegral V := eventually_of_mem (isOpen_ball.mem_nhds hx) hWV
    have hWΔ : Δ W x = 0 := ((InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds).trans
      ((harmonicOnNhd_poissonIntegral V hV.continuous.continuousOn x hx).2.eq_of_nhds)
    have hVΔ := laplacianSum_heatPotential hσ hσ'.le hH hT hf hfc hM hinc x
    rw [laplacianSum_eq_laplacian] at hVΔ
    change Δ (W - V) x = _
    rw [(hW₂.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_sub hV.contDiffAt, hWΔ, hVΔ]
    ring
  · have hu₂ (x : Euc d) (hx : x ∈ ball 0 1) :
        fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ (poissonIntegral V)) x - D x := by
      have he : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ W - fderiv ℝ V := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        exact fderiv_sub ((hW₂.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num))
          (hV.differentiable (by norm_num) y)
      have hw : W =ᶠ[𝓝 x] poissonIntegral V := eventually_of_mem (isOpen_ball.mem_nhds hx) hWV
      rw [he.fderiv_eq, fderiv_sub
        ((hW₂.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
          |>.differentiableAt one_ne_zero)
        ((hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x),
        hw.fderiv.fderiv_eq]
    refine ⟨B * A + A, by positivity, ?_⟩
    intro x hx y hy
    rw [hu₂ x hx, hu₂ y hy]
    let E (z : Euc d) := fderiv ℝ (fderiv ℝ (poissonIntegral V)) z
    change ‖(E x - D x) - (E y - D y)‖ ≤ _
    refine (norm_sub_sub_le (E x) (D x) (E y) (D y) (hBV x hx y hy) (hD y x)).trans_eq ?_
    rw [norm_sub_rev y x]
    ring

end LatticeProb.Analysis.Schauder
