import LatticeProb.Analysis.Schauder.BallGradientHolder
import LatticeProb.Analysis.Schauder.HarmonicBallReproduction
import LatticeProb.Analysis.Schauder.HarmonicTaylorPolynomial
import LatticeProb.Analysis.Schauder.PoissonTaylorEstimate

/-!
# Hölder estimates for the Hessian of the Poisson integral

Subtract the harmonic quadratic Taylor approximation on the sphere.
The resulting third derivative estimate controls Hessian increments.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric MeasureTheory Filter LatticeProb.Ishii
open scoped Topology

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000

variable {d : ℕ}
private abbrev E := EuclideanSpace ℝ (Fin d)
private abbrev Sphere := sphere (0 : E (d := d)) 1

private noncomputable abbrev operatorNorm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) : ℝ := ‖L‖

/-- Hölder Hessians of the ambient datum give Hölder Hessians of its
Poisson integral, given the kernel derivative and sphere moment bounds. -/
theorem exists_norm_sub_hessian_poissonIntegral_le
    (hd : 1 ≤ d) {σ K M : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hker : ∀ {x : E (d := d)}, ‖x‖ < 1 → ∀ ζ : Sphere (d := d),
      ‖iteratedFDeriv ℝ 3 (fun y => poissonKernel y ζ) x‖ ≤
        K * ‖x - (ζ : E (d := d))‖ ^ (-(d : ℝ) - 2))
    (hsphere : ∀ {x : E (d := d)}, ‖x‖ < 1 → ∀ η : Sphere (d := d),
      ‖x - (η : E (d := d))‖ = 1 - ‖x‖ →
      (∫ ζ : Sphere (d := d), ‖(ζ : E (d := d)) - η‖ ^ (2 + σ) *
        ‖x - (ζ : E (d := d))‖ ^ (-(d : ℝ) - 2) ∂(volume : Measure (E (d := d))).toSphere) ≤
          M * (1 - ‖x‖) ^ (σ - 1))
    {f : E (d := d) → ℝ} (hf : ∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 f x)
    {H : ℝ} (hH : 0 ≤ H)
    (hinc : ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1,
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤ H * ‖x - y‖ ^ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1,
      ‖fderiv ℝ (fderiv ℝ (poissonIntegral f)) x -
        fderiv ℝ (fderiv ℝ (poissonIntegral f)) y‖ ≤ C * H * ‖x - y‖ ^ σ := by
  have hfc : ContinuousOn f (sphere 0 1) :=
    fun x hx => (hf x (sphere_subset_closedBall hx)).continuousAt.continuousWithinAt
  have hdim : 0 < Module.finrank ℝ (E (d := d)) := by
    simpa using (show 0 < d by omega)
  have hrem (η : Sphere (d := d)) : ∃ P : E (d := d) → ℝ, ContinuousOn P (sphere 0 1) ∧
      (∀ ζ : Sphere (d := d), |f ζ - P ζ| ≤ H * ‖(ζ : E (d := d)) - η‖ ^ (2 + σ)) ∧
      ∀ x : E (d := d), ‖x‖ < 1 → iteratedFDeriv ℝ 3 (poissonIntegral P) x = 0 := by
    obtain ⟨P, hP, hPs, hPh, hP₃⟩ := exists_harmonic_quadraticTaylor hdim f η
    have heq := poissonIntegral_eqOn_of_harmonicOnNhd hd hP.continuous.continuousOn
      (hPh.mono (subset_univ _))
    refine ⟨P, hP.continuous.continuousOn, ?_, ?_⟩
    · intro ζ
      rw [hPs ζ.property]
      exact abs_sub_quadraticTaylor_le (convex_closedBall (0 : E (d := d)) 1) hf hH hσ.le hinc
        (sphere_subset_closedBall η.property) (sphere_subset_closedBall ζ.property)
    · intro x hx
      have he : poissonIntegral P =ᶠ[𝓝 x] P := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with z hz
        exact heq hz
      rw [(he.iteratedFDeriv ℝ 3).eq_of_nhds]
      exact hP₃ x
  obtain ⟨C, hC, hCest⟩ := exists_norm_iteratedFDeriv_three_poissonIntegral_le_of_remainders hd
    hK hM hker hsphere hfc hH hrem hσ.le
  let F := fderiv ℝ (fderiv ℝ (poissonIntegral f))
  have hF₁ : ContDiffOn ℝ 2 (fderiv ℝ (poissonIntegral f)) (ball 0 1) :=
    (contDiffOn_poissonIntegral_infty hfc).fderiv_of_isOpen isOpen_ball (by simp)
  have hF : ContDiffOn ℝ 1 F (ball 0 1) := hF₁.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hgrad (z : E (d := d)) (hz : z ∈ ball 0 1) :
      operatorNorm (fderiv ℝ F z) ≤ (C * H) * (1 - ‖z‖) ^ (σ - 1) := by
    have h := hCest z (mem_ball_zero_iff.mp hz)
    rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at h
    exact h
  let B := C * (2 / σ + 2)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro x hx y hy
  have h := norm_sub_le_rpow_of_ball_gradient_bound hσ hσ' (mul_nonneg hC hH) hF hgrad hx hy
  refine h.trans_eq ?_
  dsimp [B]
  ring

end LatticeProb.Analysis.Schauder
