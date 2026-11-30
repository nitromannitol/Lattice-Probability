import LatticeProb.Analysis.HessianAndViscosityEstimates.PoissonBall
import LatticeProb.Analysis.HessianAndViscosityEstimates.ViscositySubharmonic
import LatticeProb.Analysis.PDE.Dirichlet.Maximum
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Reproduction of harmonic functions by the Poisson integral

Classical comparison on the unit ball identifies the normalized
Poisson integral with any harmonic function having its sphere values.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter Metric LatticeProb.Ishii InnerProductSpace
open scoped Topology Laplacian RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem laplacian_nonpos_of_contDiffAt_of_isLocalMax {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) : Δ f x ≤ 0 := by
  obtain ⟨r, hr, hd⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by norm_num))
  let χ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let F (y : E) := χ y * f y
  have hF : ContDiff ℝ 2 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport (χ : E → ℝ)
    · rw [χ.tsupport_eq] at hy
      exact χ.contDiffAt.mul (hd (closedBall_subset_ball (by dsimp [χ]; linarith) hy))
    · have hzero : F =ᶠ[𝓝 y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hy).mono fun w hw => by simp [F, hw]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have heq : F =ᶠ[𝓝 x] f :=
    (χ.eventuallyEq_one_of_mem_ball (mem_ball_self χ.rIn_pos)).mono fun y hy => by simp [F, hy]
  have hMax : IsLocalMax F x := hmax.congr heq.symm
  rw [← (laplacian_congr_nhds heq).eq_of_nhds]
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Finset.sum_nonpos fun i _ =>
    OAI.Analysis.PDE.Dirichlet.hessian_nonpos_of_localMax hF hMax (stdOrthonormalBasis ℝ E i)

/-- Two harmonic functions continuous up to the sphere obey their boundary ordering. -/
theorem le_of_harmonicOnNhd_unitBall_of_sphere_le [Nontrivial E] {u v : E → ℝ}
    (hu : ContinuousOn u (closedBall 0 1)) (hv : ContinuousOn v (closedBall 0 1))
    (huh : HarmonicOnNhd u (ball 0 1)) (hvh : HarmonicOnNhd v (ball 0 1))
    (hb : ∀ x ∈ sphere 0 1, u x ≤ v x) :
    ∀ x ∈ ball 0 1, u x ≤ v x := by
  intro x hx
  by_contra hn
  have hpos : 0 < u x - v x := sub_pos.mpr (lt_of_not_ge hn)
  let ε := (u x - v x) / 2
  have hε : 0 < ε := half_pos hpos
  let Q : E → ℝ := fun y => ‖y‖ ^ 2
  let F : E → ℝ := (u - v + ε • Q) - fun _ => ε
  have hQ : ContDiff ℝ 2 Q := contDiff_norm_sq ℝ
  have hF : ContinuousOn F (closedBall 0 1) :=
    ((hu.sub hv).add (hQ.continuous.const_smul ε).continuousOn).sub continuousOn_const
  have hFx : 0 < F x := by
    change 0 < u x - v x + ε * ‖x‖ ^ 2 - ε
    have h := mul_nonneg hε.le (sq_nonneg ‖x‖)
    dsimp [ε] at *
    linarith
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨x, ball_subset_closedBall hx⟩ hF
  have hypos : 0 < F y := hFx.trans_le (hmax (ball_subset_closedBall hx))
  have hyb : y ∈ ball (0 : E) 1 := by
    rcases (mem_closedBall_zero_iff.mp hy).lt_or_eq with hlt | he
    · exact mem_ball_zero_iff.mpr hlt
    · have hle := hb y (mem_sphere_zero_iff_norm.mpr he)
      change 0 < u y - v y + ε * ‖y‖ ^ 2 - ε at hypos
      rw [he, one_pow, mul_one] at hypos
      linarith
  have hymax : IsLocalMax F y := hmax.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds hyb) ball_subset_closedBall)
  have hu₂ := (huh y hyb).1
  have hv₂ := (hvh y hyb).1
  have hεQ : ContDiffAt ℝ 2 (ε • Q) y := (hQ.const_smul ε).contDiffAt
  have hF₂ : ContDiffAt ℝ 2 F y := ((hu₂.sub hv₂).add hεQ).sub contDiffAt_const
  have hle := laplacian_nonpos_of_contDiffAt_of_isLocalMax hF₂ hymax
  have huΔ : Δ u y = 0 := (huh y hyb).2.eq_of_nhds
  have hvΔ : Δ v y = 0 := (hvh y hyb).2.eq_of_nhds
  change (Laplacian.laplacian ((fun z => u z - v z + (ε • Q) z) - fun _ => ε) : E → ℝ)
    y ≤ 0 at hle
  rw [((hu₂.sub hv₂).add hεQ).laplacian_sub contDiffAt_const] at hle
  change Δ ((fun z => u z - v z) + ε • Q) y - Δ (fun _ : E => ε) y ≤ 0 at hle
  rw [(hu₂.sub hv₂).laplacian_add hεQ] at hle
  change Δ (u - v) y + Δ (ε • Q) y - Δ (fun _ : E => ε) y ≤ 0 at hle
  rw [hu₂.laplacian_sub hv₂,
    show Q = (fun y : E => ‖y‖ ^ 2) from rfl, laplacian_smul_norm_sq, huΔ, hvΔ, laplacian_const] at hle
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  simp only [Pi.zero_apply, sub_zero, zero_add] at hle
  exact (not_lt_of_ge hle) (mul_pos hε (mul_pos (by norm_num) hd))

/-- The unit-ball Poisson integral reproduces harmonic functions continuous up to the sphere. -/
theorem poissonIntegral_eqOn_of_harmonicOnNhd {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closedBall 0 1)) (hh : HarmonicOnNhd f (ball 0 1)) :
    EqOn (poissonIntegral f) f (ball 0 1) := by
  classical
  let E₀ := EuclideanSpace ℝ (Fin d)
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let F : E₀ → ℝ := piecewise (ball 0 1) (poissonIntegral f) f
  have hf' := hf.mono sphere_subset_closedBall
  have hFc : ContinuousOn F (closedBall 0 1) := continuousOn_piecewise_poissonIntegral hd hf'
  have hEq : EqOn F (poissonIntegral f) (ball (0 : E₀) 1) :=
    fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hF : HarmonicOnNhd F (ball 0 1) := by
    intro x hx
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ ball (0 : E₀) 1 := isOpen_ball.mem_nhds hx
    apply (harmonicAt_congr_nhds (hmem.mono fun y hy => hEq hy)).mpr
    exact harmonicOnNhd_poissonIntegral f hf' x hx
  have hb : EqOn F f (sphere (0 : E₀) 1) := by
    intro x hx
    apply piecewise_eq_of_notMem
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]
    exact lt_irrefl _
  intro x hx
  rw [← hEq hx]
  exact le_antisymm
    (le_of_harmonicOnNhd_unitBall_of_sphere_le hFc hf hF hh (fun _ hy => (hb hy).le) x hx)
    (le_of_harmonicOnNhd_unitBall_of_sphere_le hf hFc hh hF (fun _ hy => (hb hy).ge) x hx)

end LatticeProb.Analysis.Schauder
