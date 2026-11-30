import LatticeProb.Analysis.Schauder.SmoothKernelIntegral

/-!
# Derivatives of the Poisson integral

Inside the ball, the normalizing sphere mass is fixed and the derivatives
are obtained by integrating the differentiated Poisson kernel.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric MeasureTheory LatticeProb.Ishii

variable {d : ℕ}
private abbrev E := EuclideanSpace ℝ (Fin d)

/-- The Poisson kernel is smooth jointly off the diagonal. -/
theorem contDiffOn_poissonKernel_infty :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E (d := d) × E (d := d) => poissonKernel p.1 p.2)
      {p | p.1 ≠ p.2} := by
  intro p hp
  have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  apply ContDiffAt.contDiffWithinAt
  exact (contDiff_const.sub (contDiff_fst.norm_sq (𝕜 := ℝ))).contDiffAt.div
    (((contDiff_fst.sub contDiff_snd).contDiffAt.norm ℝ hne).pow d)
    (pow_ne_zero d (norm_ne_zero_iff.mpr hne))

private noncomputable abbrev sphereMeasure : Measure (sphere (0 : E (d := d)) 1) :=
  (volume : Measure (E (d := d))).toSphere

private theorem ball_sphere_off_diagonal (x : E (d := d)) (hx : x ∈ ball 0 1)
    (a : sphere (0 : E (d := d)) 1) :
    (x, (a : E (d := d))) ∈ {p : E (d := d) × E (d := d) | p.1 ≠ p.2} := by
  intro hxa
  exact (mem_ball_zero_iff.mp hx).ne
    (by rw [show x = (a : E (d := d)) from hxa, norm_eq_of_mem_sphere a])

private theorem poissonIntegral_eq_normalized_kernel (f : E (d := d) → ℝ) :
    poissonIntegral f = fun x =>
      ∫ a : sphere (0 : E (d := d)) 1,
        (((sphereMeasure (d := d)).real univ)⁻¹ * f a) • poissonKernel x a ∂sphereMeasure := by
  funext x
  rw [poissonIntegral, average_eq]
  change ((sphereMeasure (d := d)).real univ)⁻¹ •
    (∫ a : sphere (0 : E (d := d)) 1, poissonKernel x a * f a ∂sphereMeasure) = _
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with a
  simp only [smul_eq_mul]
  ring

/-- The iterated derivative of the normalized Poisson integral. -/
theorem iteratedFDeriv_poissonIntegral {f : E (d := d) → ℝ} (hf : ContinuousOn f (sphere 0 1))
    (k : ℕ) {x : E (d := d)} (hx : ‖x‖ < 1) :
    iteratedFDeriv ℝ k (poissonIntegral f) x =
      ((volume : Measure (E (d := d))).toSphere.real univ)⁻¹ •
        ∫ ζ : sphere (0 : E (d := d)) 1, f ζ •
          iteratedFDeriv ℝ k (fun y => poissonKernel y ζ) x
            ∂((volume : Measure (E (d := d))).toSphere) := by
  have hg : Continuous (fun a : sphere (0 : E (d := d)) 1 =>
      ((sphereMeasure (d := d)).real univ)⁻¹ * f a) :=
    continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp hf)
  rw [poissonIntegral_eq_normalized_kernel, iteratedFDeriv_integral_smul_kernel (ν := sphereMeasure)
    (isOpen_ne_fun continuous_fst continuous_snd) contDiffOn_poissonKernel_infty
    isOpen_ball continuous_subtype_val ball_sphere_off_diagonal hg k (mem_ball_zero_iff.mpr hx)]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with a
  exact (smul_smul ((sphereMeasure (d := d)).real univ)⁻¹ (f a) _).symm

/-- The Poisson integral is smooth on the open ball. -/
theorem contDiffOn_poissonIntegral_infty {f : E (d := d) → ℝ}
    (hf : ContinuousOn f (sphere 0 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (poissonIntegral f) (ball 0 1) := by
  rw [poissonIntegral_eq_normalized_kernel]
  exact contDiffOn_integral_smul_kernel (ν := sphereMeasure)
    (isOpen_ne_fun continuous_fst continuous_snd) contDiffOn_poissonKernel_infty
    isOpen_ball continuous_subtype_val ball_sphere_off_diagonal
    (continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp hf))

/-- A point in the unit ball has a radial nearest point on the unit sphere. -/
theorem exists_norm_sub_sphere_eq_one_sub_norm (hd : 1 ≤ d) {x : E (d := d)}
    (hx : ‖x‖ < 1) :
    ∃ η : sphere (0 : E (d := d)) 1, ‖x - (η : E (d := d))‖ = 1 - ‖x‖ := by
  by_cases h : x = 0
  · subst x
    let e := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    refine ⟨⟨e, mem_sphere_zero_iff_norm.mpr he⟩, ?_⟩
    simpa only [zero_sub, norm_neg, norm_zero, sub_zero] using he
  · let r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr h
    let y := r⁻¹ • x
    have hy : ‖y‖ = 1 := by
      change ‖r⁻¹ • x‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ hr.ne'
    refine ⟨⟨y, mem_sphere_zero_iff_norm.mpr hy⟩, ?_⟩
    have he : x - y = (1 - r⁻¹) • x := by simp [y, sub_smul]
    have hcoef : 1 - r⁻¹ ≤ 0 := by
      rw [sub_nonpos, one_le_inv₀ hr]
      exact hx.le
    change ‖x - y‖ = 1 - r
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonpos hcoef]
    change -(1 - r⁻¹) * r = 1 - r
    field_simp
    ring

end LatticeProb.Analysis.Schauder
