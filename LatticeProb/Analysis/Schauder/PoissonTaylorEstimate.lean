import LatticeProb.Analysis.Schauder.PoissonIntegralDerivatives

/-!
# The Poisson derivative estimate from boundary Taylor remainders

A harmonic quadratic with the same approximation on the sphere has zero
third derivative. Subtract its boundary values before estimating the
integral of the third derivative of the Poisson kernel.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric MeasureTheory Filter LatticeProb.Ishii

variable {d : ℕ}
private abbrev E := EuclideanSpace ℝ (Fin d)
private abbrev Sphere := sphere (0 : E (d := d)) 1
private noncomputable abbrev ν : Measure (Sphere (d := d)) :=
  (volume : Measure (E (d := d))).toSphere

set_option maxHeartbeats 1500000 in
/-- The kernel and sphere moment bounds control the third derivative of a
Poisson integral whose boundary data admit harmonic quadratic approximations. -/
theorem exists_norm_iteratedFDeriv_three_poissonIntegral_le_of_remainders
    (hd : 1 ≤ d) {σ K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hker : ∀ {x : E (d := d)}, ‖x‖ < 1 → ∀ ζ : Sphere (d := d),
      ‖iteratedFDeriv ℝ 3 (fun y => poissonKernel y ζ) x‖ ≤
        K * ‖x - (ζ : E (d := d))‖ ^ (-(d : ℝ) - 2))
    (hsphere : ∀ {x : E (d := d)}, ‖x‖ < 1 → ∀ η : Sphere (d := d),
      ‖x - (η : E (d := d))‖ = 1 - ‖x‖ →
      (∫ ζ : Sphere (d := d), ‖(ζ : E (d := d)) - η‖ ^ (2 + σ) *
        ‖x - (ζ : E (d := d))‖ ^ (-(d : ℝ) - 2) ∂ν) ≤ M * (1 - ‖x‖) ^ (σ - 1))
    {f : E (d := d) → ℝ} (hf : ContinuousOn f (sphere 0 1)) {H : ℝ} (hH : 0 ≤ H)
    (hrem : ∀ η : Sphere (d := d), ∃ P : E (d := d) → ℝ, ContinuousOn P (sphere 0 1) ∧
      (∀ ζ : Sphere (d := d), |f ζ - P ζ| ≤ H * ‖(ζ : E (d := d)) - η‖ ^ (2 + σ)) ∧
      ∀ x : E (d := d), ‖x‖ < 1 → iteratedFDeriv ℝ 3 (poissonIntegral P) x = 0)
    (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E (d := d), ‖x‖ < 1 →
      ‖iteratedFDeriv ℝ 3 (poissonIntegral f) x‖ ≤ C * H * (1 - ‖x‖) ^ (σ - 1) := by
  let c := ((ν (d := d)).real univ)⁻¹
  refine ⟨|c| * K * M, by positivity, ?_⟩
  intro x hx
  obtain ⟨η, hη⟩ := exists_norm_sub_sphere_eq_one_sub_norm hd hx
  obtain ⟨P, hP, hPerr, hP₃⟩ := hrem η
  let A (ζ : Sphere (d := d)) := iteratedFDeriv ℝ 3 (fun y => poissonKernel y ζ) x
  have hxζ (ζ : Sphere (d := d)) : x ≠ (ζ : E (d := d)) := by
    intro heq
    rw [heq, norm_eq_of_mem_sphere ζ] at hx
    exact (lt_irrefl _ hx)
  let D : Set (E (d := d) × E (d := d)) := {p | p.1 ≠ p.2}
  have hD : IsOpen D := isOpen_ne_fun continuous_fst continuous_snd
  let G (p : E (d := d) × E (d := d)) := iteratedFDeriv ℝ 3 (fun y => poissonKernel y p.2) p.1
  have hkerDeriv : ContDiffOn ℝ (⊤ : ℕ∞) G D :=
    contDiffOn_iteratedFDeriv_kernel hD (contDiffOn_poissonKernel_infty (d := d)) 3
  have hA : Continuous A := by
    let p (ζ : Sphere (d := d)) : E (d := d) × E (d := d) := (x, ζ)
    have hp : Continuous p := continuous_const.prodMk continuous_subtype_val
    have hpD (ζ : Sphere (d := d)) : p ζ ∈ D := hxζ ζ
    change Continuous (G ∘ p)
    exact ContinuousOn.comp_continuous (g := G) (f := p) (s := D) hkerDeriv.continuousOn hp hpD
  have hf' : Continuous (fun ζ : Sphere (d := d) => f ζ) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  have hP' : Continuous (fun ζ : Sphere (d := d) => P ζ) :=
    continuousOn_iff_continuous_domRestrict.mp hP
  have hi₁ : Integrable (fun ζ : Sphere (d := d) => f ζ • A ζ) ν :=
    (hf'.smul hA).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun ζ : Sphere (d := d) => P ζ • A ζ) ν :=
    (hP'.smul hA).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : iteratedFDeriv ℝ 3 (poissonIntegral f) x =
      c • ∫ ζ : Sphere (d := d), (f ζ - P ζ) • A ζ ∂ν := by
    have hf₃ : iteratedFDeriv ℝ 3 (poissonIntegral f) x =
        c • ∫ ζ : Sphere (d := d), f ζ • A ζ ∂ν :=
      iteratedFDeriv_poissonIntegral hf 3 hx
    have hp₃ : iteratedFDeriv ℝ 3 (poissonIntegral P) x =
        c • ∫ ζ : Sphere (d := d), P ζ • A ζ ∂ν :=
      iteratedFDeriv_poissonIntegral hP 3 hx
    calc
      _ = iteratedFDeriv ℝ 3 (poissonIntegral f) x -
          iteratedFDeriv ℝ 3 (poissonIntegral P) x := by rw [hP₃ x hx, sub_zero]
      _ = c • (∫ ζ : Sphere (d := d), f ζ • A ζ ∂ν) -
          c • (∫ ζ : Sphere (d := d), P ζ • A ζ ∂ν) := by rw [hf₃, hp₃]
      _ = _ := by
        rw [← smul_sub, ← integral_sub hi₁ hi₂]
        congr 1
        apply integral_congr_ae
        filter_upwards with ζ
        exact (sub_smul (f ζ) (P ζ) (A ζ)).symm
  let W (ζ : Sphere (d := d)) := ‖(ζ : E (d := d)) - η‖ ^ (2 + σ) *
    ‖x - (ζ : E (d := d))‖ ^ (-(d : ℝ) - 2)
  have hW : Continuous W := by
    apply Continuous.mul
    · exact (Real.continuous_rpow_const (by linarith : 0 ≤ 2 + σ)).comp
        ((continuous_subtype_val.sub continuous_const).norm)
    · refine (continuous_const.sub continuous_subtype_val).norm.rpow_const ?_
      intro ζ
      exact Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hxζ ζ)))
  have hiW : Integrable W ν :=
    hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : ‖∫ ζ : Sphere (d := d), (f ζ - P ζ) • A ζ ∂ν‖ ≤
      H * K * (M * (1 - ‖x‖) ^ (σ - 1)) := by
    calc
      _ ≤ ∫ ζ : Sphere (d := d), (H * K) * W ζ ∂ν := by
        refine norm_integral_le_of_norm_le (hiW.const_mul _) (Eventually.of_forall fun ζ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul (hPerr ζ) (hker hx ζ) (norm_nonneg _)
          (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq ?_
        dsimp only [W]
        ring
      _ = (H * K) * ∫ ζ : Sphere (d := d), W ζ ∂ν := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsphere hx η hη) (mul_nonneg hH hK)
  rw [he, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hI (abs_nonneg _)).trans_eq (by ring)

end LatticeProb.Analysis.Schauder
