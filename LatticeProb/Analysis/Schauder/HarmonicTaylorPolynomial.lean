import LatticeProb.Analysis.Schauder.HolderTaylorRemainder
import LatticeProb.Analysis.HessianAndViscosityEstimates.ViscositySubharmonic

/-!
# Harmonic quadratic Taylor approximations on the sphere

Subtract a multiple of the squared radius minus one from a quadratic.
This removes its constant Laplacian and preserves all its values on the
unit sphere.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric InnerProductSpace LatticeProb.Ishii
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem contDiff_quadraticTaylor (f : E → ℝ) (p : E) :
    ContDiff ℝ (⊤ : ℕ∞) (quadraticTaylor f p) := by
  have hh : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E => (fderiv ℝ (fderiv ℝ f) p) (x - p) (x - p)) := by fun_prop
  have he (x : E) : iteratedFDeriv ℝ 2 f p (fun _ => x - p) =
      fderiv ℝ (fderiv ℝ f) p (x - p) (x - p) := by rw [iteratedFDeriv_two_apply]
  unfold quadraticTaylor
  simp_rw [he]
  fun_prop

omit [FiniteDimensional ℝ E] in
private theorem fderiv_quadraticTaylor (f : E → ℝ) (p : E) :
    fderiv ℝ (quadraticTaylor f p) = fun x =>
      fderiv ℝ f p +
        (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ f) p (x - p) +
          (fderiv ℝ (fderiv ℝ f) p).flip (x - p)) := by
  funext x
  let b := fderiv ℝ (fderiv ℝ f) p
  have hsub' : HasFDerivAt (fun y : E => y - p) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
  have h1 := (fderiv ℝ f p).hasFDerivAt.comp x hsub'
  have h2 := (b.hasFDerivAt.comp x hsub').clm_apply hsub'
  have h := (h1.const_add (f p)).add (h2.const_mul (1 / 2 : ℝ))
  have he : quadraticTaylor f p =
      (fun y => f p + fderiv ℝ f p (y - p)) +
        (fun y => (1 / 2 : ℝ) * b (y - p) (y - p)) := by
    funext y
    simp only [quadraticTaylor, Pi.add_apply, iteratedFDeriv_two_apply, b]
  rw [he]
  simpa only [Pi.add_apply, ContinuousLinearMap.comp_id, Function.comp_apply, b] using h.fderiv

omit [FiniteDimensional ℝ E] in
private theorem fderiv_fderiv_quadraticTaylor (f : E → ℝ) (p : E) :
    fderiv ℝ (fderiv ℝ (quadraticTaylor f p)) =
      fun _ => (1 / 2 : ℝ) •
        (fderiv ℝ (fderiv ℝ f) p + (fderiv ℝ (fderiv ℝ f) p).flip) := by
  rw [fderiv_quadraticTaylor]
  funext x
  let b := fderiv ℝ (fderiv ℝ f) p
  have hsub' : HasFDerivAt (fun y : E => y - p) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
  have h₁ := b.hasFDerivAt.comp x hsub'
  have h₂ := (b.flip).hasFDerivAt.comp x hsub'
  have h := ((h₁.add h₂).const_smul (1 / 2 : ℝ)).const_add (fderiv ℝ f p)
  simpa only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.comp_id, b] using h.fderiv

omit [FiniteDimensional ℝ E] in
private theorem iteratedFDeriv_three_eq_zero_of_constant_hessian {q : E → ℝ}
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : fderiv ℝ (fderiv ℝ q) = fun _ => B) (x : E) :
    iteratedFDeriv ℝ 3 q x = 0 := by
  have hconst : iteratedFDeriv ℝ 2 q = fun _ => iteratedFDeriv ℝ 2 q 0 := by
    funext y
    apply ContinuousMultilinearMap.ext
    intro m
    simp only [iteratedFDeriv_two_apply, hB]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [iteratedFDeriv_succ_apply_left (n := 2), hconst, fderiv_const_apply]
  simp

/-- A quadratic Taylor polynomial can be made harmonic while preserving its
values on the unit sphere. Its third derivative vanishes everywhere. -/
theorem exists_harmonic_quadraticTaylor (hd : 0 < Module.finrank ℝ E) (f : E → ℝ) (p : E) :
    ∃ P : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) P ∧
      EqOn P (quadraticTaylor f p) (sphere 0 1) ∧
      HarmonicOnNhd P univ ∧ ∀ x, iteratedFDeriv ℝ 3 P x = 0 := by
  let q := quadraticTaylor f p
  let κ : ℝ := 2 * Module.finrank ℝ E
  have hκ : 0 < κ := by dsimp [κ]; exact mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  let L : ℝ := Δ q 0
  let c := L / κ
  let Q : E → ℝ := fun x => ‖x‖ ^ 2
  let P : E → ℝ := (q - c • Q) + fun _ => c
  have hq := contDiff_quadraticTaylor f p
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_norm_sq ℝ
  have hQc : ContDiff ℝ (⊤ : ℕ∞) (c • Q) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => c • Q x)
    exact hQ.const_smul c
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := (hq.sub hQc).add contDiff_const
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro x hx
    have h : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    simp [P, Q, q, h]
  · have hqΔ (x : E) : Δ q x = L := by
      dsimp only [L]
      simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply,
        q, fderiv_fderiv_quadraticTaylor]
    have hPΔ (x : E) : Δ P x = 0 := by
      have hq₂ : ContDiffAt ℝ 2 q x := hq.contDiffAt.of_le (by simp)
      have hQ₂ : ContDiffAt ℝ 2 Q x := hQ.contDiffAt.of_le (by simp)
      have hQc₂ : ContDiffAt ℝ 2 (c • Q) x := hQc.contDiffAt.of_le (by simp)
      change Δ ((fun y : E => q y - (c • Q) y) + fun _ : E => c) x = 0
      rw [(hq₂.sub hQc₂).laplacian_add contDiffAt_const]
      change Δ (q - c • Q) x + Δ (fun _ : E => c) x = 0
      rw [hq₂.laplacian_sub hQc₂, laplacian_smul c hQ₂, hqΔ]
      rw [show Q = (fun x : E => ‖x‖ ^ 2) from rfl, laplacian_norm_sq, laplacian_const]
      change L - c * κ + 0 = 0
      rw [add_zero, show c = L / κ from rfl, div_mul_cancel₀ _ hκ.ne', sub_self]
    intro x _
    exact ⟨hP.contDiffAt.of_le (by simp), Filter.Eventually.of_forall hPΔ⟩
  · have hQ' : fderiv ℝ Q = fun x => (2 : ℝ) • innerSL ℝ x := by
      funext x
      simpa only [Q, two_nsmul, two_smul] using fderiv_norm_sq_apply x
    let I : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    have hQ'' : fderiv ℝ (fderiv ℝ Q) = fun _ =>
        (2 : ℝ) • I := by
      rw [hQ']
      funext x
      rw [fderiv_fun_const_smul (innerSL ℝ).differentiableAt, ContinuousLinearMap.fderiv]
    have hP' : fderiv ℝ P = fderiv ℝ q - c • fderiv ℝ Q := by
      funext x
      have hq' : DifferentiableAt ℝ q x := hq.differentiable (by simp) x
      have hQ' : DifferentiableAt ℝ Q x := hQ.differentiable (by simp) x
      have hp : HasFDerivAt P (fderiv ℝ q x - c • fderiv ℝ Q x) x :=
        (hq'.hasFDerivAt.sub (hQ'.hasFDerivAt.const_smul c)).add_const c
      exact hp.fderiv
    have hP'' : fderiv ℝ (fderiv ℝ P) = fderiv ℝ (fderiv ℝ q) - c • fderiv ℝ (fderiv ℝ Q) := by
      rw [hP']
      funext x
      have hq' : DifferentiableAt ℝ (fderiv ℝ q) x := (hq.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
      have hQ₁ : DifferentiableAt ℝ (fderiv ℝ Q) x := (hQ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
      exact (hq'.hasFDerivAt.sub (hQ₁.hasFDerivAt.const_smul c)).fderiv
    rw [show q = quadraticTaylor f p from rfl, fderiv_fderiv_quadraticTaylor, hQ''] at hP''
    let B : E →L[ℝ] E →L[ℝ] ℝ :=
      (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ f) p + (fderiv ℝ (fderiv ℝ f) p).flip) -
        c • ((2 : ℝ) • I)
    have hB : fderiv ℝ (fderiv ℝ P) = fun _ => B := hP''
    exact fun x => iteratedFDeriv_three_eq_zero_of_constant_hessian hB x

end LatticeProb.Analysis.Schauder
