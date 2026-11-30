import LatticeProb.Analysis.Elliptic.BoundaryLiftDerivatives
import LatticeProb.Analysis.Elliptic.BoundaryLiftDatum
import LatticeProb.Analysis.Elliptic.HolderTrace
import LatticeProb.Analysis.Elliptic.BoundaryLiftRemainderJets
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# Estimates for the unlocalized flat lift

Restrict the lift with independent height and spatial parameters to the
actual height of a half-space point. Its jets are controlled by the
quadratic remainder and the bounded value of the projected datum.
-/

namespace LatticeProb.Elliptic

open Set MeasureTheory HolderExtension
open scoped Topology

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- The jets of the raw lift up to height two, with constants independent of the datum. -/
theorem exists_boundaryLift_physical_jets (n : Fin d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {η : E (d := d) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηs : tsupport η ⊆ Metric.closedBall 0 1) (hηm : ∫ z, η z = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E (d := d) → ℝ} (_hg : Continuous g) {H : ℝ} (_hH : 0 ≤ H),
      (∀ x, |g x| ≤ H) → (∀ x y, |g x - g y| ≤ H * ‖x - y‖ ^ σ) →
      let F : E (d := d) → ℝ := fun x => ∫ z, boundaryLiftKernel η (x n, x - z) * g z
      ContDiffOn ℝ 3 F (halfSpace n) ∧
        ∀ x ∈ halfSpace n, x n ≤ 2 →
          |F x| ≤ C * H * (x n) ^ 2 ∧
          ‖iteratedFDeriv ℝ 1 F x‖ ≤ C * H * x n ∧
          ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * H ∧
          (∀ i j, |secondPartial i j F x - (if i = n ∧ j = n then g x else 0)| ≤
            C * H * (x n) ^ σ) ∧
          ‖iteratedFDeriv ℝ 3 F x‖ ≤ C * H * (x n) ^ (σ - 1) := by
  obtain ⟨C₀, hC₀, hR₀⟩ := exists_norm_iteratedFDeriv_boundaryLift_sub_quadratic_le
    volume hη hηs hηm hσ 0
  obtain ⟨C₁, hC₁, hR₁⟩ := exists_norm_iteratedFDeriv_boundaryLift_sub_quadratic_le
    volume hη hηs hηm hσ 1
  obtain ⟨C₂, hC₂, hR₂⟩ := exists_norm_iteratedFDeriv_boundaryLift_sub_quadratic_le
    volume hη hηs hηm hσ 2
  obtain ⟨C₃, hC₃, hR₃⟩ := exists_norm_iteratedFDeriv_boundaryLift_sub_quadratic_le
    volume hη hηs hηm hσ 3
  let C := 1 + 2 * C₀ + 2 * C₁ + 2 * C₂ + C₃
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g hg H hH hgM hgH
  let U : Set (ℝ × E (d := d)) := {p | 0 < p.1}
  let Q : ℝ × E (d := d) → ℝ := fun p => ∫ z, boundaryLiftKernel η (p.1, p.2 - z) * g z
  let F : E (d := d) → ℝ := Q ∘ boundaryLiftParameter n
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q U :=
    contDiffOn_integral_boundaryLiftKernel_comp_sub_mul volume hη hηs hg
  have hUF : MapsTo (boundaryLiftParameter n) (halfSpace n) U := fun _ hx => hx
  have hF : ContDiffOn ℝ 3 F (halfSpace n) :=
    (hQ.of_le (by simp)).comp (boundaryLiftParameter n).contDiff.contDiffOn hUF
  refine ⟨hF, ?_⟩
  intro x hx hx₂
  let s := x n
  have hs : 0 < s := hx
  have hs₂ : s ≤ 2 := hx₂
  have hf := hF.contDiffAt ((isOpen_lt continuous_const (continuous_apply n)).mem_nhds hx)
  have hrpow : s ^ σ ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow hs.le hs₂ hσ.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ'.le
      _ = _ := Real.rpow_one _
  have hbound (k : ℕ) (A : ℝ)
      (hA : ‖iteratedFDeriv ℝ k (fun p : ℝ × E (d := d) => Q p - p.1 ^ 2 / 2 * g x)
        (s, x)‖ ≤ A) :
      ‖iteratedFDeriv ℝ k (F - g x • normalQuadratic n) x‖ ≤ A := by
    let J : ℝ × E (d := d) → ℝ := fun p => Q p - p.1 ^ 2 / 2 * g x
    have hJ : ContDiffOn ℝ k J U := (hQ.of_le (by simp)).sub
      ((contDiff_fst.pow 2 |>.div_const 2 |>.mul contDiff_const).contDiffOn)
    have hj : J ∘ boundaryLiftParameter n = F - g x • normalQuadratic n := by
      funext y
      change Q (y n, y) - (y n) ^ 2 / 2 * g x =
        Q (y n, y) - g x * ((y n) ^ 2 / 2)
      rw [mul_comm]
    rw [← hj]
    exact (norm_iteratedFDeriv_comp_le_of_opNorm_le_one (boundaryLiftParameter n)
      (norm_boundaryLiftParameter_le n) hU hJ (hUF hx)).trans hA
  have h0 := hbound 0 _ (hR₀ hg hH hgH s hs x)
  have h1 := hbound 1 _ (hR₁ hg hH hgH s hs x)
  have h2 := hbound 2 _ (hR₂ hg hH hgH s hs x)
  have h3 := hbound 3 _ (hR₃ hg hH hgH s hs x)
  rw [show (2 + σ - (0 : ℕ) : ℝ) = σ + 2 by norm_num; ring,
    Real.rpow_add hs, Real.rpow_two] at h0
  rw [show (2 + σ - (1 : ℕ) : ℝ) = σ + 1 by norm_num; ring,
    Real.rpow_add hs, Real.rpow_one] at h1
  rw [show (2 + σ - (2 : ℕ) : ℝ) = σ by norm_num] at h2
  rw [show (2 + σ - (3 : ℕ) : ℝ) = σ - 1 by norm_num; ring] at h3
  have hn₀ := (norm_iteratedFDeriv_le_add_normalQuadratic hf n (g x) (k := 0) (by decide)).trans
    (add_le_add h0 le_rfl)
  have hq₀ : 0 ≤ normalQuadratic n x := by unfold normalQuadratic; positivity
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hq₀, normalQuadratic] at hn₀
  have hn₁ := (norm_iteratedFDeriv_le_add_normalQuadratic hf n (g x) (k := 1) (by decide)).trans
    (add_le_add h1 le_rfl)
  have hn₂ := (norm_iteratedFDeriv_le_add_normalQuadratic hf n (g x) (k := 2) (by decide)).trans
    (add_le_add h2 le_rfl)
  have hn₃ := (norm_iteratedFDeriv_le_add_normalQuadratic hf n (g x) (k := 3) le_rfl).trans
    (add_le_add h3 le_rfl)
  rw [iteratedFDeriv_three_normalQuadratic, norm_zero, mul_zero, add_zero] at hn₃
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hn₀.trans ?_
    change C₀ * H * (s ^ σ * s ^ 2) + |g x| * (s ^ 2 / 2) ≤ C * H * s ^ 2
    calc
      _ ≤ C₀ * H * (2 * s ^ 2) + H * (s ^ 2 / 2) := add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow (sq_nonneg s))
          (mul_nonneg hC₀ hH))
        (mul_le_mul_of_nonneg_right (hgM x) (by positivity))
      _ = (2 * C₀ + 1 / 2) * H * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 2 * C₀ + 1 / 2 ≤ C by dsimp [C]; linarith) hH) (sq_nonneg s)
  · refine hn₁.trans ?_
    have hq : ‖iteratedFDeriv ℝ 1 (normalQuadratic n) x‖ ≤ s := by
      simpa only [s, abs_of_pos (show 0 < x n from hx)] using norm_iteratedFDeriv_one_normalQuadratic_le n x
    calc
      _ ≤ C₁ * H * (2 * s) + H * s := add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow hs.le)
          (mul_nonneg hC₁ hH))
        (mul_le_mul (hgM x) hq (norm_nonneg _) hH)
      _ = (2 * C₁ + 1) * H * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 2 * C₁ + 1 ≤ C by dsimp [C]; linarith) hH) hs.le
  · refine hn₂.trans ?_
    calc
      _ ≤ C₂ * H * 2 + H * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hrpow (mul_nonneg hC₂ hH))
        (mul_le_mul (hgM x) (norm_iteratedFDeriv_two_normalQuadratic_le n x) (norm_nonneg _) hH)
      _ = (2 * C₂ + 1) * H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (show 2 * C₂ + 1 ≤ C by dsimp [C]; linarith) hH
  · intro i j
    exact ((abs_secondPartial_sub_normal_trace_le hf n i j (g x)).trans h2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show C₂ ≤ C by dsimp [C]; linarith) hH) (Real.rpow_nonneg hs.le _))
  · exact hn₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show C₃ ≤ C by dsimp [C]; linarith) hH) (Real.rpow_nonneg hs.le _))

end LatticeProb.Elliptic
