import LatticeProb.Analysis.Schauder.HeatPotentialDerivatives
import LatticeProb.Analysis.Schauder.HeatTimeSplit

/-!
# Hölder increments of the heat-potential Hessian

The second and third heat-kernel derivative bounds control the two
parts of the time integral on either side of the squared separation.
-/

namespace LatticeProb.Analysis.Schauder

open Set MeasureTheory

variable {d : ℕ}

private theorem integrableOn_apply_and_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (P : F →L[ℝ] ℝ) {J : Set ℝ} {q : ℝ → F}
    (hq : IntegrableOn q J) : IntegrableOn (fun t => P (q t)) J ∧
      P (∫ t in J, q t) = ∫ t in J, P (q t) :=
  ⟨P.integrable_comp hq, (P.integral_comp_comm hq).symm⟩

private theorem hessian_heatPotential_integral {σ H M T : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hH : 0 ≤ H) (hT : 0 < T) {f : Euc d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hM : ∀ x, |f x| ≤ M)
    (hinc : ∀ x y, |f (x - y) - f x| ≤ H * ‖y‖ ^ σ) (w a b : Euc d) :
    IntegrableOn (fun t => fderiv ℝ (fderiv ℝ (heatAverage t f)) w a b) (Ioo 0 T) ∧
      fderiv ℝ (fderiv ℝ (heatPotential T f)) w a b =
        ∫ t in Ioo 0 T, fderiv ℝ (fderiv ℝ (heatAverage t f)) w a b := by
  let P : (Euc d →L[ℝ] Euc d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (Euc d →L[ℝ] ℝ) a)
  have hq := integrableOn_fderiv_fderiv_heatAverage (T := T) hσ hσ' hH hf hfc hM hinc w
  have hp := integrableOn_apply_and_integral P hq
  constructor
  · exact hp.1
  · change P (fderiv ℝ (fderiv ℝ (heatPotential T f)) w) = _
    rw [(contDiff_two_heatPotential hσ hσ' hH hT hf hfc hM hinc).2 w]
    exact hp.2

set_option maxHeartbeats 400000 in
/-- The finite-time heat potential has Hölder second directional derivatives. -/
theorem exists_abs_sub_hessian_heatPotential_le {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H M T : ℝ}, 0 ≤ H → 0 < T → ∀ {f : Euc d → ℝ},
      Continuous f → HasCompactSupport f → (∀ x, |f x| ≤ M) →
      (∀ x y, |f (x - y) - f x| ≤ H * ‖y‖ ^ σ) →
      ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ∀ x y,
        |fderiv ℝ (fderiv ℝ (heatPotential T f)) x a b -
          fderiv ℝ (fderiv ℝ (heatPotential T f)) y a b| ≤ C * H * ‖x - y‖ ^ σ := by
  obtain ⟨B, hB, hthree⟩ := exists_abs_dirDeriv_three_heatAverage_le_of_holder (d := d)
  let A : ℝ := 32 * 2 ^ ((d : ℝ) / 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨4 * A / σ + 2 * B / (1 - σ), by positivity, ?_⟩
  intro H M T hH hT f hf hfc hM hinc a b ha hb x y
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hσ.ne']
  let z := ‖x - y‖
  have hz : 0 < z := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let J := Ioo (0 : ℝ) T
  let D (w : Euc d) (t : ℝ) := fderiv ℝ (fderiv ℝ (heatAverage t f)) w a b
  let g (t : ℝ) := D x t - D y t
  have hDInt (w : Euc d) : IntegrableOn (D w) J :=
    (hessian_heatPotential_integral hσ hσ'.le hH hT hf hfc hM hinc w a b).1
  have hgI : IntegrableOn g J := (hDInt x).sub (hDInt y)
  have hrep (w : Euc d) : fderiv ℝ (fderiv ℝ (heatPotential T f)) w a b = ∫ t in J, D w t := by
    exact (hessian_heatPotential_integral hσ hσ'.le hH hT hf hfc hM hinc w a b).2
  have hCont (t : ℝ) (ht : 0 < t) : ContDiff ℝ 3 (heatAverage t f) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_heatAverage_pos hf hfc).of_le (by simp) |>.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)
  have hdir (t : ℝ) (ht : 0 < t) (w : Euc d) : D w t =
      dirDeriv a (dirDeriv b (heatAverage t f)) w := by
    change fderiv ℝ (fderiv ℝ (heatAverage t f)) w a b = _
    rw [dirDeriv_dirDeriv_eq_fderiv_fderiv ((hCont t ht).of_le (by norm_num))]
  have hsmall (t : ℝ) (ht : t ∈ J) : |g t| ≤ (2 * A * H) * t ^ (σ / 2 - 1) := by
    have hD (w : Euc d) : |D w t| ≤ A * H * t ^ (σ / 2 - 1) := by
      rw [hdir t ht.1 w]
      exact abs_dirDeriv_two_heatAverage_le_of_holder hσ.le hσ'.le hH ht.1 hf hfc hM hinc w ha hb
    have h := abs_sub (D x t) (D y t)
    dsimp only [g]
    linarith [hD x, hD y]
  have hlarge (t : ℝ) (ht : t ∈ Ioo (z ^ 2) T) :
      |g t| ≤ (B * H) * z * t ^ ((σ - 3) / 2) := by
    have ht₀ : 0 < t := (sq_nonneg z).trans_lt ht.1
    let F := dirDeriv a (dirDeriv b (heatAverage t f))
    have hF : ContDiff ℝ 1 F := contDiff_dirDeriv_of_contDiff
      (contDiff_dirDeriv_of_contDiff (hCont t ht₀) b) a
    have hgrad (w : Euc d) : ‖fderiv ℝ F w‖ ≤ (B * H) * t ^ ((σ - 3) / 2) := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro v hv
      rw [Real.norm_eq_abs]
      exact hthree hσ.le hσ'.le hH ht₀ hf hfc hM hinc w v a b hv.le ha hb
    have h := (convex_univ : Convex ℝ (univ : Set (Euc d))).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hF.differentiable one_ne_zero w) (fun w _ => hgrad w) (mem_univ y) (mem_univ x)
    dsimp only [g]
    rw [hdir t ht₀ x, hdir t ht₀ y]
    simpa only [Real.norm_eq_abs, mul_right_comm (B * H)] using h
  rw [hrep, hrep, ← integral_sub (hDInt x) (hDInt y)]
  refine (abs_integral_Ioo_le_of_heat_split hσ hσ' (by positivity) (by positivity)
    hz hT hgI hsmall hlarge).trans_eq ?_
  dsimp only [z]
  ring

end LatticeProb.Analysis.Schauder
