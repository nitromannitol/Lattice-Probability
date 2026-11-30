import LatticeProb.Analysis.Schauder.CompactConvolutionDerivative
import LatticeProb.Analysis.Schauder.HessianHeatAverage
import LatticeProb.Analysis.Schauder.KernelHolderMoment
import LatticeProb.Analysis.Schauder.KernelThirdMeanZero

/-!
# Hölder estimate for the Hessian of a compactly supported function

Split the heat averages at the squared separation of the evaluation points.
On the shorter time interval use the second kernel derivative bound, and on
the longer interval differentiate the convolution once in space.
-/

namespace LatticeProb.Analysis.Schauder

open MeasureTheory Filter Set

noncomputable section

variable {d : ℕ}

private theorem abs_sub_le_of_fderiv_bound {F : Euc d → ℝ} (hF : Differentiable ℝ F)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x v, ‖v‖ = 1 → |fderiv ℝ F x v| ≤ C) (x y : Euc d) :
    |F x - F y| ≤ C * ‖x - y‖ := by
  have hnorm (x : Euc d) : ‖fderiv ℝ F x‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hC fun v hv => by
      simpa only [Real.norm_eq_abs] using h x v hv
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set (Euc d))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hF z) (fun z _ => hnorm z) (mem_univ y) (mem_univ x)

private theorem abs_integral_mul_comp_sub_le {K g : Euc d → ℝ}
    (hK : Integrable K) {M : ℝ} (hg : ∀ x, |g x| ≤ M) (x : Euc d) :
    |∫ y, K y * g (x - y)| ≤ M * ∫ y, |K y| := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hK.abs.const_mul M)
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg (x - y)) (abs_nonneg _)

private theorem abs_hessianHeatAverage_one_sub_le {u : Euc d → ℝ}
    (hu : BoundedDerivs 2 u) (huc : HasCompactSupport u) (a b : Euc d) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ x, |dirDeriv a (dirDeriv b u) x| ≤ M) (x y : Euc d) :
    |hessianHeatAverage u a b 1 x - hessianHeatAverage u a b 1 y| ≤
      2 ^ ((d : ℝ) / 2) * M * ‖x - y‖ := by
  have hK : ContDiff ℝ 1 (heatKernel d 1) := (contDiff_heatKernel 1).of_le (by simp)
  let g := dirDeriv a (dirDeriv b u)
  have hgc : Continuous g := ((hu.dirDeriv b).dirDeriv a).continuous
  have hcompact : HasCompactSupport g := hasCompactSupport_dirDeriv (hasCompactSupport_dirDeriv huc b) a
  unfold hessianHeatAverage
  apply abs_sub_le_of_fderiv_bound
    (fun z => (hasFDerivAt_integral_comp_sub_mul_of_hasCompactSupport hK hgc hcompact z).differentiableAt)
    (by positivity)
  intro z v hv
  rw [fderiv_integral_comp_sub_mul_apply_of_hasCompactSupport hK hgc hcompact]
  refine (abs_integral_mul_comp_sub_le (integrable_dirDeriv_heatKernel one_pos v) hbound z).trans ?_
  have h := integral_abs_dirDeriv_heatKernel_le (d := d) one_pos v
  rw [hv, mul_one, Real.sqrt_one, div_one] at h
  rw [mul_comm (2 ^ ((d : ℝ) / 2)) M]
  exact mul_le_mul_of_nonneg_left h hM

/-- The Hessian entries of a compactly supported `C²` function have a Hölder bound
in terms of the supremum of the function and the Hölder seminorm of its Laplacian. -/
theorem exists_abs_sub_dirDeriv_two_le_of_holder_laplacian
    (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Euc d → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ M H : ℝ, 0 ≤ M → 0 ≤ H → (∀ x, |u x| ≤ M) →
      (∀ x y, |laplacianSum u (x - y) - laplacianSum u x| ≤ H * ‖y‖ ^ σ) →
      ∀ (a b : Euc d), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ∀ x y : Euc d,
        |dirDeriv a (dirDeriv b u) x - dirDeriv a (dirDeriv b u) y| ≤
          C * (M + H) * ‖x - y‖ ^ σ := by
  obtain ⟨K, hK, hmoment⟩ :=
    exists_integrable_abs_integral_dirDeriv_three_heatKernel_mul_sub_le (d := d)
  let P : ℝ := (2 ^ ((d : ℝ) / 2) + 1) + 32 * 2 ^ ((d : ℝ) / 2) / (σ / 2)
  let Q : ℝ := 4 * (32 * 2 ^ ((d : ℝ) / 2)) / σ + 2 * K / (1 - σ) +
    2 ^ ((d : ℝ) / 2) * P
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Q + 2 * P, by positivity, ?_⟩
  intro u hu huc M H hM hH huM hinc a b ha hb x y
  have hw := boundedDerivs_of_hasCompactSupport hu huc
  have hpoint (z : Euc d) : |dirDeriv a (dirDeriv b u) z| ≤ P * (M + H) := by
    refine (abs_dirDeriv_two_le_of_holder_laplacian hu huc hσ hσ'.le hM hH huM hinc ha hb z).trans ?_
    dsimp [P]
    have hcoeff : 0 ≤ 32 * (2 : ℝ) ^ ((d : ℝ) / 2) / (σ / 2) := by positivity
    rw [show 32 * (2 : ℝ) ^ ((d : ℝ) / 2) * H / (σ / 2) =
      (32 * (2 : ℝ) ^ ((d : ℝ) / 2) / (σ / 2)) * H by ring]
    have h1 := mul_le_mul_of_nonneg_left (show M ≤ M + H by linarith)
      (by positivity : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) + 1)
    have h2 := mul_le_mul_of_nonneg_left (show H ≤ M + H by linarith) hcoeff
    exact (add_le_add h1 h2).trans_eq (by ring)
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hσ.ne']
  let δ := ‖x - y‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hMH : 0 ≤ M + H := add_nonneg hM hH
  by_cases hδ' : δ ≤ 1
  · obtain ⟨hg, N, hN⟩ := continuous_and_exists_abs_le_laplacianSum hw
    let g := laplacianSum u
    have hgc : HasCompactSupport g := huc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_laplacianSum_subset u)
    let A := 32 * (2 : ℝ) ^ ((d : ℝ) / 2) * H
    let B := K * H
    let C₁ := (2 : ℝ) ^ ((d : ℝ) / 2) * (P * (M + H))
    let D (t : ℝ) (z : Euc d) := ∫ w, dirDeriv a (dirDeriv b (heatKernel d t)) w * g (z - w)
    have hsmall (z : Euc d) (t : ℝ) (ht : 0 < t) : |D t z| ≤ A * t ^ (σ / 2 - 1) :=
      abs_integral_dirDeriv_two_mul_comp_sub_le_of_holder hσ.le hσ'.le hH ht hg hN hinc z ha hb
    have hlarge (t : ℝ) (ht : 0 < t) : |D t x - D t y| ≤ B * δ * t ^ ((σ - 1) / 2 - 1) := by
      have hs : ContDiff ℝ (⊤ : ℕ∞) (heatKernel d t) := (contDiff_heatKernel t).of_le le_top
      have hKt : ContDiff ℝ 1 (dirDeriv a (dirDeriv b (heatKernel d t))) :=
        (contDiff_dirDeriv (contDiff_dirDeriv hs b) a).of_le (by simp)
      have hpow : (σ - 3) / 2 = (σ - 1) / 2 - 1 := by ring
      have hLip : |D t x - D t y| ≤ (B * t ^ ((σ - 3) / 2)) * δ := by
        apply abs_sub_le_of_fderiv_bound
          (fun z => (hasFDerivAt_integral_comp_sub_mul_of_hasCompactSupport hKt hg hgc z).differentiableAt)
          (by positivity)
        intro z v hv
        change |fderiv ℝ (fun z => ∫ w, dirDeriv a (dirDeriv b (heatKernel d t)) w * g (z - w)) z v| ≤ _
        rw [fderiv_integral_comp_sub_mul_apply_of_hasCompactSupport hKt hg hgc]
        have hi := integrable_dirDeriv_three_heatKernel ht v a b
        have hmean := integral_dirDeriv_three_heatKernel ht v a b
        change |∫ w, dirDeriv v (dirDeriv a (dirDeriv b (heatKernel d t))) w * g (z - w)| ≤ _
        rw [integral_mul_comp_sub_eq_integral_mul_increment hi hmean hg hN]
        exact (hmoment σ t hσ.le hσ'.le ht g hg H hH z (hinc z) v a b hv.le ha hb).2
      simpa only [hpow, mul_right_comm B] using hLip
    have hfinal : |hessianHeatAverage u a b 1 x - hessianHeatAverage u a b 1 y| ≤ C₁ * δ :=
      abs_hessianHeatAverage_one_sub_le hw huc a b (by positivity) hpoint x y
    have hnear := abs_sub_limit_le_of_heat_bounds hσ hσ' hδ hδ' (by positivity : 0 ≤ C₁)
      (fun _ ht => hasDerivAt_hessianHeatAverage hw a b x ht)
      (fun _ ht => hasDerivAt_hessianHeatAverage hw a b y ht)
      (tendsto_hessianHeatAverage hw a b x) (tendsto_hessianHeatAverage hw a b y)
      (fun t ht => hsmall x t ht.1) (fun t ht => hsmall y t ht.1)
      (fun t ht => hlarge t ((sq_nonneg δ).trans_lt ht.1)) (by positivity : 0 ≤ B) hfinal
    refine hnear.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hδ.le _))
    dsimp [A, B, C₁, Q]
    have h1 : 0 ≤ 4 * (32 * (2 : ℝ) ^ ((d : ℝ) / 2)) / σ := by positivity
    have h2 : 0 ≤ 2 * K / (1 - σ) := by positivity
    have h4 : 0 ≤ 2 * P := by positivity
    have hbound1 := mul_le_mul_of_nonneg_left (show H ≤ M + H by linarith) h1
    have hbound2 := mul_le_mul_of_nonneg_left (show H ≤ M + H by linarith) h2
    rw [show 4 * (32 * (2 : ℝ) ^ ((d : ℝ) / 2) * H) / σ =
      (4 * (32 * (2 : ℝ) ^ ((d : ℝ) / 2)) / σ) * H by ring,
      show 2 * (K * H) / (1 - σ) = (2 * K / (1 - σ)) * H by ring,
      ← mul_assoc ((2 : ℝ) ^ ((d : ℝ) / 2)) P]
    simp only [add_mul]
    exact (add_le_add (add_le_add hbound1 hbound2) le_rfl).trans (le_add_of_nonneg_right
      (mul_nonneg h4 hMH))
  · have hpow : 1 ≤ δ ^ σ := Real.one_le_rpow (le_of_not_ge hδ') hσ.le
    calc
      _ ≤ |dirDeriv a (dirDeriv b u) x| + |dirDeriv a (dirDeriv b u) y| := abs_sub _ _
      _ ≤ P * (M + H) + P * (M + H) := add_le_add (hpoint x) (hpoint y)
      _ = 2 * P * (M + H) := by ring
      _ ≤ (Q + 2 * P) * (M + H) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ) hMH
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

end
end LatticeProb.Analysis.Schauder
