import LatticeProb.Analysis.Schauder.HeatPotentialDerivatives
import LatticeProb.Analysis.Schauder.HeatAverageDeriv
import LatticeProb.Analysis.Schauder.HeatApproxId
import LatticeProb.Analysis.Schauder.HeatEquation

/-!
# The equation of a finite-time heat potential

The heat equation and the approximate identity identify the Laplacian
as the terminal heat average minus the original datum.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

variable {d : ℕ}

private theorem integrableOn_apply_and_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (P : F →L[ℝ] ℝ) {J : Set ℝ} {q : ℝ → F}
    (hq : IntegrableOn q J) : IntegrableOn (fun t => P (q t)) J ∧
      P (∫ t in J, q t) = ∫ t in J, P (q t) :=
  ⟨P.integrable_comp hq, (P.integral_comp_comm hq).symm⟩

private noncomputable def hessianTrace :
    (Euc d →L[ℝ] Euc d →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d,
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
      (ContinuousLinearMap.apply ℝ (Euc d →L[ℝ] ℝ) (EuclideanSpace.single i 1))

private theorem laplacianSum_eq_hessianTrace (u : Euc d → ℝ) (x : Euc d) :
    laplacianSum u x = hessianTrace (fderiv ℝ (fderiv ℝ u) x) := by
  simp only [laplacianSum, hessianTrace, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private theorem hasDerivAt_heatAverage_eq_laplacian {t : ℝ} (ht : 0 < t)
    {f : Euc d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : Euc d) :
    HasDerivAt (fun s => heatAverage s f x) (laplacianSum (heatAverage t f) x) t := by
  have hk : ContDiff ℝ (⊤ : ℕ∞) (heatKernel d t) := (contDiff_heatKernel t).of_le le_top
  have ha : ContDiff ℝ 2 (heatAverage t f) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_heatAverage_pos hf hfc).of_le (by simp) |>.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)
  have hlap : laplacianSum (heatAverage t f) x =
      ∫ y, laplacianSum (heatKernel d t) y * f (x - y) := by
    rw [laplacianSum_eq_sum_dirDeriv_of_contDiff ha]
    simp_rw [laplacianSum_eq_sum_dirDeriv_of_contDiff (hk.of_le (by simp)), Finset.sum_mul]
    unfold heatAverage
    have hdir (i : Fin d) : ContDiff ℝ 1
        (dirDeriv (EuclideanSpace.single i 1) (heatKernel d t)) :=
      contDiff_dirDeriv_of_contDiff (hk.of_le (by simp)) _
    simp_rw [dirDeriv_integral_comp_sub_mul (hk.of_le (by simp)) hf hfc,
      dirDeriv_integral_comp_sub_mul (hdir _ ) hf hfc]
    rw [MeasureTheory.integral_finsetSum]
    intro i _
    exact (integrable_dirDeriv_dirDeriv_heatKernel ht _ _).mul_bdd
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hM (x - y))
  have h := hasDerivAt_integral_heatKernel_mul hf hM x ht
  change HasDerivAt (fun s => heatAverage s f x) _ t at h
  rw [hlap]
  simpa only [laplacianSum_heatKernel ht] using h

/-- The finite-time potential solves the Poisson equation up to the terminal heat average. -/
theorem laplacianSum_heatPotential {σ H M T : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hH : 0 ≤ H) (hT : 0 < T) {f : Euc d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hM : ∀ x, |f x| ≤ M)
    (hinc : ∀ x y, |f (x - y) - f x| ≤ H * ‖y‖ ^ σ) (x : Euc d) :
    laplacianSum (heatPotential T f) x = heatAverage T f x - f x := by
  let J := Ioo (0 : ℝ) T
  let Q (t : ℝ) := fderiv ℝ (fderiv ℝ (heatAverage t f)) x
  let D (t : ℝ) := laplacianSum (heatAverage t f) x
  have hQInt := integrableOn_fderiv_fderiv_heatAverage (T := T) hσ hσ' hH hf hfc hM hinc x
  have htrace (t : ℝ) : hessianTrace (Q t) = D t := (laplacianSum_eq_hessianTrace _ _).symm
  have hDInt : IntegrableOn D J := by
    have h := (integrableOn_apply_and_integral hessianTrace hQInt).1
    change IntegrableOn (fun t => hessianTrace (Q t)) J at h
    rwa [show (fun t => hessianTrace (Q t)) = D from funext htrace] at h
  have hcurve := (contDiff_two_heatPotential hσ hσ' hH hT hf hfc hM hinc).2 x
  rw [laplacianSum_eq_hessianTrace, hcurve]
  rw [(integrableOn_apply_and_integral hessianTrace hQInt).2]
  change (∫ t in J, hessianTrace (Q t)) = _
  simp_rw [htrace]
  let A := J.indicator D
  have hA : Integrable A := (integrable_indicator_iff measurableSet_Ioo).mpr hDInt
  have hInt (ε : ℝ) (hε : ε ∈ Ioo 0 T) :
      ∫ t in ε..T, A t = heatAverage T f x - heatAverage ε f x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
    · exact (contDiffOn_heatAverage_pos hf hfc).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun t ht => hε.1.trans_le ht.1)
    · intro t ht
      have hmem : t ∈ J := ⟨hε.1.trans ht.1, ht.2⟩
      change HasDerivAt (fun s => heatAverage s f x) (J.indicator D t) t
      rw [indicator_of_mem hmem]
      exact hasDerivAt_heatAverage_eq_laplacian (hε.1.trans ht.1) hf hfc hM x
    · exact hA.intervalIntegrable
  have hlimA : Tendsto (fun ε => ∫ t in ε..T, A t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..T, A t)) := by
    have he₀ : (fun ε => ∫ t in ε..T, A t) = fun ε => -(∫ t in T..ε, A t) :=
      funext fun ε => intervalIntegral.integral_symm T ε
    rw [he₀, intervalIntegral.integral_symm T 0]
    exact (hA.continuous_primitive T).neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimB : Tendsto (fun ε => heatAverage T f x - heatAverage ε f x) (𝓝[>] (0 : ℝ))
      (𝓝 (heatAverage T f x - f x)) :=
    tendsto_const_nhds.sub (tendsto_integral_heatKernel_mul hf hM x)
  have heq : (fun ε => ∫ t in ε..T, A t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => heatAverage T f x - heatAverage ε f x) := by
    filter_upwards [self_mem_nhdsWithin,
      (show Iio T ∈ 𝓝[>] (0 : ℝ) from nhdsWithin_le_nhds (Iio_mem_nhds hT))]
      with ε hε hεT
    exact hInt ε ⟨hε, hεT⟩
  have he := tendsto_nhds_unique hlimA (hlimB.congr' heq.symm)
  dsimp only [A] at he
  rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self] at he
  exact he

end LatticeProb.Analysis.Schauder
