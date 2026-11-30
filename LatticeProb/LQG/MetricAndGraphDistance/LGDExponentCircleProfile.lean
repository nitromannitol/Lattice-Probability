import LatticeProb.Gauss.CameronMartinDerived
import LatticeProb.LQG.Metric.Field.WholePlaneLateral
import LatticeProb.LQG.Metric.Papers.DG.L3_1C3
import LatticeProb.LQG.MetricAndGraphDistance.LGDExponentZeroOne

/-!
# Transfer of the whole-plane Liouville graph distance exponent

The normalized circle process on a white-noise space has the same profile
law as that of any whole-plane Gaussian free field. Transporting the
measurable LQG measure of a profile to that space permits the known
zero-boundary comparison and hence the point-to-point exponent of
Ding and Gwynne, arXiv:1807.01072v3, equation (1.8).
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace LatticeProb.LQG

open Gauss ProfileDerived
open LQGMetric (DistC circleAvg chiDZZ lgdDZZ simMap openSquare)
open LQGMetric.WhiteNoise LQGMetric.GFFExist LQGMetric.SupTail

private theorem gffCircleCov_eq_wholePlaneGFFCov {r s : ℝ} (hs : 0 < s) (z w : ℂ) :
    LQGDimension.gffCircleCov r z s w =
      wholePlaneGFFCov (.circle r z) (.circle s w) := by
  rw [LQGDimension.Osc37.gffCircleCov_eq_circleAverage]
  change Real.circleAverage (fun x => Real.circleAverage (fun y => LQGDimension.gffGreen x y) w s)
    z r = Real.circleAverage (fun x => Real.circleAverage (fun y => Gauss.wholePlaneCov x y) w s) z r
  congr 1
  funext x
  apply Real.circleAverage_congr_codiscreteWithin _ hs.ne'
  filter_upwards [(compl_singleton_mem_codiscreteWithin x :
    ({x}ᶜ : Set ℂ) ∈ codiscreteWithin (Metric.sphere w |s|))] with y hy
  exact LatticeProb.gffGreen_eq_wholePlaneCov (Ne.symm hy)

/-- A jointly continuous normalized circle-average version has the same
profile law as the circle averages of a whole-plane Gaussian free field. -/
private theorem map_profile_eq_of_isGFFCircleAverage
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {H : ℝ → ℂ → Ω → ℝ} (hH : LQGDimension.IsGFFCircleAverage H P)
    {hC : Ω' → (ℂ → ℝ) → ℝ} {hcirc : Ω' → ℝ → ℂ → ℝ}
    (hG : Gauss.IsWholePlaneGFF P' hC hcirc) {F : Ω → C(CircleParameter, ℝ)}
    {F' : Ω' → C(CircleParameter, ℝ)} (hF : Measurable F) (hF' : Measurable F')
    (hFc : ∀ p : CircleParameter, (fun ω => F ω p) =ᵐ[P] H p.1 p.2)
    (hFc' : ∀ p : CircleParameter, (fun ω => F' ω p) =ᵐ[P'] fun ω => hcirc ω p.1 p.2) :
    P.map F = P'.map F' := by
  let a (n : ℕ) : GFFObservable.Admissible :=
    ⟨.circle (circleParamSeq n).1 (circleParamSeq n).2, (circleParamSeq n).1.2⟩
  have hX : IsGaussianProcess (fun n ω => F ω (circleParamSeq n)) P :=
    (hH.isGaussianProcess.comp_right circleParamSeq).congr fun n => (hFc (circleParamSeq n)).symm
  have hY : IsGaussianProcess (fun n ω => F' ω (circleParamSeq n)) P' :=
    (hG.isGaussianProcess.comp_right a).congr fun n => (hFc' (circleParamSeq n)).symm
  have hEq : P.map (profileEval ∘ F) = P'.map (profileEval ∘ F') := by
    apply Gauss.gaussian_process_map_eq_of_mean_covariance P P'
      (fun n ω => F ω (circleParamSeq n)) (fun n ω => F' ω (circleParamSeq n)) hX hY
      (fun n => (continuous_eval_const _).measurable.comp hF)
      (fun n => (continuous_eval_const _).measurable.comp hF')
    · intro n
      let p := circleParamSeq n
      rw [integral_congr_ae (hFc p), integral_congr_ae (hFc' p),
        hH.integral_eq_zero _ p.1.2 _]
      exact (hG.integral_eq_zero (.circle p.1 p.2) p.1.2).symm
    · intro i j
      let p := circleParamSeq i
      let q := circleParamSeq j
      rw [LQGMetric.CircleAvg.covariance_congr_ae (hFc p) (hFc q),
        LQGMetric.CircleAvg.covariance_congr_ae (hFc' p) (hFc' q),
        hH.covariance_eq _ p.1.2 _ q.1.2, gffCircleCov_eq_wholePlaneGFFCov q.1.2]
      exact (hG.covariance_eq (.circle p.1 p.2) (.circle q.1 q.2) p.1.2 q.1.2).symm
  have he := measurableEmbedding_profileEval
  rw [← he.comap_map (P.map F), ← he.comap_map (P'.map F'), Measure.map_map he.measurable hF,
    Measure.map_map he.measurable hF', hEq]

/-- Package a jointly continuous Gaussian circle-average version as a measurable profile. -/
private theorem exists_measurable_profile_of_isGFFCircleAverage
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ → ℂ → Ω → ℝ} (hH : LQGDimension.IsGFFCircleAverage H P)
    (hc : ∀ ω, ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2 ω) (Ioi 0 ×ˢ univ)) :
    ∃ F : Ω → C(CircleParameter, ℝ), Measurable F ∧
      ∀ p : CircleParameter, (fun ω => F ω p) =ᵐ[P] H p.1 p.2 := by
  let F₀ : Ω → C(CircleParameter, ℝ) := fun ω =>
    ⟨fun p => H p.1 p.2 ω, (hc ω).comp_continuous
      (continuous_subtype_val.prodMap continuous_id) (fun p => ⟨p.1.2, mem_univ _⟩)⟩
  have hm : AEMeasurable F₀ P := measurableEmbedding_profileEval.aemeasurable_comp_iff.1
    (aemeasurable_pi_iff.2 fun n => hH.isGaussianProcess.aemeasurable (circleParamSeq n))
  exact ⟨hm.mk F₀, hm.measurable_mk, fun p => hm.ae_eq_mk.symm.mono fun ω h =>
    congrArg (fun f : C(CircleParameter, ℝ) => f p) h⟩

private theorem ae_dyadic_profile_eq_circleAvg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hm : Measurable h) {F : Ω → C(CircleParameter, ℝ)}
    (hF : Measurable F)
    (heq : ∀ p : CircleParameter, (fun ω => F ω p) =ᵐ[P] fun ω =>
      circleAvg (h ω) p.1 p.2 - circleAvg (h ω) 1 0) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, circleProfile (F ω) (dyadicScale k) =ᵐ[volume] fun z =>
      circleAvg (h ω) (QuantumZipper.radius k) z - circleAvg (h ω) 1 0 := by
  rw [ae_all_iff]
  intro k
  have hk : 0 < dyadicScale k := by unfold dyadicScale; positivity
  let r : Ioi (0 : ℝ) := ⟨dyadicScale k, hk⟩
  have hmeas : MeasurableSet {x : ℂ × Ω | F x.2 (r, x.1) =
      circleAvg (h x.2) (QuantumZipper.radius k) x.1 - circleAvg (h x.2) 1 0} := by
    apply measurableSet_eq_fun
    · exact measurable_uncurry_of_continuous_of_measurable (u := fun z ω => F ω (r, z))
        (fun ω => (F ω).continuous.comp (continuous_const.prodMk continuous_id))
        (fun z => (continuous_eval_const _).measurable.comp hF)
    · exact (LQGMetric.measurable_circleAvg.comp ((hm.comp measurable_snd).prodMk
        (measurable_const.prodMk measurable_fst))).sub
        ((LQGMetric.measurable_circleAvg_left 1 0).comp (hm.comp measurable_snd))
  have hpoint (z : ℂ) : ∀ᵐ ω ∂P, F ω (r, z) =
      circleAvg (h ω) (QuantumZipper.radius k) z - circleAvg (h ω) 1 0 := by
    filter_upwards [heq (r, z)] with ω hω
    change F ω (r, z) = circleAvg (h ω) (dyadicScale k) z - circleAvg (h ω) 1 0 at hω
    rwa [dyadicScale_eq_radius] at hω
  have h := (Measure.ae_ae_comm (μ := volume) (ν := P) hmeas).1 (Eventually.of_forall hpoint)
  filter_upwards [h] with ω hω
  exact hω.mono fun z hz => by simpa only [circleProfile, dite_eq_left hk] using hz

/-- The whole-plane graph distance between `0` and `1` has the
Ding–Zeitouni–Zhang exponent for every subcritical LQG measure. -/
theorem ae_tendsto_lgdRatio_zero_one
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    (hG : Gauss.IsWholePlaneGFF P hC hcirc) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {μ : Ω → Measure ℂ} (hμ : IsLQGMeasureOfField P γ 0 hcirc μ) :
    ∀ᵐ ω ∂P, Tendsto (fun δ : ℝ => Real.log (lgdDZZ (μ ω) δ 0 1).toNat / Real.log δ⁻¹)
      (𝓝[>] 0) (𝓝 (chiDZZ γ)) := by
  have hz0 (H : ℝ → ℂ → ℝ) : fieldCircleAverage 0 H = H := by
    funext r z
    simp [fieldCircleAverage]
  set u : ℂ := ⟨3 / 8, 1 / 2⟩ with hu
  set v : ℂ := ⟨5 / 8, 1 / 2⟩ with hv
  have huv : u ≠ v := by
    intro h
    have := congrArg Complex.re h
    norm_num [hu, hv] at this
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      u + (t : ℂ) * (v - u) ∈ interior (ferniqueBox ⟨3 / 10, 3 / 10⟩ (2 / 5)) := by
    intro t ht0 ht1
    rw [ferniqueBox, Complex.interior_reProdIm, interior_Icc, Complex.mem_reProdIm]
    simp only [hu, hv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, mem_Ioo]
    norm_num
    constructor <;> linarith
  have hμ' : IsLQGMeasure P γ hcirc μ := by
    simpa only [IsLQGMeasureOfField, hz0] using hμ
  obtain ⟨hC', hcirc', μ', c, hG', hμ', hc⟩ :=
    hG.exists_coordChange hγ hγ2 hμ' (r := 4) (by norm_num) (-(4 * u))
  have hμ'f : IsLQGMeasureOfField P γ 0 hcirc' μ' := by
    simpa only [IsLQGMeasureOfField, hz0] using hμ'
  obtain ⟨F, hF, hFae⟩ := exists_measurable_profile hG'
  have hFc (p : CircleParameter) : (fun ω => F ω p) =ᵐ[P] fun ω => hcirc' ω p.1 p.2 :=
    hFae.mono fun _ h => h p
  obtain ⟨D, hD, hμD, hDlim⟩ := lqgMeasureOfProfileMeasurable_lp Ω P γ 0
    hC' hcirc' μ' F hG' hμ'f hF hFc
  obtain ⟨W, h₀, hW, hh₀, hae⟩ := LQGMetric.DG.exists_wn_wholePlaneGFF
  let P₀ := LQGDimension.ExistAsm.stdP
  have : IsProbabilityMeasure P₀ := hW.isProbabilityMeasure
  obtain ⟨H, hH, hHc, hHeq⟩ := LQGMetric.CircleAvg.exists_isGFFCircleAverage hh₀
  obtain ⟨F₀, hF₀, hF₀c⟩ := exists_measurable_profile_of_isGFFCircleAverage hH hHc
  have hL : P₀.map F₀ = P.map F := map_profile_eq_of_isGFFCircleAverage hH hG' hF₀ hF hF₀c hFc
  rw [← hL] at hDlim
  have hlim : ∀ᵐ ω ∂P₀, IsLQGLimit γ (circleProfile (F₀ ω)) (D (F₀ ω)) := by
    simpa only [hz0] using ae_of_ae_map hF₀.aemeasurable hDlim
  have hcirceq := ae_dyadic_profile_eq_circleAvg hh₀.measurable hF₀
    (fun p => (hF₀c p).trans (hHeq _ p.1.2 p.2))
  have hmodel := ae_tendsto_lgdRatio_of_isLQGLimit hW hh₀ hh₀.measurable hae
    (by norm_num : (0 : ℝ) < 2 / 5) (fun z hz => mem_openSquare_of_mem_ball_ferniqueBox hz)
    hγ hγ2 hlim hcirceq huv hseg
  let E : Set (Measure ℂ) := {m | Tendsto (fun δ : ℝ =>
    Real.log (lgdDZZ m δ u v).toNat / Real.log δ⁻¹) (𝓝[>] 0) (𝓝 (chiDZZ γ))}
  have he : MeasurableSet E := measurableSet_lgdExponentEvent u v (chiDZZ γ)
  have hm : ∀ᵐ y ∂(P₀.map F₀), D y ∈ E :=
    (ae_map_iff hF₀.aemeasurable (hD he)).2 hmodel
  rw [hL] at hm
  have htr := ae_of_ae_map hF.aemeasurable hm
  have hψ : (fun x : ℂ => (x - -(4 * u)) / ((4 : ℝ) : ℂ)) = simMap (1 / 4) u := by
    funext x
    simp only [simMap]
    push_cast
    ring
  have h0 : simMap (1 / 4 : ℂ) u 0 = u := by simp [simMap]
  have h1 : simMap (1 / 4 : ℂ) u 1 = v := by
    apply Complex.ext <;> norm_num [simMap, hu, hv]
  filter_upwards [htr, hμD, hc] with ω hω hμω hcω
  obtain ⟨hc0, hcT, hmap⟩ := hcω
  rw [hψ, ← ENNReal.ofReal_toReal hcT] at hmap
  refine tendsto_lgdRatio_of_map_simMap_eq_smul (by norm_num) u
    (ENNReal.toReal_pos hc0 hcT) hmap ?_
  rw [h0, h1, hμω]
  exact hω

end LatticeProb.LQG
