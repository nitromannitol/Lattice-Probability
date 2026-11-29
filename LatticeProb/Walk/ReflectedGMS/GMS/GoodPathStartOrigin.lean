import LatticeProb.Walk.ReflectedGMS.GMS.GoodPathStart
import LatticeProb.Walk.ReflectedGMS.GMS.OriginParentBlock
import LatticeProb.Walk.ReflectedGMS.GMS.UniformStartBadFraction
import LatticeProb.Prob.HittingAndExitTimes.ConvergesWeaklyInCMapping
import LatticeProb.Prob.LevyProkhorovDistance.FiniteMeasureLevyProkhorov
import LatticeProb.Prob.CellConfigurations.CellConfigWalkMeasurable
import LatticeProb.Prob.LevyProkhorovDistance.StoppedPathCoupling
import LatticeProb.Walk.ReflectedGMS.GMS.WalkExitLawSeparation

/-!
# The origin is a good start for the path law

Under the hypotheses of Theorem 1.16 of Gwynne–Miller–Sheffield (arXiv:1807.07515), for almost
every configuration the origin is a good start at every tolerance `η > 0` for all large squares
`S_k` of the dyadic system around it: the law of the centred rescaled walk
`t ↦ (X_{L² t} - p(H₀)) / L` from the cell `H₀` containing the origin, at the scale `L = |S_k|`,
is within `η` of the Brownian law of the target in the Lévy–Prokhorov distance for `dUnif`.
This is the step "By Theorem 1.16, `F_j ↓ 0` a.s." of the written proof of the uniform-start step
of GMS Theorem 3.10 ("Uniform starting points for the GMS invariance principle", section "The
good-start event and the almost-sure fraction"); it is the origin hypothesis of
`LatticeProb.CellConfigCappedSquare.BadStartFractionTendsToZero` for `goodPathStartEvent`.

* `centeredLabelPath_cellLabel_apply`: without explosion, the centred path of the labels is the
  rescaled interpolated walk through the lexicographic minima, shifted by the rescaled
  lexicographic minimum of the starting cell;
* `levyProkhorovEDist_centeredLabelPath_interpolatedWalk_le`: the shift moves the law by at most
  `T ε |p(H₀)| + e^{-T}` in the Lévy–Prokhorov distance for `dUnif`;
* `tendsto_levyProkhorovEDist_centeredLabelPath`: the centred laws converge to the Brownian law
  of the target as the mesh tends to `0`, given the convergence of Theorem 1.16;
* `ae_ae_eventually_goodPathStartEvent_origin`: the origin is a good start for all large squares
  around it.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset
open LatticeProb.CellConfigLabelTransition (pathKernel cellLabel)

attribute [local instance] LatticeProb.dUnifMetricSpace

noncomputable section

/-- Without explosion, the centred rescaled path of the labels of a cell path is the rescaled
interpolated walk through the lexicographic minima, minus the rescaled lexicographic minimum of
the starting cell. -/
theorem centeredLabelPath_cellLabel_apply {H : GMSSpace}
    (hpos : ∀ K : H.1.cells, 0 < H.1.holding K) {ω : ℕ → H.1.cells}
    (hω : H.1.JumpTimesUnbounded ω) (ε : ℝ≥0) (t : ℝ≥0) :
    centeredLabelPath ε H (fun j => cellLabel H (ω j)) t =
      H.1.interpolatedWalk (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω t -
        (ε : ℝ) • InvarianceAssembly.lexMin (ω 0 : Cell) := by
  have h1 := congrFun (coe_centeredLabelPath (ε := ε) (labelRegular_cellLabel hpos hω)) t
  have h2 := congrFun (CellConfig.coe_interpolatedWalk
    (p := fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) hpos hω ε) t
  rw [h1, h2]
  simp only [labelInterpolatedPath_cellLabel, labelPoint_cellLabel, smul_sub]

/-- **The centring moves the law of the rescaled walk by little.** For the simple random walk from
`K₀` on a recurrent configuration with positive holding times, the laws of the centred path of the
labels and of the rescaled interpolated walk through the lexicographic minima are within any
`r > T ε |p(K₀)| + e^{-T}` in the Lévy–Prokhorov distance for `dUnif`. -/
theorem levyProkhorovEDist_centeredLabelPath_interpolatedWalk_le {H : GMSSpace}
    [Countable H.1.cells] (hpos : ∀ K : H.1.cells, 0 < H.1.holding K) (hrec : H.1.Recurrent)
    {K₀ : H.1.cells} {Q : Measure (ℕ → H.1.cells)} (hQ : H.1.IsSRWLaw K₀ Q) (ε T r : ℝ≥0)
    (hr : (T : ℝ) * ((ε : ℝ) * ‖InvarianceAssembly.lexMin (K₀ : Cell)‖) +
      Real.exp (-(T : ℝ)) < r) :
    levyProkhorovEDist (Q.map fun ω => centeredLabelPath ε H (fun j => cellLabel H (ω j)))
      (Q.map (H.1.interpolatedWalk (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell))
        ε)) ≤ r := by
  have hIm := LatticeProb.CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ
    (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε
  rw [Measure.map_congr hIm.ae_eq_mk]
  refine LatticeProb.levyProkhorovEDist_map_le_of_bad Q
    (measurable_centeredLabelPath_cellLabel H ε) hIm.measurable_mk r ?_
  have hae : ∀ᵐ ω ∂Q, edist (centeredLabelPath ε H (fun j => cellLabel H (ω j)))
      (hIm.mk _ ω) < r := by
    filter_upwards [hIm.ae_eq_mk, ae_zero_eq_of_isSRWLaw hQ,
      LatticeProb.CellConfigWalk.ae_jumpTimesUnbounded_of_recurrent hrec hpos hQ]
      with ω hωm hω0 hω
    rw [← hωm, edist_dist]
    have hd : dist (centeredLabelPath ε H (fun j => cellLabel H (ω j)))
        (H.1.interpolatedWalk (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω) ≤
          (T : ℝ) * ((ε : ℝ) * ‖InvarianceAssembly.lexMin (K₀ : Cell)‖) +
            Real.exp (-(T : ℝ)) := by
      rw [LatticeProb.dUnifMetricSpace_dist]
      refine LatticeProb.dUnif_le_of_forall_dist_le T fun t _ => ?_
      rw [centeredLabelPath_cellLabel_apply hpos hω, hω0, dist_eq_norm, sub_sub_cancel_left,
        norm_neg, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg ε)]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg (hd.trans_lt hr))).2
      (hd.trans_lt hr)
  have hnull : Q {ω | (r : ℝ≥0∞) ≤ edist (centeredLabelPath ε H (fun j => cellLabel H (ω j)))
      (hIm.mk _ ω)} = 0 :=
    measure_mono_null (fun ω hω => not_lt.2 hω) (ae_iff.1 hae)
  rw [hnull]
  positivity

/-- **Convergence of the centred laws.** If the rescaled interpolated walk through the
lexicographic minima from `K₀` converges weakly in `C([0,∞), ℝ²)` to the Brownian law of `target`
(Theorem 1.16 of arXiv:1807.07515), then so does the centred path of its labels, in the
Lévy–Prokhorov distance for `dUnif`. -/
theorem tendsto_levyProkhorovEDist_centeredLabelPath {H : GMSSpace} [Countable H.1.cells]
    (hpos : ∀ K : H.1.cells, 0 < H.1.holding K) (hrec : H.1.Recurrent)
    {K₀ : H.1.cells} {Q : Measure (ℕ → H.1.cells)} (hQ : H.1.IsSRWLaw K₀ Q)
    {target : AnisotropicBrownianTarget}
    (hconv : ConvergesWeaklyInC Q
      (H.1.interpolatedWalk (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell))) target) :
    Tendsto (fun ε : ℝ≥0 => levyProkhorovEDist
        (Q.map fun ω => centeredLabelPath ε H (fun j => cellLabel H (ω j)))
        (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2))) (𝓝[>] 0) (𝓝 0) := by
  have hQP : IsProbabilityMeasure Q := hQ.1
  have : PolishSpace (BouRabeeGwynne.BrownianPath 2) :=
    LatticeProb.polishSpace_continuousMap ℝ≥0 (EuclideanSpace ℝ (Fin 2))
  set c := InvarianceAssembly.lexMin (K₀ : Cell) with hc
  have hY : ∀ ε, AEMeasurable
      (H.1.interpolatedWalk (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε) Q :=
    LatticeProb.CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ _
  -- the laws of the interpolated walk converge in the Lévy–Prokhorov distance
  have hI : Tendsto (fun ε : ℝ≥0 => levyProkhorovEDist
      (Q.map (H.1.interpolatedWalk (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε))
      (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := LatticeProb.Portmanteau.tendsto_imageLaw_of_convergesWeaklyInC hY hconv
    have h2 := LatticeProb.tendsto_levyProkhorovDist_of_tendsto_probabilityMeasure h1
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    refine h3.congr fun ε => ?_
    rw [LatticeProb.Portmanteau.coe_imageLaw, levyProkhorovDist,
      ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)]
  -- the centring is a vanishing shift
  have hshift : Tendsto (fun ε : ℝ≥0 => levyProkhorovEDist
      (Q.map fun ω => centeredLabelPath ε H (fun j => cellLabel H (ω j)))
      (Q.map (H.1.interpolatedWalk (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell))
        ε))) (𝓝[>] 0) (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    obtain ⟨r, hr0, hre⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
    have hr : (0 : ℝ) < r := NNReal.coe_pos.2 (ENNReal.coe_pos.1 hr0)
    obtain ⟨a, ha⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (half_pos hr))).exists_forall_of_atTop
    set T : ℝ≥0 := a.toNNReal with hT
    have hTexp : Real.exp (-(T : ℝ)) < r / 2 := by
      rw [hT, Real.coe_toNNReal']
      exact ha _ (le_max_left _ _)
    have hlim : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * ((T : ℝ) * ‖c‖)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * ((T : ℝ) * ‖c‖)) (𝓝[>] 0)
          (𝓝 (((0 : ℝ≥0) : ℝ) * ((T : ℝ) * ‖c‖))) :=
        ((NNReal.continuous_coe.tendsto (0 : ℝ≥0)).mul_const _).mono_left nhdsWithin_le_nhds
      simpa only [NNReal.coe_zero, zero_mul] using h
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hr))] with ε hε
    refine (levyProkhorovEDist_centeredLabelPath_interpolatedWalk_le hpos hrec hQ ε T r ?_).trans
      hre.le
    have hmul : (T : ℝ) * ((ε : ℝ) * ‖c‖) = (ε : ℝ) * ((T : ℝ) * ‖c‖) := by ring
    rw [hmul]
    linarith
  have hsum := hshift.add hI
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun ε => levyProkhorovEDist_triangle _ _ _

/-- **The origin is a good start for all large squares around it** (the step "By Theorem 1.16,
`F_j ↓ 0` a.s." of the written proof of the uniform-start step of GMS Theorem 3.10): under
connectedness along lines, almost sure recurrence and the convergence of Theorem 1.16 for the walk
through the lexicographic minima of the cells, for every tolerance `η > 0`, for almost every
configuration and every dyadic system, the good-start event for the path law holds at the origin
for all large squares `S_k` around it. -/
theorem ae_ae_eventually_goodPathStartEvent_origin {μ : Measure GMSSpace}
    (hL : ConnectedAlongLines μ) {target : AnisotropicBrownianTarget}
    (hconv : ∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
      ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target)
    (hrec : ∀ᵐ H ∂μ, H.1.Recurrent) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ᶠ j : ℤ in atTop,
      goodPathStartEvent target η (squareAt q.1 q.2.1 q.2.2 j 0) H 0 := by
  filter_upwards [hconv, hrec, LatticeProb.CellConfigWalk.ae_forall_exists_adj hL]
    with H hHc hHr hHa
  have : Countable H.1.cells :=
    LatticeProb.CellConfigWalk.countable_cells_of_locallyFinite H.2.locallyFinite
  have hpos := LatticeProb.CellConfigWalk.holding_pos_of_forall_exists_adj H.2 hHa
  obtain ⟨K₀, h0K⟩ : ∃ K₀ : H.1.cells, (0 : Plane) ∈ ((K₀ : Cell) : Set Plane) := by
    have h0 : (0 : Plane) ∈ ⋃ K ∈ H.1.cells, (K : Set Plane) := by
      rw [H.2.iUnion_eq_univ]
      exact mem_univ _
    obtain ⟨K, hK, h0K⟩ := mem_iUnion₂.1 h0
    exact ⟨⟨K, hK⟩, h0K⟩
  obtain ⟨K', hK'⟩ := hHa K₀
  have hpi := LatticeProb.CellConfigWalk.pi_pos_of_adj H.2 hK'
  have hQ := LatticeProb.CellConfigSRW.isSRWLaw_walkLaw (H := H.1) (hH := H.2) hpi
  have hT := tendsto_levyProkhorovEDist_centeredLabelPath hpos hHr hQ
    (hHc K₀ _ hQ _ fun K => InvarianceAssembly.lexMin_mem (K : Cell))
  refine ae_of_all _ fun q => ?_
  have hε : Tendsto (fun j : ℤ => ((dyadicSide q j)⁻¹).toNNReal) atTop (𝓝[>] 0) := by
    have h0 := (continuous_real_toNNReal.tendsto (0 : ℝ)).comp
      (tendsto_inv_atTop_zero.comp (tendsto_dyadicSide_atTop q))
    rw [Real.toNNReal_zero] at h0
    refine tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun j => ?_⟩
    exact Set.mem_Ioi.2 (Real.toNNReal_pos.2 (inv_pos.2 (dyadicSide_pos q j)))
  filter_upwards [(hT.comp hε).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))] with j hj
  refine ⟨⟨gridFloor q.1 q.2.1 j 0, gridFloor q.1 q.2.2 j 0⟩, dyadicSide q j,
    dyadicSide_pos q j, rfl, ?_⟩
  rw [show planeCoord (0 : ℂ) = 0 from map_zero planeCoord]
  exact ⟨K₀, h0K, _, hQ, hj⟩

end

end ReflectedGMS.GMS
