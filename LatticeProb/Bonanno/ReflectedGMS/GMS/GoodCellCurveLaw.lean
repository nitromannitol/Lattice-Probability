import LatticeProb.Bonanno.ReflectedGMS.GMS.TranslatedBrownianCurveBound
import LatticeProb.Bonanno.ReflectedGMS.GMS.TimedStepCurveLaw
import LatticeProb.Bonanno.ReflectedGMS.GMS.RepresentativePathBridge
import LatticeProb.Bonanno.ReflectedGMS.GMS.ScaledPathLevyProkhorov
import LatticeProb.Bonanno.ReflectedGMS.GMS.GoodPathStartOrigin
import LatticeProb.Bonanno.ReflectedGMS.GMS.OriginExitLaw

/-!
# The walk curve law from a good cell

Let `H` be a cell configuration whose walk is recurrent and leaves every bounded set (the setting of
Theorem 1.16 of Gwynne–Miller–Sheffield, arXiv:1807.07515). A cell `K` is a good start at tolerance
`η` and scale `ℓ` when the law of the centred rescaled walk from `K`, interpolated through the
lexicographic minima `p₀` of the cells, is within `η` of the Brownian law of Theorem 1.16 in the
Lévy–Prokhorov distance for the local uniform metric `dUnif` (`GoodPathStartAt`). This module
proves the step "At the hitting step the strong Markov property gives a future path law within `η`
of Brownian motion after centering ... Other choices of representatives differ at matched times by
at most the local mesh up to leaving a compact neighborhood" of the written proof of the
uniform-start step of GMS Theorem 3.10 ("Uniform starting points for the GMS invariance principle",
section "From area fraction to all graph starts"): for every `θ > 0` there are `η > 0`, `R` and
`m > 0` such that, if `K` is a good start at tolerance `η` and at a scale `ℓ` comparable to `ε⁻¹`,
its rescaled point `ε p₀(K)` lies in a fixed compact set, and the cells within `R + 1` of it have
rescaled diameters at most `m`, then for every choice of points `p` the walk curve law of `ε Ŷ` from
`K` is within `2θ` of the law modulo time parametrization of Brownian motion started from
`ε p₀(K)`.

## Main results

* `CellConfig.scaledBrownianPath_interpolatedWalk`: Brownian scaling of the interpolated walk.
* `levyProkhorovEDist_interpolatedWalk_lexMin_le_of_centered`: from the good-start bound at scale
  `ℓ` to the uncentred law at scale `ε` with `ℓ⁻¹ / ε ∈ [1/2, 2]`.
* `measure_exists_lt_dist_le_of_levyProkhorovEDist_lt`, `exists_measure_exists_lt_norm_lt`: a law
  near a translated Brownian law leaves a large ball by a fixed time with small probability.
* `exists_levyProkhorovEDist_walkCurveLaw_le_of_centered`: the curve law from a good cell.
* `exists_pos_levyProkhorovEDist_brownianCurveLaw_le`: the Brownian curve laws depend uniformly
  continuously on the starting point on compact sets.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.UnboundedRayIntervalIntegrand LatticeProb.UnboundedRayCurveSpace
open StatementIngredients
open LatticeProb.CellConfigLabelTransition (cellLabel)

noncomputable section

local instance goodCellCurveMeasurableSpace :
    MeasurableSpace (UnboundedRayCurveSpace 2) := borel _
local instance goodCellCurveBorelSpace : BorelSpace (UnboundedRayCurveSpace 2) := ⟨rfl⟩
attribute [local instance] dUnifMetricSpace

/-! ### Brownian scaling of the interpolated walk -/

namespace CellConfig

/-- **Brownian scaling of the interpolated walk**: `t ↦ r⁻¹ (r ε) X̃_{r² t / (r ε)²}` is
`t ↦ ε X̃_{t/ε²}`. -/
theorem scaledBrownianPath_interpolatedWalk {H : CellConfig} (hpos : ∀ K, 0 < H.holding K)
    {ω : ℕ → H.cells} (hω : H.JumpTimesUnbounded ω) (p : H.cells → Plane) {r ε : ℝ≥0}
    (hr : 0 < r) :
    BouRabeeGwynne.scaledBrownianPath r (H.interpolatedWalk p (r * ε) ω) =
      H.interpolatedWalk p ε ω := by
  have hr' : (r : ℝ) ≠ 0 := (NNReal.coe_pos.2 hr).ne'
  refine ContinuousMap.ext fun t => ?_
  have h1 := congrFun (CellConfig.coe_interpolatedWalk (p := p) hpos hω (r * ε)) (r ^ 2 * t)
  have h2 := congrFun (CellConfig.coe_interpolatedWalk (p := p) hpos hω ε) t
  beta_reduce at h1 h2
  rw [BouRabeeGwynne.scaledBrownianPath_apply, h1, h2, smul_smul, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_pow, ← mul_assoc, inv_mul_cancel₀ hr', one_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr')]

/-- If the walk leaves every bounded set, the interpolated walk `t ↦ ε X̃_{t/ε²}` has unbounded
range almost surely. -/
theorem ae_unbounded_interpolatedWalk {H : CellConfig} [Countable H.cells] (hrec : H.Recurrent)
    (hpos : ∀ K, 0 < H.holding K) (hL : H.LeavesBoundedSets) {p : H.cells → Plane}
    (hp : ∀ K : H.cells, p K ∈ ((K : Cell) : Set Plane)) {ε : ℝ≥0} (hε : 0 < ε)
    {K₀ : H.cells} {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K₀ Q) :
    ∀ᵐ f : Path 2 ∂(Q.map fun ω => (H.interpolatedWalk p ε ω : Path 2)),
      ¬ Bornology.IsBounded (Set.range f) := by
  have hε0 : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hε).ne'
  have hunb := CellConfig.ae_unbounded_scaledStepPath hL hp hε0 hQ
  have hjump := LatticeProb.CellConfigWalk.ae_jumpTimesUnbounded_of_recurrent hrec hpos hQ
  have hint : AEMeasurable (fun ω => (H.interpolatedWalk p ε ω : Path 2)) Q :=
    LatticeProb.CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ p ε
  have htc : ∀ᵐ ω ∂Q, ∃ φ : ℝ≥0 ≃o ℝ≥0, ∀ t,
      (H.interpolatedWalk p ε ω : Path 2) t = H.scaledStepPath p ε ω (φ t) := by
    filter_upwards [hjump] with ω hω
    obtain ⟨φ, -, heq⟩ :=
      LatticeProb.CellConfigInterpolation.exists_orderIso_interpolatedWalk_eq_constantStep
        H p ω hpos hω hε (one_pos : (0 : ℝ≥0) < 1)
    exact ⟨φ, fun t => (heq t).trans (congrArg (fun m : ℝ =>
      LatticeProb.ConstantStepInterpolation.path m (fun n => (ε : ℝ) • p (ω n)) (φ t))
        NNReal.coe_one)⟩
  refine (ae_map_iff hint (measurableSet_continuousMap_unbounded_range (0 : Plane))).2 ?_
  filter_upwards [hunb, htc] with ω hω hφ hb
  obtain ⟨φ, hφ⟩ := hφ
  apply hω
  refine hb.subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨φ.symm t, by rw [hφ, φ.apply_symm_apply]⟩

end CellConfig

/-! ### From the good-start bound to the uncentred law at scale `ε` -/

/-- **The good-start bound at a comparable scale.** For every `θ > 0` there is `η > 0` such that,
if the law of the centred walk from `K` at scale `ℓ` (interpolated through the lexicographic minima
`p₀`) is within `η` of the Brownian law of `target`, then for every `ε > 0` with
`1/2 ≤ ℓ⁻¹ / ε ≤ 2` the law of `t ↦ ε X̃_{t/ε²}` through `p₀` is within `θ` of the Brownian law
started from `ε p₀(K)`. -/
theorem levyProkhorovEDist_interpolatedWalk_lexMin_le_of_centered {H : GMSSpace}
    [Countable H.1.cells] (hpos : ∀ K : H.1.cells, 0 < H.1.holding K) (hrec : H.1.Recurrent)
    (target : AnisotropicBrownianTarget) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ε : ℝ≥0) (ℓ : ℝ), 0 < ε → 0 < ℓ → 2⁻¹ ≤ ℓ⁻¹ / ε → ℓ⁻¹ / ε ≤ 2 →
      ∀ (K : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K Q →
      levyProkhorovEDist (Q.map fun ω => centeredLabelPath (ℓ⁻¹).toNNReal H
          (fun j => cellLabel H (ω j)))
        (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) < ENNReal.ofReal η →
      levyProkhorovEDist (Q.map fun ω => (H.1.interpolatedWalk
          (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω : Path 2))
        ((target.pathLaw : Measure (Path 2)).map
          (translatePath ((ε : ℝ) • InvarianceAssembly.lexMin (K : Cell)))) ≤
        ENNReal.ofReal θ := by
  obtain ⟨η, hη, hscale⟩ := exists_pos_levyProkhorovEDist_map_scaledBrownianPath_le hθ
  refine ⟨η, hη, fun ε ℓ hε hℓ hr1 hr2 K Q hQ hlt => ?_⟩
  have hQp : IsProbabilityMeasure Q := hQ.1
  set c : Plane := (ε : ℝ) • InvarianceAssembly.lexMin (K : Cell) with hc
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hnn : 0 ≤ ℓ⁻¹ / (ε : ℝ) := div_nonneg (inv_nonneg.2 hℓ.le) (NNReal.coe_nonneg ε)
  set r : ℝ≥0 := (ℓ⁻¹ / (ε : ℝ)).toNNReal with hr
  have hr1' : (2⁻¹ : ℝ≥0) ≤ r := by
    rw [← NNReal.coe_le_coe, hr, Real.coe_toNNReal _ hnn]
    simpa using hr1
  have hr2' : r ≤ 2 := by
    rw [← NNReal.coe_le_coe, hr, Real.coe_toNNReal _ hnn]
    simpa using hr2
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr1'
  have hr0' : (0 : ℝ) < r := NNReal.coe_pos.2 hr0
  have hrε : r * ε = (ℓ⁻¹).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, hr, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ (inv_nonneg.2 hℓ.le),
      div_mul_cancel₀ _ hε'.ne']
  -- scaling the centred law
  have h1 := hscale r hr1' hr2' _ _ hlt
  rw [pathLaw_map_scaledBrownianPath target hr0] at h1
  have hIm := LatticeProb.CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ
    (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε
  have heq : (Q.map fun ω => centeredLabelPath (ℓ⁻¹).toNNReal H
        (fun j => cellLabel H (ω j))).map (BouRabeeGwynne.scaledBrownianPath r) =
      (Q.map fun ω => (H.1.interpolatedWalk
        (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω : Path 2)).map
        (translatePath (-c)) := by
    rw [Measure.map_map (BouRabeeGwynne.measurable_scaledBrownianPath r)
        (measurable_centeredLabelPath_cellLabel H _),
      AEMeasurable.map_map_of_aemeasurable
        (continuous_translatePath (-c)).measurable.aemeasurable hIm]
    refine Measure.map_congr ?_
    filter_upwards [ae_zero_eq_of_isSRWLaw hQ,
      LatticeProb.CellConfigWalk.ae_jumpTimesUnbounded_of_recurrent hrec hpos hQ] with ω hω0 hω
    refine ContinuousMap.ext fun t => ?_
    show BouRabeeGwynne.scaledBrownianPath r
        (centeredLabelPath (ℓ⁻¹).toNNReal H (fun j => cellLabel H (ω j))) t =
      translatePath (-c) (H.1.interpolatedWalk
        (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω) t
    have hs := DFunLike.congr_fun (CellConfig.scaledBrownianPath_interpolatedWalk (H := H.1) hpos hω
      (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) (ε := ε) hr0) t
    rw [BouRabeeGwynne.scaledBrownianPath_apply] at hs
    rw [BouRabeeGwynne.scaledBrownianPath_apply, centeredLabelPath_cellLabel_apply hpos hω, hω0,
      ← hrε, smul_sub, hs, smul_smul, NNReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hr0'.ne',
      one_mul]
    show _ = -c + _
    rw [hc]
    abel
  rw [heq] at h1
  -- translating back
  have h2 := levyProkhorovEDist_map_translatePath c
    ((Q.map fun ω => (H.1.interpolatedWalk
      (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω : Path 2)).map
      (translatePath (-c))) (target.pathLaw : Measure (Path 2))
  rw [Measure.map_map (continuous_translatePath c).measurable
    (continuous_translatePath (-c)).measurable] at h2
  have hid : translatePath c ∘ translatePath (-c) = (id : Path 2 → Path 2) := by
    funext f
    refine ContinuousMap.ext fun t => ?_
    show c + (-c + f t) = f t
    abel
  rw [hid, Measure.map_id] at h2
  rw [h2]
  exact h1

/-! ### Leaving a large ball by a fixed time -/

theorem isOpen_setOf_exists_lt_dist (T : ℝ≥0) (a : ℝ) (c : Plane) :
    IsOpen {f : Path 2 | ∃ t ≤ T, a < dist (f t) c} := by
  have h : IsOpen (⋃ t ∈ Set.Iic T, {f : Path 2 | a < dist (f t) c}) :=
    isOpen_biUnion fun t _ => isOpen_lt continuous_const
      ((continuous_eval_const t).dist continuous_const)
  convert h using 1
  ext f
  simp

/-- **Leaving a large ball near a translated law.** If `μ` is within `κ ≤ min (e^{-(T+1)}) 1` of
the translate by `c` of a path law `P` in the Lévy–Prokhorov distance for `dUnif`, then the
probability under `μ` of leaving the ball of radius `R + 1` about `c` by the time `T` is at most
the probability under `P` of leaving the ball of radius `R` about `0` by the time `T`, plus `κ`. -/
theorem measure_exists_lt_dist_le_of_levyProkhorovEDist_lt {μ P : Measure (Path 2)} (c : Plane)
    {T : ℝ≥0} {R κ : ℝ} (hκ : 0 < κ) (hκT : κ ≤ min (Real.exp (-((T : ℝ) + 1))) 1)
    (h : levyProkhorovEDist μ (P.map (translatePath c)) < ENNReal.ofReal κ) :
    μ {f : Path 2 | ∃ t ≤ T, R + 1 < dist (f t) c} ≤
      P {f : Path 2 | ∃ t ≤ T, R < ‖f t‖} + ENNReal.ofReal κ := by
  have hS := (isOpen_setOf_exists_lt_dist T (R + 1) c).measurableSet
  have h1 := left_measure_le_of_levyProkhorovEDist_lt h hS
  rw [ENNReal.toReal_ofReal hκ.le] at h1
  refine h1.trans (add_le_add_left ?_ _)
  rw [Measure.map_apply (continuous_translatePath c).measurable isOpen_thickening.measurableSet]
  refine measure_mono fun f hf => ?_
  rw [Set.mem_preimage, Metric.mem_thickening_iff] at hf
  obtain ⟨g, ⟨t, ht, hgt⟩, hfg⟩ := hf
  have hd : dUnif (translatePath c f) g < min (Real.exp (-((T : ℝ) + 1))) 1 :=
    lt_of_lt_of_le hfg hκT
  have hsup := pathSupDist_lt_of_dUnif_lt T hd
  have h2 := (dist_le_pathSupDist (translatePath c f) g ht).trans_lt hsup
  have h3 : dist (translatePath c f t) c = ‖f t‖ := by
    show dist (c + f t) c = ‖f t‖
    rw [dist_eq_norm, add_sub_cancel_left]
  have h4 := dist_triangle (g t) (translatePath c f t) c
  rw [dist_comm] at h2
  show ∃ t ≤ T, R < ‖f t‖
  exact ⟨t, ht, by linarith⟩

/-- **Tightness of a path law on a compact time interval**: for every `T` and `β > 0` there is `R`
such that the path leaves the ball of radius `R` by the time `T` with probability `< β`. -/
theorem exists_measure_exists_lt_norm_lt (P : Measure (Path 2)) [IsFiniteMeasure P] (T : ℝ≥0)
    {β : ℝ≥0∞} (hβ : 0 < β) : ∃ R : ℝ, P {f : Path 2 | ∃ t ≤ T, R < ‖f t‖} < β := by
  let G : ℕ → Set (Path 2) := fun N => {f | ∃ t ≤ T, (N : ℝ) < ‖f t‖}
  have hG : ∀ N, MeasurableSet (G N) := fun N => by
    have h := isOpen_setOf_exists_lt_dist T (N : ℝ) (0 : Plane)
    simp only [dist_zero_right] at h
    exact h.measurableSet
  have hanti : Antitone G := fun N M hNM f hf => by
    obtain ⟨t, ht, hlt⟩ := hf
    exact ⟨t, ht, lt_of_le_of_lt (Nat.cast_le.2 hNM) hlt⟩
  have hempty : (⋂ N, G N) = ∅ := by
    refine Set.subset_empty_iff.1 fun f hf => ?_
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image
      f.continuous).isBounded.exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_gt M
    obtain ⟨t, ht, hlt⟩ := Set.mem_iInter.1 hf N
    have := hM (f t) ⟨t, ⟨zero_le, ht⟩, rfl⟩
    linarith
  have htend := tendsto_measure_iInter_atTop (μ := P) (fun N => (hG N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top P _⟩
  rw [hempty, measure_empty] at htend
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hβ)).exists
  exact ⟨N, hN⟩

theorem exists_exp_neg_lt {a : ℝ} (ha : 0 < a) : ∃ T : ℝ≥0, Real.exp (-(T : ℝ)) < a := by
  obtain ⟨N, hN⟩ := exists_nat_gt a⁻¹
  refine ⟨N, ?_⟩
  have h1 : ((N : ℝ≥0) : ℝ) + 1 ≤ Real.exp ((N : ℝ≥0) : ℝ) := Real.add_one_le_exp _
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) ha]
  push_cast at h1 ⊢
  linarith

/-! ### The curve law from a good cell -/

/-- **The walk curve law from a good cell** (written proof of the uniform-start step of GMS
Theorem 3.10, arXiv:1807.07515, section "From area fraction to all graph starts"). For every compact
set `C` and `θ > 0` there are `η > 0`, `R` and `m > 0` such that: if the law of the centred walk
from `K` at scale `ℓ` is within `η` of the Brownian law of `target`, `1/2 ≤ ℓ⁻¹ / ε ≤ 2`, the
rescaled lexicographic minimum `ε p₀(K)` lies in `C`, and every cell with a point whose rescaled
image is within `R + 1` of `ε p₀(K)` has rescaled diameter at most `m`, then for every choice of
points `p K ∈ K` the walk curve law of `ε Ŷ` from `K` is within `2θ` of the law modulo time
parametrization of Brownian motion started from `ε p₀(K)`. -/
theorem exists_levyProkhorovEDist_walkCurveLaw_le_of_centered {H : GMSSpace}
    [Countable H.1.cells] (hpos : ∀ K : H.1.cells, 0 < H.1.holding K) (hrec : H.1.Recurrent)
    (hLB : H.1.LeavesBoundedSets) (hne : ∀ K : H.1.cells, ∃ K' : H.1.cells, H.1.Adj K K')
    (target : AnisotropicBrownianTarget) {C : Set Plane} (hC : IsCompact C) {θ : ℝ≥0}
    (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ ∃ R m : ℝ, 0 < m ∧
      ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
      ∀ (ε : ℝ≥0) (ℓ : ℝ), 0 < ε → 0 < ℓ → 2⁻¹ ≤ ℓ⁻¹ / ε → ℓ⁻¹ / ε ≤ 2 →
      ∀ K : H.1.cells, (ε : ℝ) • InvarianceAssembly.lexMin (K : Cell) ∈ C →
      (∀ K' : H.1.cells, ∀ x ∈ ((K' : Cell) : Set Plane),
        dist ((ε : ℝ) • x) ((ε : ℝ) • InvarianceAssembly.lexMin (K : Cell)) ≤ R + 1 →
        ∀ y ∈ ((K' : Cell) : Set Plane), ∀ y' ∈ ((K' : Cell) : Set Plane),
          dist ((ε : ℝ) • y) ((ε : ℝ) • y') ≤ m) →
      ∀ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K Q →
      levyProkhorovEDist (Q.map fun ω => centeredLabelPath (ℓ⁻¹).toNNReal H
          (fun j => cellLabel H (ω j)))
        (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) < ENNReal.ofReal η →
      levyProkhorovEDist (H.1.walkCurveLaw p ε Q)
        (brownianCurveLaw target ((ε : ℝ) • InvarianceAssembly.lexMin (K : Cell))) ≤
          2 * (θ : ℝ≥0∞) := by
  obtain ⟨δ, hδ, hTB⟩ :=
    exists_pos_levyProkhorovEDist_unboundedCurveLaw_brownianCurveLaw_le target hC hθ
  have hδ' : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
  obtain ⟨T, hT⟩ := exists_exp_neg_lt (show (0 : ℝ) < δ / 4 by positivity)
  have hδ4 : (0 : ℝ≥0∞) < ENNReal.ofReal ((δ : ℝ) / 4) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨R₀, hR₀⟩ := exists_measure_exists_lt_norm_lt (target.pathLaw : Measure (Path 2)) T hδ4
  obtain ⟨κ, hκ0, hκe, hκδ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ min (Real.exp (-((T : ℝ) + 1))) 1 ∧
      κ ≤ δ / 4 :=
    ⟨min (min (Real.exp (-((T : ℝ) + 1))) 1) (δ / 4),
      lt_min (lt_min (Real.exp_pos _) one_pos) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨η, hη, hA⟩ :=
    levyProkhorovEDist_interpolatedWalk_lexMin_le_of_centered hpos hrec target (half_pos hκ0)
  obtain ⟨m, hm1, hmδ, hm0⟩ : ∃ m : ℝ, m ≤ 1 ∧ m ≤ δ / (4 * ((T : ℝ) + 1)) ∧ 0 < m :=
    ⟨min 1 (δ / (4 * ((T : ℝ) + 1))), min_le_left _ _, min_le_right _ _,
      lt_min one_pos (by positivity)⟩
  refine ⟨η, hη, R₀ + 1, m, hm0, fun p hp ε ℓ hε hℓ hr1 hr2 K hKC hmesh Q hQ hlt => ?_⟩
  have hQp : IsProbabilityMeasure Q := hQ.1
  set c : Plane := (ε : ℝ) • InvarianceAssembly.lexMin (K : Cell) with hc
  have hlex := hA ε ℓ hε hℓ hr1 hr2 K Q hQ hlt
  have hlex' := hlex.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hκ0).2 (half_lt_self hκ0))
  -- the walk through the lexicographic minima stays near `c` up to the time `T`
  have hIm := LatticeProb.CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ
    (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε
  have hS := (isOpen_setOf_exists_lt_dist T (R₀ + 1) c).measurableSet
  have hleave : Q {ω | ∃ t ≤ T, R₀ + 1 < dist (H.1.interpolatedWalk
      (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω t) c} ≤
        ENNReal.ofReal ((δ : ℝ) / 2) := by
    calc _ = (Q.map fun ω => (H.1.interpolatedWalk
          (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω : Path 2))
            {f : Path 2 | ∃ t ≤ T, R₀ + 1 < dist (f t) c} :=
          (Measure.map_apply_of_aemeasurable hIm hS).symm
      _ ≤ _ := measure_exists_lt_dist_le_of_levyProkhorovEDist_lt c hκ0 hκe hlex'
      _ ≤ ENNReal.ofReal ((δ : ℝ) / 4) + ENNReal.ofReal ((δ : ℝ) / 4) :=
          add_le_add hR₀.le (ENNReal.ofReal_le_ofReal hκδ)
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  -- other point choices
  have hr : (T : ℝ) * m + Real.exp (-(T : ℝ)) < ((Real.toNNReal ((δ : ℝ) / 2) : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    have hTm : (T : ℝ) * m ≤ δ / 4 := by
      calc (T : ℝ) * m ≤ T * (δ / (4 * ((T : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hmδ (NNReal.coe_nonneg T)
        _ ≤ δ / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [NNReal.coe_nonneg T]
    linarith
  have hT3 := CellConfig.levyProkhorovEDist_interpolatedWalk_le_of_window H.2 hne hrec hpos hQ hp
    (p' := fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell))
    (fun K : H.1.cells => InvarianceAssembly.lexMin_mem (K : Cell)) hε c hm1 hmesh
    (β := Real.toNNReal ((δ : ℝ) / 2)) (r := Real.toNNReal ((δ : ℝ) / 2)) hr le_rfl hleave
  have hpath : levyProkhorovEDist (Q.map fun ω => (H.1.interpolatedWalk p ε ω : Path 2))
      ((target.pathLaw : Measure (Path 2)).map (translatePath c)) < δ := by
    refine (levyProkhorovEDist_triangle _ (Q.map fun ω => (H.1.interpolatedWalk
      (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω : Path 2)) _).trans_lt ?_
    refine (add_le_add hT3 hlex).trans_lt ?_
    show ENNReal.ofReal ((δ : ℝ) / 2) + ENNReal.ofReal (κ / 2) < (δ : ℝ≥0∞)
    rw [← ENNReal.ofReal_add (by positivity) (half_pos hκ0).le, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ').2 (by linarith)
  have hunb := CellConfig.ae_unbounded_interpolatedWalk hrec hpos hLB hp hε hQ
  rw [CellConfig.walkCurveLaw_eq_unboundedCurveLaw_interpolatedWalk hrec hpos hLB hp hε hQ]
  exact hTB c hKC _ hunb hpath

/-! ### Continuity of the Brownian curve laws in the starting point -/

/-- **The Brownian curve laws of Theorem 3.10 depend uniformly continuously on the starting point
on compact sets**: for every compact `C` and `θ > 0` there is `ρ > 0` with
`LP(brownianCurveLaw c', brownianCurveLaw c) ≤ 2θ` for `c ∈ C` and `|c' - c| < ρ`. -/
theorem exists_pos_levyProkhorovEDist_brownianCurveLaw_le (target : AnisotropicBrownianTarget)
    {C : Set Plane} (hC : IsCompact C) {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ c ∈ C, ∀ c' : Plane, dist c' c < ρ →
      levyProkhorovEDist (brownianCurveLaw target c') (brownianCurveLaw target c) ≤
        2 * (θ : ℝ≥0∞) := by
  obtain ⟨δ, hδ, hTB⟩ :=
    exists_pos_levyProkhorovEDist_unboundedCurveLaw_brownianCurveLaw_le target hC hθ
  have hδ' : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
  obtain ⟨T, hT⟩ := exists_exp_neg_lt (show (0 : ℝ) < δ / 4 by positivity)
  refine ⟨δ / (4 * ((T : ℝ) + 1)), by positivity, fun c hc c' hcc' => ?_⟩
  have hunb : ∀ᵐ f : Path 2 ∂((target.pathLaw : Measure (Path 2)).map (translatePath c')),
      ¬ Bornology.IsBounded (Set.range f) := by
    apply (ae_map_iff (continuous_translatePath c').measurable.aemeasurable
      (measurableSet_continuousMap_unbounded_range 0)).2
    filter_upwards [ae_unbounded_range_anisotropicBrownian target] with f hf
    exact unbounded_range_translatePath c' f hf
  rw [brownianCurveLaw_eq_unboundedCurveLaw target c']
  refine hTB c hc _ hunb ?_
  have hr' : ((Real.toNNReal (3 * (δ : ℝ) / 4) : ℝ≥0) : ℝ) = 3 * δ / 4 :=
    Real.coe_toNNReal _ (by positivity)
  have hTm : (T : ℝ) * (δ / (4 * ((T : ℝ) + 1))) ≤ δ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [NNReal.coe_nonneg T]
  have hlt : ∀ f : Path 2, edist (translatePath c' f) (translatePath c f) <
      (Real.toNNReal (3 * (δ : ℝ) / 4) : ℝ≥0∞) := by
    intro f
    have hd : dist (translatePath c' f) (translatePath c f) ≤
        (T : ℝ) * (δ / (4 * ((T : ℝ) + 1))) + Real.exp (-(T : ℝ)) := by
      rw [dUnifMetricSpace_dist]
      refine dUnif_le_of_forall_dist_le T fun t _ => ?_
      show dist (c' + f t) (c + f t) ≤ δ / (4 * ((T : ℝ) + 1))
      rw [dist_add_right]
      exact hcc'.le
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, hr']
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hbad : (target.pathLaw : Measure (Path 2))
      {f | ((Real.toNNReal (3 * (δ : ℝ) / 4) : ℝ≥0) : ℝ≥0∞) ≤
        edist (translatePath c' f) (translatePath c f)} = 0 :=
    measure_mono_null (fun f hf => ((not_le.2 (hlt f)) hf).elim) measure_empty
  have h := LatticeProb.levyProkhorovEDist_map_le_of_bad (target.pathLaw : Measure (Path 2))
    (continuous_translatePath c').measurable (continuous_translatePath c).measurable
    (Real.toNNReal (3 * (δ : ℝ) / 4)) (by rw [hbad]; positivity)
  refine h.trans_lt ?_
  rw [← ENNReal.ofReal_coe_nnreal, hr', ← ENNReal.ofReal_coe_nnreal (p := δ)]
  exact (ENNReal.ofReal_lt_ofReal_iff hδ').2 (by linarith)

end

end ReflectedGMS.GMS
