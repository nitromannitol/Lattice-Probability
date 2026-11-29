import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import LatticeProb.Prob.MarkovAndConditionalLaws.PathSpaceDUnif
import LatticeProb.Prob.BrownianBalls.BrownianScaling

/-!
# Brownian scaling of path laws in the Lévy–Prokhorov distance

The Lévy–Prokhorov distance between the images of two laws under a uniformly continuous map is
controlled by the distance between the laws. For the Brownian scaling `S_r f (t) = r⁻¹ f(r² t)` of
continuous planar paths with `1/2 ≤ r ≤ 2` the modulus is uniform in `r` for the local uniform
metric `dUnif`. This compares the rescaled walk of GMS (arXiv:1807.07515, Theorem 1.16) at a mesh
`ε` with the rescaled walk at the side of a dyadic square within a factor `2` of `ε⁻¹` (written
proof of the uniform-start step of GMS Theorem 3.10, "Uniform starting points for the GMS
invariance principle", section "From area fraction to all graph starts": coordinates divided by
`R`, where `L_k ≤ R < 2 L_k`).

## Main results

* `levyProkhorovEDist_map_le_of_uniformContinuous`: if `dist x y < δ` implies
  `dist (F x) (F y) < θ` and `δ ≤ θ`, then `LP(μ, ν) < δ` implies `LP(F μ, F ν) ≤ θ`.
* `pathSupDist_scaledBrownianPath_le`: the sup distance of the scaled paths on `[0, T]` is at most
  twice the sup distance on `[0, 4 T]`.
* `exists_pos_dUnif_scaledBrownianPath_lt`: Brownian scaling is uniformly continuous for `dUnif`,
  uniformly in `1/2 ≤ r ≤ 2`.
* `exists_pos_levyProkhorovEDist_map_scaledBrownianPath_le`: the same for the laws.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open LatticeProb

/-- **Lévy–Prokhorov distance under a uniformly continuous map.** If `dist x y < δ` implies
`dist (F x) (F y) < θ`, with `0 ≤ δ ≤ θ`, then laws within `δ` have images within `θ`. -/
theorem levyProkhorovEDist_map_le_of_uniformContinuous {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {F : X → Y} (hF : Measurable F) {δ θ : ℝ} (hδ0 : 0 ≤ δ)
    (hδθ : δ ≤ θ) (hδ : ∀ x y : X, dist x y < δ → dist (F x) (F y) < θ)
    {μ ν : Measure X} (hμν : levyProkhorovEDist μ ν < ENNReal.ofReal δ) :
    levyProkhorovEDist (μ.map F) (ν.map F) ≤ ENNReal.ofReal θ := by
  apply sInf_le
  intro B hB
  rw [ENNReal.toReal_ofReal (hδ0.trans hδθ)]
  have hsub : thickening (ENNReal.ofReal δ).toReal (F ⁻¹' B) ⊆ F ⁻¹' thickening θ B := by
    intro x hx
    rw [ENNReal.toReal_ofReal hδ0] at hx
    obtain ⟨a, ha, hxa⟩ := (mem_thickening_iff_exists_edist_lt _ _).1 hx
    refine Set.mem_preimage.2 ((mem_thickening_iff_exists_edist_lt _ _).2 ⟨F a, ha, ?_⟩)
    exact edist_lt_ofReal.2 (hδ x a (edist_lt_ofReal.1 hxa))
  rw [Measure.map_apply hF hB, Measure.map_apply hF hB,
    Measure.map_apply hF isOpen_thickening.measurableSet,
    Measure.map_apply hF isOpen_thickening.measurableSet]
  have hle : ENNReal.ofReal δ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal hδθ
  exact ⟨(left_measure_le_of_levyProkhorovEDist_lt hμν (hF hB)).trans
      (add_le_add (measure_mono hsub) hle),
    (right_measure_le_of_levyProkhorovEDist_lt hμν (hF hB)).trans
      (add_le_add (measure_mono hsub) hle)⟩

/-- **Brownian scaling and the sup distance.** For `1/2 ≤ r ≤ 2`, the scaled paths
`t ↦ r⁻¹ f(r² t)` are on `[0, T]` within twice the sup distance of the paths on `[0, 4 T]`. -/
theorem pathSupDist_scaledBrownianPath_le {r : ℝ≥0} (hr1 : 2⁻¹ ≤ r) (hr2 : r ≤ 2)
    (f g : BouRabeeGwynne.BrownianPath 2) (T : ℝ≥0) :
    pathSupDist T (BouRabeeGwynne.scaledBrownianPath r f)
        (BouRabeeGwynne.scaledBrownianPath r g) ≤
      2 * pathSupDist (4 * T) f g := by
  refine pathSupDist_le fun t ht => ?_
  have hr0' : (0 : ℝ≥0) < r := lt_of_lt_of_le (by norm_num) hr1
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 hr0'
  rw [BouRabeeGwynne.scaledBrownianPath_apply, BouRabeeGwynne.scaledBrownianPath_apply,
    dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
  have hinv : (r : ℝ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hr0 two_pos]
    exact_mod_cast hr1
  have hr4 : r ^ 2 ≤ 4 := by
    calc r ^ 2 ≤ 2 ^ 2 := by gcongr
      _ = 4 := by norm_num
  have ht' : r ^ 2 * t ≤ 4 * T := by gcongr
  exact mul_le_mul hinv (dist_le_pathSupDist f g ht') dist_nonneg two_pos.le

/-- **Brownian scaling is uniformly continuous for `dUnif`**, uniformly in `1/2 ≤ r ≤ 2`. -/
theorem exists_pos_dUnif_scaledBrownianPath_lt {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ θ ∧ ∀ r : ℝ≥0, 2⁻¹ ≤ r → r ≤ 2 →
      ∀ f g : BouRabeeGwynne.BrownianPath 2, dUnif f g < δ →
        dUnif (BouRabeeGwynne.scaledBrownianPath r f) (BouRabeeGwynne.scaledBrownianPath r g) <
          θ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / θ)
  obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, 2 / θ < (T : ℝ) := ⟨N, by simpa using hN⟩
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  obtain ⟨η, hη0, hTη⟩ : ∃ η : ℝ, 0 < η ∧ ((T : ℝ) + 1) * (2 * η) = θ / 2 :=
    ⟨θ / 4 * ((T : ℝ) + 1)⁻¹, mul_pos (div_pos hθ (by norm_num)) (inv_pos.2 hT1), by
      rw [show ((T : ℝ) + 1) * (2 * (θ / 4 * ((T : ℝ) + 1)⁻¹)) =
          θ / 2 * (((T : ℝ) + 1) * ((T : ℝ) + 1)⁻¹) by ring,
        mul_inv_cancel₀ hT1.ne', mul_one]⟩
  refine ⟨min (min (Real.exp (-(((4 * T : ℝ≥0) : ℝ) + 1))) η) θ,
    lt_min (lt_min (Real.exp_pos _) hη0) hθ, min_le_right _ _, ?_⟩
  intro r hr1 hr2 f g hfg
  have hsup : pathSupDist (4 * T) f g < η :=
    pathSupDist_lt_of_dUnif_lt (4 * T) (lt_of_lt_of_le hfg (min_le_left _ _))
  have hd : ∀ t ≤ T, dist (BouRabeeGwynne.scaledBrownianPath r f t)
      (BouRabeeGwynne.scaledBrownianPath r g t) ≤ 2 * η := fun t ht =>
    (dist_le_pathSupDist _ _ ht).trans
      ((pathSupDist_scaledBrownianPath_le hr1 hr2 f g T).trans (by linarith))
  have h1 := dUnif_le_of_forall_dist_le T hd
  have hexp : Real.exp (-(T : ℝ)) < θ / 2 := by
    have h2 : (T : ℝ) + 1 ≤ Real.exp T := Real.add_one_le_exp _
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith
  have hlin : (T : ℝ) * (2 * η) < θ / 2 := by nlinarith
  linarith

attribute [local instance] dUnifMetricSpace

/-- **Brownian scaling of laws in the Lévy–Prokhorov distance for `dUnif`**, uniformly in
`1/2 ≤ r ≤ 2`: for every `θ > 0` there is `δ > 0` such that laws within `δ` have Brownian-scaled
images within `θ`. -/
theorem exists_pos_levyProkhorovEDist_map_scaledBrownianPath_le {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ≥0, 2⁻¹ ≤ r → r ≤ 2 →
      ∀ μ ν : Measure (BouRabeeGwynne.BrownianPath 2),
        levyProkhorovEDist μ ν < ENNReal.ofReal δ →
          levyProkhorovEDist (μ.map (BouRabeeGwynne.scaledBrownianPath r))
            (ν.map (BouRabeeGwynne.scaledBrownianPath r)) ≤ ENNReal.ofReal θ := by
  obtain ⟨δ, hδ0, hδθ, hδ⟩ := exists_pos_dUnif_scaledBrownianPath_lt hθ
  exact ⟨δ, hδ0, fun r hr1 hr2 μ ν h =>
    levyProkhorovEDist_map_le_of_uniformContinuous
      (BouRabeeGwynne.measurable_scaledBrownianPath r) hδ0.le hδθ
      (fun f g hfg => hδ r hr1 hr2 f g hfg) h⟩

end ReflectedGMS.GMS
