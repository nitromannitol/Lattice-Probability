module

public import LatticeProb.LQG.CircleAverageApproximants.RecentredSquareMaximalMoment
public import LatticeProb.LQG.CircleAverageApproximants.CircleIncrementTripleIndependence
public import LatticeProb.LQG.MassMoments.LQGOnePieceScaling
public import LatticeProb.LQG.MassMoments.LQGMassMoment
public import LatticeProb.LQG.CircleAverageApproximants.RecentredSquareGeometry
public import LatticeProb.LQG.MatedCRT.GMCFacts.OuterMoment
public import LatticeProb.LQG.CircleAverageApproximants.RecentredSquareCountableSupFiniteness
public import LatticeProb.LQG.MassMoments.LQGBallMassRatioUniform
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

/-! # Spatial dependence of recentred square approximations -/

open MeasureTheory Set
open scoped ENNReal
open QuantumZipper
open MatedCRTHarmonic.GMCFacts LQGMetric.DGMC LQGMetric.DGMC.Neg3

namespace LatticeProb.LQG

/-- Recentering multiplies an approximation on a fixed measurable set by the
exponential of the circle average at the center. -/
theorem lqgApprox_recentred_eq_mul {Ω : Type*} (H : ℝ → ℂ → Ω → ℝ)
    (ω : Ω) (γ : ℝ) {ε r : ℝ}
    (z : ℂ) {S : Set ℂ} (hS : MeasurableSet S) :
    lqgApprox γ (fun s w => H (ε * s) w ω - H ε z ω) (r / ε) S =
      ENNReal.ofReal (Real.exp (-γ * H ε z ω)) *
        lqgApprox γ (fun s w => H (ε * s) w ω) (r / ε) S := by
  rw [lqgApprox, lqgApprox, withDensity_apply _ hS, withDensity_apply _ hS]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  have he : Real.exp (γ * (H (ε * (r / ε)) w ω - H ε z ω)) =
      Real.exp (-γ * H ε z ω) * Real.exp (γ * H (ε * (r / ε)) w ω) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- For each fixed measurable set the recentred approximation is continuous
in the recentering point whenever the circle averages are spatially continuous. -/
theorem continuous_lqgApprox_recentred_fixed_set {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P) (ω : Ω) (γ : ℝ)
    {ε r : ℝ} (hε : 0 < ε) {S : Set ℂ} (hS : MeasurableSet S)
    (hfinite : lqgApprox γ (fun s w => H (ε * s) w ω) (r / ε) S ≠ ⊤) :
    Continuous (fun z => lqgApprox γ (fun s w => H (ε * s) w ω - H ε z ω)
      (r / ε) S) := by
  simp_rw [lqgApprox_recentred_eq_mul H ω γ _ hS]
  apply (ENNReal.continuous_mul_const hfinite).comp
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (hH.continuous ε hε ω)))

/-- A bounded set has finite approximation mass for the same field. -/
theorem lqgApprox_rescaled_apply_ne_top_of_isBounded {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P) (ω : Ω) (γ : ℝ)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {S : Set ℂ}
    (hS : Bornology.IsBounded S) :
    lqgApprox γ (fun s w => H (ε * s) w ω) (r / ε) S ≠ ⊤ := by
  have hc : Continuous (fun w => H (ε * (r / ε)) w ω) := by
    rw [mul_div_cancel₀ r hε.ne']
    exact hH.continuous r hr ω
  let : IsLocallyFiniteMeasure (lqgApprox γ (fun s w => H (ε * s) w ω) (r / ε)) := by
    unfold lqgApprox
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hc)))
  exact hS.measure_lt_top.ne

/-- The same approximation on a fixed bounded measurable set is continuous
in the recentering point. -/
theorem continuous_lqgApprox_recentred_of_isBounded {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P) (ω : Ω) (γ : ℝ)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {S : Set ℂ}
    (hS : MeasurableSet S) (hbounded : Bornology.IsBounded S) :
    Continuous (fun z => lqgApprox γ (fun s w => H (ε * s) w ω - H ε z ω)
      (r / ε) S) :=
  continuous_lqgApprox_recentred_fixed_set hH ω γ hε hS
    (lqgApprox_rescaled_apply_ne_top_of_isBounded hH ω γ hε hr hbounded)

/-- A set containing a centered square bounds its normalized recentred mass. -/
theorem normalized_recentred_square_mass_le_of_subset {Ω : Type*}
    (H : ℝ → ℂ → Ω → ℝ) (γ : ℝ) (z : ℂ) (m k : ℕ) (ω : Ω)
    {S : Set ℂ} (hS : MeasurableSet S)
    (hsub : sqQ (sqCorner z (radius m)) m ⊆ S) :
    normalizedRecentredSquareMass H γ z m k ω ≤
      ENNReal.ofReal ((2 * radius m)⁻¹ ^ 2) *
        (ENNReal.ofReal (Real.exp (-γ * H (2 * radius m) z ω)) *
          lqgApprox γ (fun s w => H (2 * radius m * s) w ω)
            (radius (m + k) / (2 * radius m)) S) := by
  unfold normalizedRecentredSquareMass
  gcongr
  calc
    _ ≤ lqgApprox γ (fun s w => H (2 * radius m * s) w ω -
        H (2 * radius m) z ω) (radius (m + k) / (2 * radius m)) S := measure_mono hsub
    _ = _ := lqgApprox_recentred_eq_mul H ω γ z hS

/-- On a compact set of centers, every fixed level of the normalized
recentred square approximation is bounded simultaneously. -/
theorem exists_compact_bound_normalized_recentred_square_mass {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P) (ω : Ω) (γ : ℝ)
    (K : Set ℂ) (hK : IsCompact K) (m k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K,
      normalizedRecentredSquareMass H γ z m k ω ≤ C := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball (0 : ℂ) |>.1 hK.isBounded
  let S : Set ℂ := Metric.closedBall 0 (R + radius m)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hsub : ∀ z ∈ K, sqQ (sqCorner z (radius m)) m ⊆ S := by
    intro z hz w hw
    have hz' : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hz
    have hw' := norm_sub_le_of_mem_centred_sqQ z m hw
    show w ∈ Metric.closedBall 0 (R + radius m)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R + radius m := by linarith
  have hε : 0 < 2 * radius m := mul_pos (by norm_num) (radius_pos m)
  have hr : 0 < radius (m + k) := radius_pos _
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    ((Real.continuous_exp.comp (continuous_const.mul (hH.continuous _ hε ω))).continuousOn)
  let M := lqgApprox γ (fun s w => H (2 * radius m * s) w ω)
    (radius (m + k) / (2 * radius m)) S
  have hM : M ≠ ⊤ := lqgApprox_rescaled_apply_ne_top_of_isBounded hH ω γ hε hr
    Metric.isBounded_closedBall
  refine ⟨ENNReal.ofReal ((2 * radius m)⁻¹ ^ 2) * (ENNReal.ofReal B * M),
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)), ?_⟩
  intro z hz
  refine (normalized_recentred_square_mass_le_of_subset H γ z m k ω hS (hsub z hz)).trans ?_
  gcongr
  exact hB ⟨z, hz, rfl⟩

/-- Finitely many levels admit one bound over every center in a compact set. -/
theorem exists_compact_finset_bound_normalized_recentred_square_mass {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P) (ω : Ω) (γ : ℝ)
    (K : Set ℂ) (hK : IsCompact K) (m : ℕ) (T : Finset ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ k ∈ T,
      normalizedRecentredSquareMass H γ z m k ω ≤ C := by
  classical
  choose C hC using fun k => exists_compact_bound_normalized_recentred_square_mass hH ω γ K hK m k
  refine ⟨T.sup C, (Finset.sup_lt_iff bot_lt_top).2 (fun k _ => (hC k).1), ?_⟩
  intro z hz k hk
  exact ((hC k).2 z hz).trans (Finset.le_sup (f := C) hk)

/-- A disk at a dyadic scale is covered by sixteen squares of that scale. -/
theorem ball_subset_iUnion_sqQ (z : ℂ) (m : ℕ) :
    Metric.ball z (2 * radius m) ⊆
      ⋃ c ∈ corners16, sqQ (z + radius m • c) m := by
  intro w hw
  have hr : 0 < radius m := radius_pos m
  let u : ℂ := (radius m)⁻¹ • (w - z)
  have hu : u ∈ Metric.ball (0 : ℂ) 2 := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    apply (inv_mul_lt_iff₀ hr).2
    linarith
  obtain ⟨c, hc, hmem⟩ := Set.mem_iUnion₂.mp (ball_two_subset_corners16 hu)
  apply Set.mem_iUnion₂.mpr
  refine ⟨c, hc, ?_⟩
  have hc0 : u - c ∈ cell0 := by
    simpa only [sqQ, QuantumZipper.radius, pow_zero, inv_one, one_smul, mem_ofPred_eq] using hmem
  change (radius m)⁻¹ • (w - (z + radius m • c)) ∈ cell0
  convert hc0 using 1
  simp only [u, sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Every centered square of a fixed scale over a compact set is covered by
one finite family of squares of that scale. -/
theorem exists_finset_sqQ_cover_compact (K : Set ℂ) (hK : IsCompact K) (m : ℕ) :
    ∃ A : Finset ℂ, ∀ z ∈ K, sqQ (sqCorner z (radius m)) m ⊆
      ⋃ a ∈ A, sqQ a m := by
  classical
  have hr : 0 < radius m := radius_pos m
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun z : ℂ => Metric.ball z (radius m))
    (fun _ => Metric.isOpen_ball) (by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hr⟩)
  refine ⟨T.biUnion (fun x => corners16.image fun c => x + radius m • c), ?_⟩
  intro z hz w hw
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hT hz)
  have hzx' : ‖z - x‖ < radius m := by simpa [Metric.mem_ball, dist_eq_norm] using hzx
  have hwz := norm_sub_le_of_mem_centred_sqQ z m hw
  have hwx : w ∈ Metric.ball x (2 * radius m) := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖w - x‖ = ‖(w - z) + (z - x)‖ := by congr 1; abel
      _ ≤ ‖w - z‖ + ‖z - x‖ := norm_add_le _ _
      _ < 2 * radius m := by linarith
  obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp (ball_subset_iUnion_sqQ x m hwx)
  apply Set.mem_iUnion₂.mpr
  refine ⟨x + radius m • c, ?_, hwc⟩
  exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩

/-- The centered squares over a bounded disk admit a cover whose cardinality
is bounded in terms of the disk radius and the dyadic scale. -/
theorem exists_finset_sqQ_cover_ball (R : ℝ) (hR : 0 < R) (m : ℕ) :
    ∃ A : Finset ℂ, (A.card : ℝ) ≤
        (corners16.card : ℝ) * (4 * R / radius m + 1) ^ 2 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, sqQ (sqCorner z (radius m)) m ⊆
        ⋃ a ∈ A, sqQ a m := by
  classical
  have hr : 0 < radius m := radius_pos m
  obtain ⟨G, hGcard, hGcov⟩ := LQGBallMassRatioUniform.exists_ball_grid hR hr
  let A := G.biUnion (fun x => corners16.image fun c => x + radius m • c)
  refine ⟨A, ?_, ?_⟩
  · have hc : A.card ≤ G.card * corners16.card := by
      calc
        A.card ≤ ∑ x ∈ G, (corners16.image fun c => x + radius m • c).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ G, corners16.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = G.card * corners16.card := by simp
    have hc' : (A.card : ℝ) ≤ (G.card : ℝ) * (corners16.card : ℝ) := by exact_mod_cast hc
    calc
      (A.card : ℝ) ≤ (G.card : ℝ) * (corners16.card : ℝ) := hc'
      _ ≤ (corners16.card : ℝ) * (4 * R / radius m + 1) ^ 2 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ corners16.card by positivity)
          (sub_nonneg.mpr hGcard)]
  · intro z hz w hw
    obtain ⟨x, hx, hzx⟩ := hGcov z hz
    have hzx' : ‖z - x‖ < radius m := by simpa [dist_eq_norm] using hzx
    have hwz := norm_sub_le_of_mem_centred_sqQ z m hw
    have hwx : w ∈ Metric.ball x (2 * radius m) := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖w - x‖ = ‖(w - z) + (z - x)‖ := by congr 1; abel
        _ ≤ ‖w - z‖ + ‖z - x‖ := norm_add_le _ _
        _ < 2 * radius m := by linarith
    obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp (ball_subset_iUnion_sqQ x m hwx)
    apply Set.mem_iUnion₂.mpr
    refine ⟨x + radius m • c, ?_, hwc⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩

/-- A bounded disk has a quantitative square cover in which each centered
square is covered by a uniformly bounded subfamily. -/
theorem exists_finset_sqQ_local_cover_ball (R : ℝ) (hR : 0 < R) (m : ℕ) :
    ∃ A : Finset ℂ, (A.card : ℝ) ≤
        (corners16.card : ℝ) * (4 * R / radius m + 1) ^ 2 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, ∃ B : Finset ℂ,
        B ⊆ A ∧ B.card ≤ corners16.card ∧
          sqQ (sqCorner z (radius m)) m ⊆ ⋃ b ∈ B, sqQ b m := by
  classical
  have hr : 0 < radius m := radius_pos m
  obtain ⟨G, hGcard, hGcov⟩ := LQGBallMassRatioUniform.exists_ball_grid hR hr
  let A := G.biUnion (fun x => corners16.image fun c => x + radius m • c)
  refine ⟨A, ?_, ?_⟩
  · have hc : A.card ≤ G.card * corners16.card := by
      calc
        A.card ≤ ∑ x ∈ G, (corners16.image fun c => x + radius m • c).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ G, corners16.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = G.card * corners16.card := by simp
    have hc' : (A.card : ℝ) ≤ (G.card : ℝ) * (corners16.card : ℝ) := by exact_mod_cast hc
    calc
      (A.card : ℝ) ≤ (G.card : ℝ) * (corners16.card : ℝ) := hc'
      _ ≤ (corners16.card : ℝ) * (4 * R / radius m + 1) ^ 2 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ corners16.card by positivity)
          (sub_nonneg.mpr hGcard)]
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := hGcov z hz
    refine ⟨corners16.image (fun c => x + radius m • c), ?_, Finset.card_image_le, ?_⟩
    · intro b hb
      exact Finset.mem_biUnion.mpr ⟨x, hx, hb⟩
    · intro w hw
      have hzx' : ‖z - x‖ < radius m := by simpa [dist_eq_norm] using hzx
      have hwz := norm_sub_le_of_mem_centred_sqQ z m hw
      have hwx : w ∈ Metric.ball x (2 * radius m) := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc
          ‖w - x‖ = ‖(w - z) + (z - x)‖ := by congr 1; abel
          _ ≤ ‖w - z‖ + ‖z - x‖ := norm_add_le _ _
          _ < 2 * radius m := by linarith
      obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp (ball_subset_iUnion_sqQ x m hwx)
      exact Set.mem_iUnion₂.mpr ⟨x + radius m • c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hwc⟩

/-- Changing the center multiplies the approximation by the exponential of
the difference of the two circle averages. -/
theorem lqgApprox_recentred_eq_mul_recentred {Ω : Type*} (H : ℝ → ℂ → Ω → ℝ)
    (ω : Ω) (γ : ℝ) {ε r : ℝ} (z v : ℂ) {S : Set ℂ} (hS : MeasurableSet S) :
    lqgApprox γ (fun s w => H (ε * s) w ω - H ε z ω) (r / ε) S =
      ENNReal.ofReal (Real.exp (γ * (H ε v ω - H ε z ω))) *
        lqgApprox γ (fun s w => H (ε * s) w ω - H ε v ω) (r / ε) S := by
  rw [lqgApprox, lqgApprox, withDensity_apply _ hS, withDensity_apply _ hS]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  have he : Real.exp (γ * (H (ε * (r / ε)) w ω - H ε z ω)) =
      Real.exp (γ * (H ε v ω - H ε z ω)) *
        Real.exp (γ * (H (ε * (r / ε)) w ω - H ε v ω)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- A finite cover compares a moving square with fixed squares of the same
scale, using the same circle-average field at every level. -/
theorem normalized_recentred_square_mass_le_sum_of_cover {Ω : Type*}
    (H : ℝ → ℂ → Ω → ℝ) (γ : ℝ) (z : ℂ) (m k : ℕ) (ω : Ω)
    (A : Finset ℂ) (hcover : sqQ (sqCorner z (radius m)) m ⊆
      ⋃ a ∈ A, sqQ a m) :
    normalizedRecentredSquareMass H γ z m k ω ≤
      ∑ a ∈ A, ENNReal.ofReal (Real.exp (γ *
        (H (2 * radius m) (a + radius m • sqCentre) ω - H (2 * radius m) z ω))) *
        normalizedRecentredSquareMass H γ (a + radius m • sqCentre) m k ω := by
  let ε : ℝ := 2 * radius m
  let r : ℝ := radius (m + k)
  let α : ℝ≥0∞ := ENNReal.ofReal (ε⁻¹ ^ 2)
  let μ := lqgApprox γ (fun s w => H (ε * s) w ω - H ε z ω) (r / ε)
  have hle : μ (sqQ (sqCorner z (radius m)) m) ≤ ∑ a ∈ A, μ (sqQ a m) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le A (fun a => sqQ a m))
  change α * μ (sqQ (sqCorner z (radius m)) m) ≤ _
  calc
    _ ≤ α * ∑ a ∈ A, μ (sqQ a m) := by gcongr
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have heq : sqCorner (a + radius m • sqCentre) (radius m) = a := by simp [sqCorner]
      change α * lqgApprox γ (fun s w => H (ε * s) w ω - H ε z ω) (r / ε) (sqQ a m) = _
      rw [lqgApprox_recentred_eq_mul_recentred H ω γ z (a + radius m • sqCentre)
        (measurableSet_sqQ a m)]
      unfold normalizedRecentredSquareMass
      rw [heq]
      change α * (_ * _) = _ * (α * _)
      exact mul_left_comm _ _ _

/-- Almost surely, the masses at all approximation levels are uniformly
bounded over a compact set of centers, simultaneously for every scale. -/
theorem ae_exists_compact_bound_iSup_normalized_recentred_square_mass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) (K : Set ℂ) (hK : IsCompact K) :
    ∀ᵐ ω ∂P, ∀ m, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ k,
      normalizedRecentredSquareMass H γ z m k ω ≤ C := by
  classical
  apply ae_all_iff.mpr
  intro m
  obtain ⟨A, hA⟩ := exists_finset_sqQ_cover_compact K hK m
  let v : ℂ → ℂ := fun a => a + radius m • sqCentre
  let D : Set ℂ := v '' (A : Set ℂ)
  have hD : D.Countable := A.finite_toSet.countable.image v
  filter_upwards [ae_iSup_normalized_recentred_square_mass_ne_top_of_countable
    hH hHm hγ hγ2 hp hpq hq D hD] with ω hω
  have hε : 0 < 2 * radius m := mul_pos (by norm_num) (radius_pos m)
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    ((Real.continuous_exp.comp (continuous_const.mul (hH.continuous _ hε ω))).continuousOn)
  let F : ℂ → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (Real.exp (γ * H (2 * radius m) (v a) ω)) * ENNReal.ofReal B *
      (⨆ k, normalizedRecentredSquareMass H γ (v a) m k ω)
  have hF : ∀ a ∈ A, F a ≠ ⊤ := by
    intro a ha
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    exact hω (v a) ⟨a, ha, rfl⟩ m
  refine ⟨∑ a ∈ A, F a, lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr hF), ?_⟩
  intro z hz k
  refine (normalized_recentred_square_mass_le_sum_of_cover H γ z m k ω A (hA z hz)).trans ?_
  apply Finset.sum_le_sum
  intro a ha
  have hexp : Real.exp (γ * (H (2 * radius m) (v a) ω - H (2 * radius m) z ω)) ≤
      Real.exp (γ * H (2 * radius m) (v a) ω) * B := by
    have heq : γ * (H (2 * radius m) (v a) ω - H (2 * radius m) z ω) =
        γ * H (2 * radius m) (v a) ω + -γ * H (2 * radius m) z ω := by ring
    rw [heq, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hB ⟨z, hz, rfl⟩) (Real.exp_nonneg _)
  have hc := ENNReal.ofReal_le_ofReal hexp
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)] at hc
  change _ * normalizedRecentredSquareMass H γ (v a) m k ω ≤ F a
  dsimp only [F]
  exact mul_le_mul' hc (le_iSup (fun k => normalizedRecentredSquareMass H γ (v a) m k ω) k)

/-- A coarse circle increment is independent of the family of recentred
circle averages whose circles lie inside the smaller circle. -/
theorem indepFun_coarse_increment_recentred_family
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (z : ℂ) :
    ProbabilityTheory.IndepFun (fun ω => H r z ω - H 1 z ω)
      (fun ω (a : {a : ℝ × ℂ // 0 < a.1 ∧ ‖a.2 - z‖ + a.1 ≤ r}) =>
        H a.1.1 a.1.2 ω - H r z ω) P := by
  classical
  let X : Set.Ioi (0 : ℝ) × ℂ → Ω → ℝ := fun a => H a.1 a.2
  have hX : ProbabilityTheory.IsGaussianProcess X P := hH.isGaussianProcess
  have hD : (fun ω => H r z ω - H 1 z ω) ∈ Submodule.span ℝ (Set.range X) :=
    LatticeProb.GaussIndep.fun_sub_mem_span_range X (⟨r, hr⟩, z) (⟨1, by norm_num⟩, z)
  have hB : ∀ a : {a : ℝ × ℂ // 0 < a.1 ∧ ‖a.2 - z‖ + a.1 ≤ r},
      (fun ω => H a.1.1 a.1.2 ω - H r z ω) ∈ Submodule.span ℝ (Set.range X) := by
    intro a
    exact LatticeProb.GaussIndep.fun_sub_mem_span_range X (⟨a.1.1, a.2.1⟩, a.1.2) (⟨r, hr⟩, z)
  apply LatticeProb.GaussIndep.indepFun_real_of_mem_span_of_covariance_eq_zero hX hD hB
  intro a
  have hinside1 : ‖a.1.2 - z‖ + a.1.1 ≤ (1 : ℝ) := le_trans a.2.2 hr1
  rw [covariance_increment_recentred hH hr (by norm_num) a.2.1 hr,
    LQGMetric.CircleAvg.circCov_comm hr a.2.1,
    LQGMetric.CircleAvg.circCov_comm (by norm_num) a.2.1,
    circCov_of_inside a.2.1 hr a.2.2,
    circCov_of_inside a.2.1 (by norm_num) hinside1,
    MatedCRTHarmonic.MoTPort.ConeArea6.circCov_same hr hr,
    MatedCRTHarmonic.MoTPort.ConeArea6.circCov_same (by norm_num) hr]
  simp [max_self, max_eq_right hr1]

/-- The coarse circle increment is independent of the maximal normalized
recentred mass on the centered square. -/
theorem indepFun_coarse_increment_iSup_normalized_recentred_square_mass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P) (γ : ℝ) (z : ℂ) (m : ℕ)
    (hm : 2 * radius m ≤ 1) :
    ProbabilityTheory.IndepFun (fun ω => H (2 * radius m) z ω - H 1 z ω)
      (fun ω => ⨆ k, normalizedRecentredSquareMass H γ z m k ω) P := by
  classical
  let ε := 2 * radius m
  have hε : 0 < ε := mul_pos (by norm_num) (radius_pos m)
  let A := {a : ℝ × ℂ // 0 < a.1 ∧ ‖a.2 - z‖ + a.1 ≤ ε}
  let Y : Ω → A → ℝ := fun ω a => H a.1.1 a.1.2 ω - H ε z ω
  have hind := indepFun_coarse_increment_recentred_family hH hε hm z
  have hcont0 : ∀ k ω, Continuous (fun w : ℂ => H (radius (m + k)) w ω) :=
    fun k ω => hH.continuous _ (radius_pos (m + k)) ω
  let 𝒢 : MeasurableSpace Ω := MeasurableSpace.comap Y MeasurableSpace.pi
  let S := sqQ (sqCorner z (radius m)) m
  have hS : MeasurableSet S := measurableSet_sqQ _ _
  have hfinite : IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℂ) : Measure S) :=
    ⟨by rw [(MeasurableEmbedding.subtype_coe hS).comap_apply, Subtype.coe_image_univ]
        change volume (sqQ (sqCorner z (radius m)) m) < ⊤
        rw [volume_centred_sqQ]; exact ENNReal.ofReal_lt_top⟩
  let J (k : ℕ) (w : S) : A := ⟨(radius (m + k), w.1), radius_pos _,
    norm_add_radius_le_of_mem_centred_sqQ z (by dsimp [ε]; linarith [radius_pos m]) k w.2⟩
  have hY : ∀ k (w : S), Measurable[𝒢] (fun ω => Y ω (J k w)) := fun k w =>
    (measurable_pi_apply (J k w)).comp (comap_measurable Y)
  have hcont : ∀ k ω, Continuous (fun w : S => Y ω (J k w)) := by
    intro k ω
    exact ((hcont0 k ω).comp continuous_subtype_val).sub continuous_const
  have hM : ∀ k, Measurable[𝒢] (normalizedRecentredSquareMass H γ z m k) := by
    intro k
    let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal
      ((radius (m + k) / ε) ^ (γ ^ 2 / 2) * Real.exp (γ * x))
    have hF : Measurable F := Measurable.ennreal_ofReal (by fun_prop)
    have hI : Measurable[𝒢] (fun ω => ∫⁻ w : S, F (Y ω (J k w))
        ∂(Measure.comap Subtype.val (volume : Measure ℂ))) :=
      LatticeProb.measurable_lintegral_of_continuous _ (hcont k) (hY k) hF
    have heq : normalizedRecentredSquareMass H γ z m k = fun ω =>
        ENNReal.ofReal (ε⁻¹ ^ 2) * ∫⁻ w : S, F (Y ω (J k w))
          ∂(Measure.comap Subtype.val (volume : Measure ℂ)) := by
      funext ω
      unfold normalizedRecentredSquareMass lqgApprox
      rw [withDensity_apply _ hS, ← lintegral_subtype_comap hS]
      simp only [F, Y, J, ε, mul_div_cancel₀ _ hε.ne']
    rw [heq]
    exact hI.const_mul _
  exact ProbabilityTheory.indep_of_indep_of_le_right hind
    (measurable_iff_comap_le.1 (Measurable.iSup hM))

/-- The exponential moment of a coarse circle increment. -/
theorem lintegral_exp_coarse_circle_increment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (z : ℂ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (H r z ω - H 1 z ω))) ∂P =
      ENNReal.ofReal (r ^ (-(t ^ 2 / 2))) := by
  let : IsProbabilityMeasure P := hH.isProbabilityMeasure
  have hg : ProbabilityTheory.HasGaussianLaw (fun ω => H r z ω - H 1 z ω) P :=
    hH.isGaussianProcess.hasGaussianLaw_fun_sub (s := (⟨r, hr⟩, z)) (t := (⟨1, by norm_num⟩, z))
  have hmean : ∫ ω, (H r z ω - H 1 z ω) ∂P = 0 := by
    simpa using integral_recentred hH 1 (by norm_num) hr z z
  have hv : ProbabilityTheory.variance (fun ω => H r z ω - H 1 z ω) P = -Real.log r := by
    rw [← ProbabilityTheory.covariance_self hg.aemeasurable,
      cov_recentred hH (by norm_num) hr hr z z z,
      MatedCRTHarmonic.MoTPort.ConeArea6.circCov_same hr hr,
      MatedCRTHarmonic.MoTPort.ConeArea6.circCov_same hr (by norm_num),
      MatedCRTHarmonic.MoTPort.ConeArea6.circCov_same (by norm_num) hr,
      MatedCRTHarmonic.MoTPort.ConeArea6.circCov_same (by norm_num) (by norm_num)]
    simp [max_self, max_eq_left hr1, max_eq_right hr1]
  obtain ⟨hint, he⟩ := integral_exp_mul_of_hasGaussianLaw hg hmean t
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ =>
    (Real.exp_pos _).le), he, hv, Real.rpow_def_of_pos hr]
  congr 1
  ring

/-- A joint moment bound for the coarse circle exponential and maximal
normalized square mass, uniform in the center and scale. -/
theorem exists_lintegral_exp_coarse_mul_iSup_square_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (z : ℂ) (m : ℕ), 2 * radius m ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((p * γ) *
        (H (2 * radius m) z ω - H 1 z ω))) *
        (⨆ k, normalizedRecentredSquareMass H γ z m k ω) ^ p ∂P) ≤
      ENNReal.ofReal ((2 * radius m) ^ (-((p * γ) ^ 2 / 2))) * C := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_lintegral_iSup_normalized_recentred_square_rpow_le hH hHm hγ hγ2 hp hpq hq
  refine ⟨C, hC, ?_⟩
  intro z m hm
  have hε : 0 < 2 * radius m := mul_pos (by norm_num) (radius_pos m)
  have hφ : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp ((p * γ) * x))) := by
    fun_prop
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp ((p * γ) *
      (H (2 * radius m) z ω - H 1 z ω)))) P :=
    (hφ.comp ((hHm (2 * radius m) z).sub (hHm 1 z))).aemeasurable
  have hg : AEMeasurable (fun ω => (⨆ k, normalizedRecentredSquareMass H γ z m k ω) ^ p) P := by
    apply AEMeasurable.pow_const
    apply AEMeasurable.iSup
    intro k
    exact ((measurable_recentred_square_mass hH hHm γ (2 * radius m) hε.ne' z m k).const_mul _).aemeasurable
  have hi := (indepFun_coarse_increment_iSup_normalized_recentred_square_mass hH γ z m hm).comp
    hφ (measurable_id.pow_const p)
  rw [ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hf hg hi,
    lintegral_exp_coarse_circle_increment hH hε hm z (p * γ)]
  exact mul_le_mul' le_rfl (hbound z m).1

/-- Rescaling and recentering express the original approximation on the same set. -/
theorem lqgApprox_eq_mul_recentred_rescaled {Ω : Type*}
    (H : ℝ → ℂ → Ω → ℝ) (ω : Ω) (γ : ℝ) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (z : ℂ) {S : Set ℂ} (hS : MeasurableSet S) :
    lqgApprox γ (fun s w => H s w ω) r S =
      ENNReal.ofReal (ε ^ (γ ^ 2 / 2) * Real.exp (γ * H ε z ω)) *
        lqgApprox γ (fun s w => H (ε * s) w ω - H ε z ω) (r / ε) S := by
  rw [lqgApprox, lqgApprox, withDensity_apply _ hS, withDensity_apply _ hS,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_div_cancel₀ r hε.ne', Real.div_rpow hr.le hε.le,
    Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hε]
  rw [← Real.exp_sub]
  simp only [← Real.exp_add]
  congr 1
  ring

/-- An uncentered square approximation is the normalized recentred square
mass multiplied by its exact scale and circle-average factors. -/
theorem lqgApprox_square_eq_mul_normalized_recentred_square_mass {Ω : Type*}
    (H : ℝ → ℂ → Ω → ℝ) (ω : Ω) (γ : ℝ) (z : ℂ) (m k : ℕ) :
    lqgApprox γ (fun s w => H s w ω) (radius (m + k))
        (sqQ (sqCorner z (radius m)) m) =
      ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2) *
        Real.exp (γ * H (2 * radius m) z ω)) *
      (ENNReal.ofReal ((2 * radius m) ^ 2) * normalizedRecentredSquareMass H γ z m k ω) := by
  have hε : 0 < 2 * radius m := mul_pos (by norm_num) (radius_pos m)
  have hfactor : ENNReal.ofReal ((2 * radius m) ^ 2) *
      ENNReal.ofReal ((2 * radius m)⁻¹ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow,
      ENNReal.ofReal_one]
  rw [normalizedRecentredSquareMass, ← mul_assoc (ENNReal.ofReal ((2 * radius m) ^ 2)),
    hfactor, one_mul]
  exact lqgApprox_eq_mul_recentred_rescaled H ω γ hε (radius_pos _) z (measurableSet_sqQ _ _)

/-- Removing the unit-circle factor leaves a coarse increment times the
normalized recentred square mass. -/
theorem tilted_lqgApprox_square_eq {Ω : Type*}
    (H : ℝ → ℂ → Ω → ℝ) (ω : Ω) (γ : ℝ) (z : ℂ) (m k : ℕ) :
    ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
      lqgApprox γ (fun s w => H s w ω) (radius (m + k))
        (sqQ (sqCorner z (radius m)) m) =
      ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2) * (2 * radius m) ^ 2) *
        (ENNReal.ofReal (Real.exp (γ * (H (2 * radius m) z ω - H 1 z ω))) *
          normalizedRecentredSquareMass H γ z m k ω) := by
  have hε : 0 < 2 * radius m := mul_pos (by norm_num) (radius_pos m)
  have hf : ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
      ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2) *
        Real.exp (γ * H (2 * radius m) z ω)) * ENNReal.ofReal ((2 * radius m) ^ 2) =
      ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2) * (2 * radius m) ^ 2) *
        ENNReal.ofReal (Real.exp (γ * (H (2 * radius m) z ω - H 1 z ω))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (by positivity)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      _ = ((2 * radius m) ^ (γ ^ 2 / 2) * (2 * radius m) ^ 2) *
          (Real.exp (-γ * H 1 z ω) * Real.exp (γ * H (2 * radius m) z ω)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  rw [lqgApprox_square_eq_mul_normalized_recentred_square_mass]
  simp only [← mul_assoc]
  rw [hf]

/-- The maximal tilted square mass has a uniform scale-dependent positive
moment bound. -/
theorem exists_lintegral_iSup_tilted_square_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (z : ℂ) (m : ℕ), 2 * radius m ≤ 1 →
      (∫⁻ ω, (⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
        lqgApprox γ (fun s w => H s w ω) (radius (m + k))
          (sqQ (sqCorner z (radius m)) m)) ^ p ∂P) ≤
      ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2) * (2 * radius m) ^ 2) ^ p *
        (ENNReal.ofReal ((2 * radius m) ^ (-((p * γ) ^ 2 / 2))) * C) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_lintegral_exp_coarse_mul_iSup_square_rpow_le hH hHm hγ hγ2 hp hpq hq
  refine ⟨C, hC, ?_⟩
  intro z m hm
  have hp0 : 0 ≤ p := by linarith
  have heq (ω : Ω) :
      (⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
        lqgApprox γ (fun s w => H s w ω) (radius (m + k))
          (sqQ (sqCorner z (radius m)) m)) ^ p =
      ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2) * (2 * radius m) ^ 2) ^ p *
        (ENNReal.ofReal (Real.exp ((p * γ) * (H (2 * radius m) z ω - H 1 z ω))) *
          (⨆ k, normalizedRecentredSquareMass H γ z m k ω) ^ p) := by
    simp_rw [tilted_lqgApprox_square_eq H ω γ z m, ← ENNReal.mul_iSup]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp0, ← Real.exp_mul]
    congr 3
    ring
  simp_rw [heq, lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
  exact mul_le_mul' le_rfl (hbound z m hm)

/-- For every subcritical parameter there are admissible moments with a
strictly positive exponent after a two-dimensional union bound. -/
theorem exists_square_moment_exponents {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ p q κ : ℝ, 1 < p ∧ p < q ∧ q < 4 / γ ^ 2 ∧ 0 < κ ∧
      2 + p * κ < 2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2 := by
  let p : ℝ := 2 / γ
  let q : ℝ := (p + 4 / γ ^ 2) / 2
  let κ : ℝ := (2 - γ) ^ 2 / (2 * γ * p)
  have hp : 1 < p := by dsimp [p]; rw [lt_div_iff₀ hγ]; linarith
  have hpq : p < 4 / γ ^ 2 := by
    dsimp [p]
    rw [div_lt_div_iff₀ hγ (sq_pos_of_pos hγ)]
    nlinarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨p, q, κ, hp, ?_, ?_, hκ, ?_⟩
  · dsimp [q]; linarith
  · dsimp [q]; linarith
  · have hmargin : 0 < (2 - γ) ^ 2 / γ := by positivity
    have heq : 2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2 - 2 =
        (2 - γ) ^ 2 / γ := by dsimp [p]; field_simp; ring
    have hk : p * κ = (2 - γ) ^ 2 / (2 * γ) := by
      dsimp [κ]; field_simp
    rw [hk]
    have : (2 - γ) ^ 2 / (2 * γ) = ((2 - γ) ^ 2 / γ) / 2 := by ring
    rw [this]
    linarith

/-- The deterministic factor in the tilted square moment is a single power. -/
theorem tilted_square_moment_factor_eq {ε p γ : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (C : ℝ≥0∞) :
    ENNReal.ofReal (ε ^ (γ ^ 2 / 2) * ε ^ 2) ^ p *
        (ENNReal.ofReal (ε ^ (-((p * γ) ^ 2 / 2))) * C) =
      ENNReal.ofReal (ε ^ (2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2)) * C := by
  rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  congr 1
  congr 1
  rw [← Real.rpow_two ε, ← Real.rpow_add hε, ← Real.rpow_mul hε.le,
    ← Real.rpow_add hε]
  congr 1
  ring

/-- The maximal tilted square mass has the exact scale exponent predicted
by the Gaussian and normalized mass moments. -/
theorem exists_lintegral_iSup_tilted_square_rpow_le_power
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (z : ℂ) (m : ℕ), 2 * radius m ≤ 1 →
      (∫⁻ ω, (⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
        lqgApprox γ (fun s w => H s w ω) (radius (m + k))
          (sqQ (sqCorner z (radius m)) m)) ^ p ∂P) ≤
      ENNReal.ofReal ((2 * radius m) ^
        (2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2)) * C := by
  obtain ⟨C, hC, hbound⟩ := exists_lintegral_iSup_tilted_square_rpow_le
    hH hHm hγ hγ2 hp hpq hq
  refine ⟨C, hC, ?_⟩
  intro z m hm
  have ht := hbound z m hm
  rw [tilted_square_moment_factor_eq (mul_pos (by norm_num) (radius_pos m))
    (by linarith : 0 ≤ p) C] at ht
  exact ht

/-- A uniform tail estimate for maximal tilted square masses. -/
theorem exists_measure_iSup_tilted_square_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (z : ℂ) (m : ℕ), 2 * radius m ≤ 1 → ∀ t : ℝ, 0 < t →
      P {ω | ENNReal.ofReal t ≤ ⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
        lqgApprox γ (fun s w => H s w ω) (radius (m + k))
          (sqQ (sqCorner z (radius m)) m)} ≤
      (ENNReal.ofReal ((2 * radius m) ^
        (2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2)) * C) / ENNReal.ofReal (t ^ p) := by
  obtain ⟨C, hC, hmoment⟩ := exists_lintegral_iSup_tilted_square_rpow_le_power
    hH hHm hγ hγ2 hp hpq hq
  refine ⟨C, hC, ?_⟩
  intro z m hm t ht
  have hp0 : 0 < p := by linarith
  have hε : 0 < 2 * radius m := mul_pos (by norm_num) (radius_pos m)
  have hM : Measurable (fun ω => ⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
      lqgApprox γ (fun s w => H s w ω) (radius (m + k))
        (sqQ (sqCorner z (radius m)) m)) := by
    simp_rw [tilted_lqgApprox_square_eq]
    apply Measurable.iSup
    intro k
    have he : Measurable (fun ω => ENNReal.ofReal
        (Real.exp (γ * (H (2 * radius m) z ω - H 1 z ω)))) := by fun_prop
    exact (measurable_const.mul (he.mul
      ((measurable_recentred_square_mass hH hHm γ (2 * radius m) hε.ne' z m k).const_mul _)))
  have htpos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hsub : {ω | ENNReal.ofReal t ≤ ⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
      lqgApprox γ (fun s w => H s w ω) (radius (m + k))
        (sqQ (sqCorner z (radius m)) m)} ⊆
      {ω | ENNReal.ofReal (t ^ p) ≤ (⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
        lqgApprox γ (fun s w => H s w ω) (radius (m + k))
          (sqQ (sqCorner z (radius m)) m)) ^ p} := by
    intro ω hω
    have h := ENNReal.rpow_le_rpow hω hp0.le
    rwa [ENNReal.ofReal_rpow_of_nonneg ht.le hp0.le] at h
  calc
    _ ≤ P {ω | ENNReal.ofReal (t ^ p) ≤ (⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
        lqgApprox γ (fun s w => H s w ω) (radius (m + k))
          (sqQ (sqCorner z (radius m)) m)) ^ p} := measure_mono hsub
    _ ≤ (∫⁻ ω, (⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
        lqgApprox γ (fun s w => H s w ω) (radius (m + k))
          (sqQ (sqCorner z (radius m)) m)) ^ p ∂P) / ENNReal.ofReal (t ^ p) :=
      meas_ge_le_lintegral_div (hM.aemeasurable.pow_const p)
        (ENNReal.ofReal_pos.mpr htpos).ne' ENNReal.ofReal_ne_top
    _ ≤ _ := ENNReal.div_le_div_right (hmoment z m hm) _

/-- A union bound for maximal tilted square masses over finitely many centers. -/
theorem exists_measure_finset_sup_iSup_tilted_square_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (S : Finset ℂ) (m : ℕ), 2 * radius m ≤ 1 → ∀ t : ℝ, 0 < t →
      P {ω | ENNReal.ofReal t ≤ S.sup fun z => ⨆ k,
        ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
          lqgApprox γ (fun s w => H s w ω) (radius (m + k))
            (sqQ (sqCorner z (radius m)) m)} ≤
      (S.card : ℝ≥0∞) * ((ENNReal.ofReal ((2 * radius m) ^
        (2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2)) * C) / ENNReal.ofReal (t ^ p)) := by
  classical
  obtain ⟨C, hC, htail⟩ := exists_measure_iSup_tilted_square_le hH hHm hγ hγ2 hp hpq hq
  refine ⟨C, hC, ?_⟩
  intro S m hm t ht
  let E : ℂ → Set Ω := fun z => {ω | ENNReal.ofReal t ≤ ⨆ k,
    ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
      lqgApprox γ (fun s w => H s w ω) (radius (m + k))
        (sqQ (sqCorner z (radius m)) m)}
  have hsub : {ω | ENNReal.ofReal t ≤ S.sup fun z => ⨆ k,
      ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
        lqgApprox γ (fun s w => H s w ω) (radius (m + k))
          (sqQ (sqCorner z (radius m)) m)} ⊆ ⋃ z ∈ S, E z := by
    intro ω hω
    obtain ⟨z, hz, hz'⟩ := (Finset.le_sup_iff (ENNReal.ofReal_pos.mpr ht)).mp hω
    exact Set.mem_iUnion₂.mpr ⟨z, hz, hz'⟩
  calc
    _ ≤ P (⋃ z ∈ S, E z) := measure_mono hsub
    _ ≤ ∑ z ∈ S, P (E z) := measure_biUnion_finset_le S E
    _ ≤ ∑ _z ∈ S, (ENNReal.ofReal ((2 * radius m) ^
        (2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2)) * C) / ENNReal.ofReal (t ^ p) :=
      Finset.sum_le_sum fun z _ => htail z m hm t ht
    _ = _ := by simp

/-- The quantitative local square cover may be chosen with all its square
centers in one fixed bounded disk, independently of the scale. -/
theorem exists_finset_bounded_sqQ_local_cover_ball (R : ℝ) (hR : 0 < R) (m : ℕ) :
    ∃ A : Finset ℂ, (A.card : ℝ) ≤
        (corners16.card : ℝ) * (4 * R / radius m + 1) ^ 2 ∧
      (∀ a ∈ A, ‖a + radius m • sqCentre‖ ≤ R + 2) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, ∃ B : Finset ℂ,
        B ⊆ A ∧ B.card ≤ corners16.card ∧
          sqQ (sqCorner z (radius m)) m ⊆ ⋃ b ∈ B, sqQ b m := by
  classical
  obtain ⟨A, hcard, hcover⟩ := exists_finset_sqQ_local_cover_ball R hR m
  let A' := A.filter fun a => ‖a + radius m • sqCentre‖ ≤ R + 2
  refine ⟨A', ?_, ?_, ?_⟩
  · have hfilter : (A'.card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_le A _)
    exact hfilter.trans hcard
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro z hz
    obtain ⟨B, hBA, hBcard, hBcover⟩ := hcover z hz
    let B' := B.filter fun b => ‖b + radius m • sqCentre‖ ≤ R + 2
    refine ⟨B', ?_, (Finset.card_filter_le _ _).trans hBcard, ?_⟩
    · intro b hb
      obtain ⟨hb, hnorm⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hBA hb, hnorm⟩
    · intro w hw
      obtain ⟨b, hb, hwb⟩ := Set.mem_iUnion₂.mp (hBcover hw)
      have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hwz := norm_sub_le_of_mem_centred_sqQ z m hw
      have heq : sqCorner (b + radius m • sqCentre) (radius m) = b := by simp [sqCorner]
      have hwb' : w ∈ sqQ (sqCorner (b + radius m • sqCentre) (radius m)) m := by
        rwa [heq]
      have hwb'' := norm_sub_le_of_mem_centred_sqQ (b + radius m • sqCentre) m hwb'
      have hr1 : radius m ≤ 1 := by unfold radius; exact pow_le_one₀ (by norm_num) (by norm_num)
      have hn : ‖b + radius m • sqCentre‖ ≤ R + 2 := by
        have h1 := norm_sub_norm_le w z
        have h2 := norm_sub_norm_le (b + radius m • sqCentre) w
        rw [norm_sub_rev] at h2
        linarith
      exact Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hn⟩, hwb⟩

/-- Positive powers of dyadic square scales form a finite geometric series. -/
theorem tsum_ofReal_radius_rpow_ne_top {δ : ℝ} (hδ : 0 < δ) :
    (∑' m : ℕ, ENNReal.ofReal (radius m ^ δ)) ≠ ⊤ := by
  have heq (m : ℕ) : ENNReal.ofReal (radius m ^ δ) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ δ) ^ m := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
    congr 1
    unfold radius
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  simp_rw [heq]
  exact (tsum_geometric_lt_top.2
    (ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hδ))).ne

/-- The grid cardinality factor and threshold divide the moment power into
one residual power. -/
theorem square_grid_tail_factor_eq {r α κ p : ℝ} (hr : 0 < r) (C : ℝ≥0∞) :
    ENNReal.ofReal (r ^ (-2 : ℝ)) *
      ((ENNReal.ofReal (r ^ α) * C) / ENNReal.ofReal ((r ^ κ) ^ p)) =
    ENNReal.ofReal (r ^ (α - 2 - κ * p)) * C := by
  have ht : 0 < (r ^ κ) ^ p := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr κ) p
  calc
    _ = (ENNReal.ofReal (r ^ (-2 : ℝ)) * ENNReal.ofReal (r ^ α) *
        (ENNReal.ofReal ((r ^ κ) ^ p))⁻¹) * C := by rw [div_eq_mul_inv]; ring
    _ = ENNReal.ofReal (r ^ (-2 : ℝ) * r ^ α / (r ^ κ) ^ p) * C := by
      rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _))]
      congr 2
    _ = _ := by
      congr 2
      rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_sub hr]
      congr 1
      ring

/-- A quadratically growing deterministic family of centers has an
almost-sure eventual power bound for its tilted maximal square masses. -/
theorem ae_eventually_finset_tilted_square_power_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (S : ℕ → Finset ℂ) {A : ℝ≥0∞} (hA : A < ⊤)
    (hcard : ∀ m, ((S m).card : ℝ≥0∞) ≤ A * ENNReal.ofReal (radius m ^ (-2 : ℝ))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P, ∀ᶠ m in Filter.atTop,
      (S m).sup (fun z => ⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
        lqgApprox γ (fun s w => H s w ω) (radius (m + 1 + k))
          (sqQ (sqCorner z (radius (m + 1))) (m + 1))) <
        ENNReal.ofReal (radius m ^ κ) := by
  obtain ⟨p, q, κ, hp, hpq, hq, hκ, hexp⟩ := exists_square_moment_exponents hγ hγ2
  obtain ⟨C, hC, htail⟩ := exists_measure_finset_sup_iSup_tilted_square_le hH hHm hγ hγ2 hp hpq hq
  let α : ℝ := 2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2
  have hδ : 0 < α - 2 - κ * p := by dsimp [α]; nlinarith
  have hscale (m : ℕ) : 2 * radius (m + 1) = radius m := by
    unfold radius
    rw [pow_succ]
    ring
  have hr1 (m : ℕ) : radius m ≤ 1 := by unfold radius; exact pow_le_one₀ (by norm_num) (by norm_num)
  let E : ℕ → Set Ω := fun m => {ω | ENNReal.ofReal (radius m ^ κ) ≤
    (S m).sup fun z => ⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
      lqgApprox γ (fun s w => H s w ω) (radius (m + 1 + k))
        (sqQ (sqCorner z (radius (m + 1))) (m + 1))}
  have htail' (m : ℕ) : P (E m) ≤ (A * C) * ENNReal.ofReal (radius m ^ (α - 2 - κ * p)) := by
    have ht := htail (S m) (m + 1) (by rw [hscale]; exact hr1 m)
      (radius m ^ κ) (Real.rpow_pos_of_pos (radius_pos m) κ)
    rw [hscale] at ht
    calc
      P (E m) ≤ ((S m).card : ℝ≥0∞) *
          ((ENNReal.ofReal (radius m ^ α) * C) / ENNReal.ofReal ((radius m ^ κ) ^ p)) := ht
      _ ≤ (A * ENNReal.ofReal (radius m ^ (-2 : ℝ))) *
          ((ENNReal.ofReal (radius m ^ α) * C) / ENNReal.ofReal ((radius m ^ κ) ^ p)) :=
        mul_le_mul' (hcard m) le_rfl
      _ = (A * C) * ENNReal.ofReal (radius m ^ (α - 2 - κ * p)) := by
        rw [mul_assoc, square_grid_tail_factor_eq (radius_pos m) C]
        ring
  have hfin : (∑' m, P (E m)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum htail')
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hA.ne hC.ne) (tsum_ofReal_radius_rpow_ne_top hδ)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [MeasureTheory.ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with m hm
  exact lt_of_not_ge hm

/-- A bounded quantitative cover expressed by square centers, with a
uniformly bounded local subcover. -/
theorem exists_finset_bounded_centred_sqQ_local_cover_ball (R : ℝ) (hR : 0 < R) (m : ℕ) :
    ∃ S : Finset ℂ, (S.card : ℝ) ≤
        (corners16.card : ℝ) * (4 * R / radius m + 1) ^ 2 ∧
      (∀ v ∈ S, ‖v‖ ≤ R + 2) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, ∃ T : Finset ℂ,
        T ⊆ S ∧ T.card ≤ corners16.card ∧
          sqQ (sqCorner z (radius m)) m ⊆ ⋃ v ∈ T, sqQ (sqCorner v (radius m)) m := by
  classical
  obtain ⟨A, hcard, hbounded, hcover⟩ := exists_finset_bounded_sqQ_local_cover_ball R hR m
  let f : ℂ → ℂ := fun a => a + radius m • sqCentre
  let S := A.image f
  have hf (a : ℂ) : sqCorner (f a) (radius m) = a := by simp [f, sqCorner]
  refine ⟨S, ?_, ?_, ?_⟩
  · have hsc : (S.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_image_le (s := A) (f := f)
    exact hsc.trans hcard
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact hbounded a ha
  · intro z hz
    obtain ⟨B, hBA, hBcard, hBcover⟩ := hcover z hz
    refine ⟨B.image f, Finset.image_subset_image hBA,
      (Finset.card_image_le).trans hBcard, ?_⟩
    intro w hw
    obtain ⟨a, ha, hwa⟩ := Set.mem_iUnion₂.mp (hBcover hw)
    refine Set.mem_iUnion₂.mpr ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    rwa [hf]

/-- The cardinality bound for the square cover is quadratic in the inverse
of the preceding dyadic scale. -/
theorem square_cover_cardinal_scale_le (R : ℝ) (hR : 0 < R) (m : ℕ) :
    (corners16.card : ℝ) * (4 * R / radius (m + 1) + 1) ^ 2 ≤
      ((corners16.card : ℝ) * (8 * R + 1) ^ 2) * radius m ^ (-2 : ℝ) := by
  have hr := radius_pos m
  have hr1 : radius m ≤ 1 := by unfold radius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hscale : radius (m + 1) = radius m / 2 := by unfold radius; rw [pow_succ]; ring
  have hratio : 4 * R / radius (m + 1) + 1 = (8 * R + radius m) / radius m := by
    rw [hscale]
    field_simp
    ring
  have hratio_le : 4 * R / radius (m + 1) + 1 ≤ (8 * R + 1) / radius m := by
    rw [hratio]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  have hrnext := radius_pos (m + 1)
  have hsq : (4 * R / radius (m + 1) + 1) ^ 2 ≤ ((8 * R + 1) / radius m) ^ 2 := by
    gcongr
  calc
    _ ≤ (corners16.card : ℝ) * ((8 * R + 1) / radius m) ^ 2 := by gcongr
    _ = _ := by rw [Real.rpow_neg hr.le, Real.rpow_two]; field_simp

/-- On a deterministic sequence of bounded local covers, all tilted
square masses at finer approximation levels have an eventual power bound. -/
theorem exists_bounded_square_covers_ae_eventually_tilted_power
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (R : ℝ) (hR : 0 < R) :
    ∃ S : ℕ → Finset ℂ, (∀ m v, v ∈ S m → ‖v‖ ≤ R + 2) ∧
      (∀ m z, z ∈ Metric.ball (0 : ℂ) R → ∃ T : Finset ℂ,
        T ⊆ S m ∧ T.card ≤ corners16.card ∧
          sqQ (sqCorner z (radius (m + 1))) (m + 1) ⊆
            ⋃ v ∈ T, sqQ (sqCorner v (radius (m + 1))) (m + 1)) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P, ∀ᶠ m in Filter.atTop,
        (S m).sup (fun z => ⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
          lqgApprox γ (fun s w => H s w ω) (radius (m + 1 + k))
            (sqQ (sqCorner z (radius (m + 1))) (m + 1))) <
          ENNReal.ofReal (radius m ^ κ) := by
  classical
  choose S hS using fun m => exists_finset_bounded_centred_sqQ_local_cover_ball R hR (m + 1)
  refine ⟨S, fun m v hv => (hS m).2.1 v hv, fun m z hz => (hS m).2.2 z hz, ?_⟩
  let D : ℝ := (corners16.card : ℝ) * (8 * R + 1) ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply ae_eventually_finset_tilted_square_power_bound hH hHm hγ hγ2 S
    (A := ENNReal.ofReal D) ENNReal.ofReal_lt_top
  intro m
  have hc : ((S m).card : ℝ) ≤ D * radius m ^ (-2 : ℝ) :=
    ((hS m).1).trans (square_cover_cardinal_scale_le R hR m)
  calc
    ((S m).card : ℝ≥0∞) = ENNReal.ofReal ((S m).card : ℝ) := by simp
    _ ≤ ENNReal.ofReal (D * radius m ^ (-2 : ℝ)) := ENNReal.ofReal_le_ofReal hc
    _ = _ := ENNReal.ofReal_mul hD

/-- Almost surely, original square masses at all finer levels obey a
uniform positive-power bound over a bounded disk of centers. -/
theorem ae_exists_compact_center_fine_level_square_power_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (R : ℝ) (hR : 0 < R) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ m in Filter.atTop, ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ k,
        lqgApprox γ (fun s w => H s w ω) (radius (m + 1 + k))
          (sqQ (sqCorner z (radius (m + 1))) (m + 1)) ≤
            C * ENNReal.ofReal (radius m ^ κ) := by
  classical
  obtain ⟨S, hbounded, hcover, κ, hκ, hevent⟩ :=
    exists_bounded_square_covers_ae_eventually_tilted_power hH hHm hγ hγ2 R hR
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hevent] with ω hω
  have hcompact : IsCompact (Metric.closedBall (0 : ℂ) (R + 2)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image
    ((Real.continuous_exp.comp (continuous_const.mul (hH.continuous 1 (by norm_num) ω))).continuousOn)
  let C : ℝ≥0∞ := (corners16.card : ℝ≥0∞) * ENNReal.ofReal M
  have hC : C < ⊤ := ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  refine ⟨C, hC, ?_⟩
  filter_upwards [hω] with m hm z hz k
  obtain ⟨T, hTS, hTcard, hTcover⟩ := hcover m z hz
  let μ := lqgApprox γ (fun s w => H s w ω) (radius (m + 1 + k))
  have hunit (v : ℂ) : ENNReal.ofReal (Real.exp (γ * H 1 v ω)) *
      ENNReal.ofReal (Real.exp (-γ * H 1 v ω)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      show γ * H 1 v ω + -γ * H 1 v ω = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
  have hpoint (v : ℂ) (hv : v ∈ T) :
      μ (sqQ (sqCorner v (radius (m + 1))) (m + 1)) ≤
        ENNReal.ofReal M * ENNReal.ofReal (radius m ^ κ) := by
    have hvS := hTS hv
    have hvK : v ∈ Metric.closedBall (0 : ℂ) (R + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hbounded m v hvS
    have hvM : ENNReal.ofReal (Real.exp (γ * H 1 v ω)) ≤ ENNReal.ofReal M :=
      ENNReal.ofReal_le_ofReal (hM ⟨v, hvK, rfl⟩)
    have htilt : ENNReal.ofReal (Real.exp (-γ * H 1 v ω)) *
        μ (sqQ (sqCorner v (radius (m + 1))) (m + 1)) ≤ ENNReal.ofReal (radius m ^ κ) := by
      calc
        _ ≤ ⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 v ω)) *
            lqgApprox γ (fun s w => H s w ω) (radius (m + 1 + k))
              (sqQ (sqCorner v (radius (m + 1))) (m + 1)) := le_iSup _ k
        _ ≤ (S m).sup (fun z => ⨆ k, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
            lqgApprox γ (fun s w => H s w ω) (radius (m + 1 + k))
              (sqQ (sqCorner z (radius (m + 1))) (m + 1))) :=
          Finset.le_sup (f := fun z => ⨆ j, ENNReal.ofReal (Real.exp (-γ * H 1 z ω)) *
            lqgApprox γ (fun s w => H s w ω) (radius (m + 1 + j))
              (sqQ (sqCorner z (radius (m + 1))) (m + 1))) hvS
        _ ≤ _ := hm.le
    calc
      _ = ENNReal.ofReal (Real.exp (γ * H 1 v ω)) *
          (ENNReal.ofReal (Real.exp (-γ * H 1 v ω)) *
            μ (sqQ (sqCorner v (radius (m + 1))) (m + 1))) := by
          rw [← mul_assoc, hunit, one_mul]
      _ ≤ _ := mul_le_mul' hvM htilt
  calc
    _ ≤ ∑ v ∈ T, μ (sqQ (sqCorner v (radius (m + 1))) (m + 1)) :=
      (measure_mono hTcover).trans (measure_biUnion_finset_le T _)
    _ ≤ ∑ _v ∈ T, ENNReal.ofReal M * ENNReal.ofReal (radius m ^ κ) :=
      Finset.sum_le_sum hpoint
    _ = (T.card : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal (radius m ^ κ)) := by simp
    _ ≤ _ := by
      have hc : (T.card : ℝ≥0∞) ≤ corners16.card := by exact_mod_cast hTcard
      dsimp [C]
      calc
        _ ≤ (corners16.card : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal (radius m ^ κ)) :=
          mul_le_mul' hc le_rfl
        _ = _ := by rw [mul_assoc]

/-- The positive moment of the unit-circle-tilted approximation density. -/
theorem lintegral_rpow_unit_tilted_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (γ p : ℝ) (hp : 0 ≤ p) (w : ℂ) :
    ∫⁻ ω, ENNReal.ofReal (r ^ (γ ^ 2 / 2) *
        Real.exp (γ * (H r w ω - H 1 w ω))) ^ p ∂P =
      ENNReal.ofReal (r ^ (p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2)) := by
  have heq (ω : Ω) : ENNReal.ofReal (r ^ (γ ^ 2 / 2) *
        Real.exp (γ * (H r w ω - H 1 w ω))) ^ p =
      ENNReal.ofReal (r ^ (p * (γ ^ 2 / 2))) *
        ENNReal.ofReal (Real.exp ((p * γ) * (H r w ω - H 1 w ω))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hr.le, ← Real.exp_mul]
    congr 3 <;> ring
  simp_rw [heq]
  have hm : Measurable fun ω => ENNReal.ofReal
      (Real.exp ((p * γ) * (H r w ω - H 1 w ω))) := by fun_prop
  rw [lintegral_const_mul _ hm, lintegral_exp_coarse_circle_increment hH hr hr1 w (p * γ),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  congr 2

/-- Jensen's inequality bounds a square integral of the unit-circle-tilted
density by its pointwise Gaussian moment. -/
theorem lintegral_rpow_unit_tilted_square_density_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (γ : ℝ) {p : ℝ} (hp : 1 ≤ p) (z : ℂ) (m : ℕ) :
    (∫⁻ ω, (∫⁻ w in sqQ (sqCorner z (radius m)) m,
      ENNReal.ofReal (r ^ (γ ^ 2 / 2) * Real.exp (γ * (H r w ω - H 1 w ω)))) ^ p ∂P) ≤
    (volume (sqQ (sqCorner z (radius m)) m)) ^ (p - 1) *
      (ENNReal.ofReal (r ^ (p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2)) *
        volume (sqQ (sqCorner z (radius m)) m)) := by
  let : IsProbabilityMeasure P := hH.isProbabilityMeasure
  let S := sqQ (sqCorner z (radius m)) m
  have hS : MeasurableSet S := measurableSet_sqQ _ _
  let d : ℂ → Ω → ℝ≥0∞ := fun w ω => ENNReal.ofReal
    (r ^ (γ ^ 2 / 2) * Real.exp (γ * (H r w ω - H 1 w ω)))
  have hd : Measurable (Function.uncurry d) := by
    exact ENNReal.measurable_ofReal.comp (((measurable_uncurry_coord hH hHm hr).sub
      (measurable_uncurry_coord hH hHm (by norm_num))).const_mul γ |>.exp.const_mul _)
  have hdx (ω : Ω) : Measurable (fun w => d w ω) :=
    hd.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ ω, (∫⁻ w in S, d w ω) ^ p ∂P) ≤
    (volume S) ^ (p - 1) * (ENNReal.ofReal (r ^ (p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2)) * volume S)
  calc
    _ ≤ ∫⁻ ω, volume S ^ (p - 1) * (∫⁻ w in S, d w ω ^ p) ∂P := by
      apply lintegral_mono
      intro ω
      simpa [Measure.restrict_apply_univ] using
        LatticeProb.lintegral_rpow_le_measure_univ_mul (volume.restrict S) hp (hdx ω).aemeasurable
    _ = volume S ^ (p - 1) * ∫⁻ ω, (∫⁻ w in S, d w ω ^ p) ∂P := by
      rw [lintegral_const_mul]
      exact (hd.pow_const p).lintegral_prod_left'
    _ = volume S ^ (p - 1) * ∫⁻ w in S, (∫⁻ ω, d w ω ^ p ∂P) := by
      rw [lintegral_lintegral_swap]
      exact ((hd.pow_const p).comp measurable_swap).aemeasurable
    _ = _ := by
      congr 1
      rw [show (fun w => ∫⁻ ω, d w ω ^ p ∂P) = fun _ =>
        ENNReal.ofReal (r ^ (p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2)) by
          funext w
          exact lintegral_rpow_unit_tilted_density hH hHm hr hr1 γ p (by linarith) w]
      rw [setLIntegral_const]

/-- The square-density moment bound in terms of the square side length. -/
theorem lintegral_rpow_unit_tilted_square_density_le_power
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (γ : ℝ) {p : ℝ} (hp : 1 ≤ p) (z : ℂ) (m : ℕ) :
    (∫⁻ ω, (∫⁻ w in sqQ (sqCorner z (radius m)) m,
      ENNReal.ofReal (r ^ (γ ^ 2 / 2) * Real.exp (γ * (H r w ω - H 1 w ω)))) ^ p ∂P) ≤
      ENNReal.ofReal (radius m ^ (2 * p)) *
        ENNReal.ofReal (r ^ (p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2)) := by
  have hvol : (volume (sqQ (sqCorner z (radius m)) m)) ^ (p - 1) *
      volume (sqQ (sqCorner z (radius m)) m) = ENNReal.ofReal (radius m ^ (2 * p)) := by
    rw [volume_centred_sqQ, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _)]
    congr 1
    rw [← Real.rpow_two (radius m), ← Real.rpow_mul (radius_pos m).le,
      ← Real.rpow_add (radius_pos m)]
    congr 1
    ring
  calc
    _ ≤ (volume (sqQ (sqCorner z (radius m)) m)) ^ (p - 1) *
      (ENNReal.ofReal (r ^ (p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2)) *
        volume (sqQ (sqCorner z (radius m)) m)) :=
      lintegral_rpow_unit_tilted_square_density_le hH hHm hr hr1 γ hp z m
    _ = (volume (sqQ (sqCorner z (radius m)) m) ^ (p - 1) *
        volume (sqQ (sqCorner z (radius m)) m)) *
          ENNReal.ofReal (r ^ (p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2)) := by ac_rfl
    _ = _ := by rw [hvol]

/-- The square integral of the approximation density after removing the
unit-circle average at each integration point. -/
noncomputable def unitTiltedSquareMass {Ω : Type*} (H : ℝ → ℂ → Ω → ℝ)
    (γ : ℝ) (z : ℂ) (m n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ w in sqQ (sqCorner z (radius m)) m,
    ENNReal.ofReal (radius n ^ (γ ^ 2 / 2) * Real.exp (γ * (H (radius n) w ω - H 1 w ω)))

/-- Finite families of unit-tilted square masses have a maximal moment
bounded by the sum of their single-level moments. -/
theorem lintegral_finset_sup_unit_tilted_square_mass_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) (γ : ℝ) {p : ℝ} (hp : 1 < p)
    (z : ℂ) (m : ℕ) (T : Finset ℕ) :
    (∫⁻ ω, (T.sup fun n => unitTiltedSquareMass H γ z m n ω) ^ p ∂P) ≤
      ENNReal.ofReal (radius m ^ (2 * p)) * ∑ n ∈ T,
        ENNReal.ofReal (radius n ^ (p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2)) := by
  have hp0 : 0 < p := by linarith
  have hmeas (n : ℕ) : Measurable (unitTiltedSquareMass H γ z m n) := by
    have hd : Measurable (fun q : ℂ × Ω => ENNReal.ofReal (radius n ^ (γ ^ 2 / 2) *
        Real.exp (γ * (H (radius n) q.1 q.2 - H 1 q.1 q.2)))) :=
      ENNReal.measurable_ofReal.comp (((measurable_uncurry_coord hH hHm (radius_pos n)).sub
        (measurable_uncurry_coord hH hHm (by norm_num))).const_mul γ |>.exp.const_mul _)
    exact hd.lintegral_prod_left'
  calc
    _ ≤ ∫⁻ ω, ∑ n ∈ T, unitTiltedSquareMass H γ z m n ω ^ p ∂P := by
      apply lintegral_mono
      intro ω
      apply Finset.apply_sup_le_sum (f := fun x : ℝ≥0∞ => x ^ p) (ENNReal.zero_rpow_of_pos hp0)
      intro a b
      rw [(show Monotone (fun x : ℝ≥0∞ => x ^ p) from
        fun _ _ h => ENNReal.rpow_le_rpow h hp0.le).map_sup]
      exact sup_le (self_le_add_right _ _) (self_le_add_left _ _)
    _ = ∑ n ∈ T, ∫⁻ ω, unitTiltedSquareMass H γ z m n ω ^ p ∂P :=
      lintegral_finsetSum' T (fun n _ => (hmeas n).aemeasurable.pow_const p)
    _ ≤ ∑ n ∈ T, ENNReal.ofReal (radius m ^ (2 * p)) *
        ENNReal.ofReal (radius n ^ (p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hr1 : radius n ≤ 1 := by unfold radius; exact pow_le_one₀ (by norm_num) (by norm_num)
      exact lintegral_rpow_unit_tilted_square_density_le_power hH hHm (radius_pos n) hr1 γ hp.le z m
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A finite sum of negative scale powers is bounded by the last power
times a fixed positive-power geometric series. -/
theorem sum_radius_rpow_le_last_mul_tsum (β : ℝ) (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), ENNReal.ofReal (radius n ^ β)) ≤
      ENNReal.ofReal (radius m ^ β) * ∑' j : ℕ, ENNReal.ofReal (radius j ^ (-β)) := by
  have heq (j : ℕ) (hj : j ≤ m) :
      ENNReal.ofReal (radius (m - j) ^ β) =
        ENNReal.ofReal (radius m ^ β) * ENNReal.ofReal (radius j ^ (-β)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (radius_pos m).le _)]
    congr 1
    have hrad : radius m = radius (m - j) * radius j := by
      unfold radius
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [hrad, Real.mul_rpow (radius_pos (m - j)).le (radius_pos j).le,
      Real.rpow_neg (radius_pos j).le]
    have hne := (Real.rpow_pos_of_pos (radius_pos j) β).ne'
    field_simp
  calc
    _ = ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (radius (m - j) ^ β) := by
      simpa using (Finset.sum_range_reflect (fun n => ENNReal.ofReal (radius n ^ β)) (m + 1)).symm
    _ = ENNReal.ofReal (radius m ^ β) *
        ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (radius j ^ (-β)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact heq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.sum_le_tsum _)

/-- The maximal moment over all coarser levels has the same square-scale
exponent as the maximal moment over finer levels. -/
theorem exists_lintegral_coarse_unit_tilted_square_rpow_le_power
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p : ℝ} (hγ : 0 < γ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (z : ℂ) (m : ℕ),
      (∫⁻ ω, ((Finset.range (m + 1)).sup fun n => unitTiltedSquareMass H γ z m n ω) ^ p ∂P) ≤
        ENNReal.ofReal (radius m ^ (2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2)) * C := by
  let β : ℝ := p * (γ ^ 2 / 2) - (p * γ) ^ 2 / 2
  have hβeq : β = -(γ ^ 2 * p * (p - 1)) / 2 := by dsimp [β]; ring
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hβ : β < 0 := by
    rw [hβeq]
    have hpos : 0 < γ ^ 2 * p * (p - 1) := by positivity
    linarith
  let C : ℝ≥0∞ := ∑' j : ℕ, ENNReal.ofReal (radius j ^ (-β))
  have hC : C < ⊤ := lt_top_iff_ne_top.mpr (tsum_ofReal_radius_rpow_ne_top (by linarith : 0 < -β))
  refine ⟨C, hC, ?_⟩
  intro z m
  calc
    _ ≤ ENNReal.ofReal (radius m ^ (2 * p)) *
        ∑ n ∈ Finset.range (m + 1), ENNReal.ofReal (radius n ^ β) :=
      lintegral_finset_sup_unit_tilted_square_mass_rpow_le hH hHm γ hp z m _
    _ ≤ ENNReal.ofReal (radius m ^ (2 * p)) * (ENNReal.ofReal (radius m ^ β) * C) :=
      mul_le_mul' le_rfl (sum_radius_rpow_le_last_mul_tsum β m)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (radius_pos m).le _),
        ← Real.rpow_add (radius_pos m)]
      congr 2
      dsimp [β]
      ring

/-- The unit-tilted square mass is measurable in the field outcome. -/
theorem measurable_unitTiltedSquareMass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) (γ : ℝ) (z : ℂ) (m n : ℕ) :
    Measurable (unitTiltedSquareMass H γ z m n) := by
  have hd : Measurable (fun q : ℂ × Ω => ENNReal.ofReal (radius n ^ (γ ^ 2 / 2) *
      Real.exp (γ * (H (radius n) q.1 q.2 - H 1 q.1 q.2)))) :=
    ENNReal.measurable_ofReal.comp (((measurable_uncurry_coord hH hHm (radius_pos n)).sub
      (measurable_uncurry_coord hH hHm (by norm_num))).const_mul γ |>.exp.const_mul _)
  exact hd.lintegral_prod_left'

/-- A uniform finite-center tail for the maximum over coarse levels. -/
theorem exists_measure_finset_sup_coarse_unit_tilted_square_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p : ℝ} (hγ : 0 < γ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (S : Finset ℂ) (m : ℕ) (t : ℝ), 0 < t →
      P {ω | ENNReal.ofReal t ≤ S.sup fun z =>
        (Finset.range (m + 1)).sup fun n => unitTiltedSquareMass H γ z m n ω} ≤
      (S.card : ℝ≥0∞) * ((ENNReal.ofReal (radius m ^
        (2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2)) * C) / ENNReal.ofReal (t ^ p)) := by
  classical
  obtain ⟨C, hC, hmoment⟩ := exists_lintegral_coarse_unit_tilted_square_rpow_le_power hH hHm hγ hp
  refine ⟨C, hC, ?_⟩
  intro S m t ht
  have hp0 : 0 < p := by linarith
  let F : ℂ → Ω → ℝ≥0∞ := fun z ω =>
    (Finset.range (m + 1)).sup fun n => unitTiltedSquareMass H γ z m n ω
  have hF (z : ℂ) : Measurable (F z) := by
    dsimp [F]
    induction (Finset.range (m + 1)) using Finset.induction_on with
    | empty => simp
    | @insert n T hn ih =>
      simpa only [Finset.sup_insert] using (measurable_unitTiltedSquareMass hH hHm γ z m n).max ih
  have hsingle (z : ℂ) : P {ω | ENNReal.ofReal t ≤ F z ω} ≤
      (ENNReal.ofReal (radius m ^ (2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2)) * C) /
        ENNReal.ofReal (t ^ p) := by
    have hsub : {ω | ENNReal.ofReal t ≤ F z ω} ⊆ {ω | ENNReal.ofReal (t ^ p) ≤ F z ω ^ p} := by
      intro ω hω
      have h := ENNReal.rpow_le_rpow hω hp0.le
      rwa [ENNReal.ofReal_rpow_of_nonneg ht.le hp0.le] at h
    calc
      _ ≤ P {ω | ENNReal.ofReal (t ^ p) ≤ F z ω ^ p} := measure_mono hsub
      _ ≤ (∫⁻ ω, F z ω ^ p ∂P) / ENNReal.ofReal (t ^ p) :=
        meas_ge_le_lintegral_div ((hF z).aemeasurable.pow_const p)
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht p)).ne' ENNReal.ofReal_ne_top
      _ ≤ _ := ENNReal.div_le_div_right (hmoment z m) _
  have hsub : {ω | ENNReal.ofReal t ≤ S.sup fun z => F z ω} ⊆
      ⋃ z ∈ S, {ω | ENNReal.ofReal t ≤ F z ω} := by
    intro ω hω
    obtain ⟨z, hz, hz'⟩ := (Finset.le_sup_iff (ENNReal.ofReal_pos.mpr ht)).mp hω
    exact Set.mem_iUnion₂.mpr ⟨z, hz, hz'⟩
  calc
    _ ≤ P (⋃ z ∈ S, {ω | ENNReal.ofReal t ≤ F z ω}) := measure_mono hsub
    _ ≤ ∑ z ∈ S, P {ω | ENNReal.ofReal t ≤ F z ω} := measure_biUnion_finset_le S _
    _ ≤ ∑ _z ∈ S, (ENNReal.ofReal (radius m ^
        (2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2)) * C) / ENNReal.ofReal (t ^ p) :=
      Finset.sum_le_sum fun z _ => hsingle z
    _ = _ := by simp

/-- A quadratically growing family of centers has an almost-sure eventual
power bound for the unit-tilted masses at all coarse levels. -/
theorem ae_eventually_finset_coarse_unit_tilted_square_power_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (S : ℕ → Finset ℂ) {A : ℝ≥0∞} (hA : A < ⊤)
    (hcard : ∀ m, ((S m).card : ℝ≥0∞) ≤ A * ENNReal.ofReal (radius m ^ (-2 : ℝ))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P, ∀ᶠ m in Filter.atTop,
      (S m).sup (fun z => (Finset.range (m + 2)).sup fun n =>
        unitTiltedSquareMass H γ z (m + 1) n ω) < ENNReal.ofReal (radius m ^ κ) := by
  obtain ⟨p, q, κ, hp, hpq, hq, hκ, hexp⟩ := exists_square_moment_exponents hγ hγ2
  obtain ⟨C, hC, htail⟩ := exists_measure_finset_sup_coarse_unit_tilted_square_le hH hHm hγ hp
  let α : ℝ := 2 * p + γ ^ 2 * p / 2 - (p * γ) ^ 2 / 2
  have hp0 : 0 < p := by linarith
  have hα : 0 ≤ α := by dsimp [α]; nlinarith [mul_pos hp0 hκ]
  have hδ : 0 < α - 2 - κ * p := by dsimp [α]; nlinarith
  let E : ℕ → Set Ω := fun m => {ω | ENNReal.ofReal (radius m ^ κ) ≤
    (S m).sup fun z => (Finset.range (m + 2)).sup fun n =>
      unitTiltedSquareMass H γ z (m + 1) n ω}
  have htail' (m : ℕ) : P (E m) ≤ (A * C) * ENNReal.ofReal (radius m ^ (α - 2 - κ * p)) := by
    have ht := htail (S m) (m + 1) (radius m ^ κ) (Real.rpow_pos_of_pos (radius_pos m) κ)
    have hpow : ENNReal.ofReal (radius (m + 1) ^ α) ≤ ENNReal.ofReal (radius m ^ α) := by
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow (radius_pos (m + 1)).le
        (QuantumZipper.AreaExist.aradius_anti (by omega)) hα
    calc
      P (E m) ≤ ((S m).card : ℝ≥0∞) *
          ((ENNReal.ofReal (radius (m + 1) ^ α) * C) / ENNReal.ofReal ((radius m ^ κ) ^ p)) := ht
      _ ≤ (A * ENNReal.ofReal (radius m ^ (-2 : ℝ))) *
          ((ENNReal.ofReal (radius m ^ α) * C) / ENNReal.ofReal ((radius m ^ κ) ^ p)) :=
        mul_le_mul' (hcard m) (ENNReal.div_le_div_right (mul_le_mul' hpow le_rfl) _)
      _ = (A * C) * ENNReal.ofReal (radius m ^ (α - 2 - κ * p)) := by
        rw [mul_assoc, square_grid_tail_factor_eq (radius_pos m) C]
        ring
  have hfin : (∑' m, P (E m)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum htail')
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hA.ne hC.ne) (tsum_ofReal_radius_rpow_ne_top hδ)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [MeasureTheory.ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with m hm
  exact lt_of_not_ge hm

/-- On bounded local square covers, all coarse unit-tilted masses satisfy
an almost-sure eventual power bound. -/
theorem exists_bounded_square_covers_ae_eventually_coarse_unit_tilted_power
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (R : ℝ) (hR : 0 < R) :
    ∃ S : ℕ → Finset ℂ, (∀ m v, v ∈ S m → ‖v‖ ≤ R + 2) ∧
      (∀ m z, z ∈ Metric.ball (0 : ℂ) R → ∃ T : Finset ℂ,
        T ⊆ S m ∧ T.card ≤ corners16.card ∧
          sqQ (sqCorner z (radius (m + 1))) (m + 1) ⊆
            ⋃ v ∈ T, sqQ (sqCorner v (radius (m + 1))) (m + 1)) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P, ∀ᶠ m in Filter.atTop,
        (S m).sup (fun z => (Finset.range (m + 2)).sup fun n =>
          unitTiltedSquareMass H γ z (m + 1) n ω) < ENNReal.ofReal (radius m ^ κ) := by
  classical
  choose S hS using fun m => exists_finset_bounded_centred_sqQ_local_cover_ball R hR (m + 1)
  refine ⟨S, fun m v hv => (hS m).2.1 v hv, fun m z hz => (hS m).2.2 z hz, ?_⟩
  let D : ℝ := (corners16.card : ℝ) * (8 * R + 1) ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply ae_eventually_finset_coarse_unit_tilted_square_power_bound hH hHm hγ hγ2 S
    (A := ENNReal.ofReal D) ENNReal.ofReal_lt_top
  intro m
  have hc : ((S m).card : ℝ) ≤ D * radius m ^ (-2 : ℝ) :=
    ((hS m).1).trans (square_cover_cardinal_scale_le R hR m)
  calc
    ((S m).card : ℝ≥0∞) = ENNReal.ofReal ((S m).card : ℝ) := by simp
    _ ≤ ENNReal.ofReal (D * radius m ^ (-2 : ℝ)) := ENNReal.ofReal_le_ofReal hc
    _ = _ := ENNReal.ofReal_mul hD

/-- Almost surely, original square masses at all coarser levels obey a
uniform positive-power bound over a bounded disk of centers. -/
theorem ae_exists_compact_center_coarse_level_square_power_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (R : ℝ) (hR : 0 < R) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ m in Filter.atTop, ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ n, n ≤ m + 1 →
        lqgApprox γ (fun s w => H s w ω) (radius n)
          (sqQ (sqCorner z (radius (m + 1))) (m + 1)) ≤
            C * ENNReal.ofReal (radius m ^ κ) := by
  classical
  obtain ⟨S, hbounded, hcover, κ, hκ, hevent⟩ :=
    exists_bounded_square_covers_ae_eventually_coarse_unit_tilted_power hH hHm hγ hγ2 R hR
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hevent] with ω hω
  have hcompact : IsCompact (Metric.closedBall (0 : ℂ) (R + 3)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image
    ((Real.continuous_exp.comp (continuous_const.mul (hH.continuous 1 (by norm_num) ω))).continuousOn)
  let C : ℝ≥0∞ := (corners16.card : ℝ≥0∞) * ENNReal.ofReal M
  have hC : C < ⊤ := ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  refine ⟨C, hC, ?_⟩
  filter_upwards [hω] with m hm z hz n hn
  obtain ⟨T, hTS, hTcard, hTcover⟩ := hcover m z hz
  let μ := lqgApprox γ (fun s w => H s w ω) (radius n)
  have heq (w : ℂ) : ENNReal.ofReal (radius n ^ (γ ^ 2 / 2) * Real.exp (γ * H (radius n) w ω)) =
      ENNReal.ofReal (Real.exp (γ * H 1 w ω)) *
        ENNReal.ofReal (radius n ^ (γ ^ 2 / 2) * Real.exp (γ * (H (radius n) w ω - H 1 w ω))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    calc
      _ = radius n ^ (γ ^ 2 / 2) * (Real.exp (γ * H 1 w ω) *
          Real.exp (γ * (H (radius n) w ω - H 1 w ω))) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = _ := by ring
  have hpoint (v : ℂ) (hv : v ∈ T) :
      μ (sqQ (sqCorner v (radius (m + 1))) (m + 1)) ≤
        ENNReal.ofReal M * ENNReal.ofReal (radius m ^ κ) := by
    have hvS := hTS hv
    have htilt : unitTiltedSquareMass H γ v (m + 1) n ω ≤ ENNReal.ofReal (radius m ^ κ) := by
      calc
        _ ≤ (Finset.range (m + 2)).sup (fun j => unitTiltedSquareMass H γ v (m + 1) j ω) :=
          Finset.le_sup (Finset.mem_range.mpr (by omega))
        _ ≤ (S m).sup (fun u => (Finset.range (m + 2)).sup fun j =>
            unitTiltedSquareMass H γ u (m + 1) j ω) :=
          Finset.le_sup (f := fun u => (Finset.range (m + 2)).sup fun j =>
            unitTiltedSquareMass H γ u (m + 1) j ω) hvS
        _ ≤ _ := hm.le
    have hμ : μ (sqQ (sqCorner v (radius (m + 1))) (m + 1)) ≤
        ENNReal.ofReal M * unitTiltedSquareMass H γ v (m + 1) n ω := by
      dsimp only [μ, unitTiltedSquareMass, lqgApprox]
      rw [withDensity_apply _ (measurableSet_sqQ _ _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' (measurableSet_sqQ _ _)
      intro w hw
      have hwv := norm_sub_le_of_mem_centred_sqQ v (m + 1) hw
      have hr1 : radius (m + 1) ≤ 1 := by unfold radius; exact pow_le_one₀ (by norm_num) (by norm_num)
      have hwK : w ∈ Metric.closedBall (0 : ℂ) (R + 3) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := norm_sub_norm_le w v
        have h2 := hbounded m v hvS
        linarith
      rw [heq]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hM ⟨w, hwK, rfl⟩)) le_rfl
    exact hμ.trans (mul_le_mul' le_rfl htilt)
  calc
    _ ≤ ∑ v ∈ T, μ (sqQ (sqCorner v (radius (m + 1))) (m + 1)) :=
      (measure_mono hTcover).trans (measure_biUnion_finset_le T _)
    _ ≤ ∑ _v ∈ T, ENNReal.ofReal M * ENNReal.ofReal (radius m ^ κ) := Finset.sum_le_sum hpoint
    _ = (T.card : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal (radius m ^ κ)) := by simp
    _ ≤ _ := by
      have hc : (T.card : ℝ≥0∞) ≤ corners16.card := by exact_mod_cast hTcard
      dsimp [C]
      calc
        _ ≤ (corners16.card : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal (radius m ^ κ)) :=
          mul_le_mul' hc le_rfl
        _ = _ := by rw [mul_assoc]

/-- Almost surely, all dyadic approximation levels obey one positive-power
square-mass bound uniformly over a bounded disk of centers. -/
theorem ae_exists_compact_center_square_power_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (R : ℝ) (hR : 0 < R) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ m in Filter.atTop, ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ n,
        lqgApprox γ (fun s w => H s w ω) (radius n)
          (sqQ (sqCorner z (radius (m + 1))) (m + 1)) ≤
            C * ENNReal.ofReal (radius m ^ κ) := by
  obtain ⟨κf, hκf, hf⟩ := ae_exists_compact_center_fine_level_square_power_bound hH hHm hγ hγ2 R hR
  obtain ⟨κc, hκc, hc⟩ := ae_exists_compact_center_coarse_level_square_power_bound hH hHm hγ hγ2 R hR
  refine ⟨min κf κc, lt_min hκf hκc, ?_⟩
  filter_upwards [hf, hc] with ω hf hc
  obtain ⟨Cf, hCf, hf⟩ := hf
  obtain ⟨Cc, hCc, hc⟩ := hc
  refine ⟨Cf + Cc, ENNReal.add_lt_top.mpr ⟨hCf, hCc⟩, ?_⟩
  filter_upwards [hf, hc] with m hf hc z hz n
  have hr1 : radius m ≤ 1 := by unfold radius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hpf : ENNReal.ofReal (radius m ^ κf) ≤ ENNReal.ofReal (radius m ^ min κf κc) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge (radius_pos m) hr1 (min_le_left _ _))
  have hpc : ENNReal.ofReal (radius m ^ κc) ≤ ENNReal.ofReal (radius m ^ min κf κc) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge (radius_pos m) hr1 (min_le_right _ _))
  by_cases hn : n ≤ m + 1
  · exact (hc z hz n hn).trans (mul_le_mul' (le_add_left le_rfl) hpc)
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - (m + 1), by omega⟩
    exact (hf z hz k).trans (mul_le_mul' (le_add_right le_rfl) hpf)

/-- On one common event, normalized recentred square masses are finite
uniformly over a compact center set at each scale, while the original masses
at all approximation levels obey a uniform positive-power bound. -/
theorem ae_exists_compact_center_recentred_and_square_power_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) (K : Set ℂ) (hK : IsCompact K) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P,
      (∀ m, ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ z ∈ K, ∀ k,
        normalizedRecentredSquareMass H γ z m k ω ≤ A) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ m in Filter.atTop, ∀ z ∈ K, ∀ n,
        lqgApprox γ (fun s w => H s w ω) (radius n)
          (sqQ (sqCorner z (radius (m + 1))) (m + 1)) ≤
            C * ENNReal.ofReal (radius m ^ κ) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball (0 : ℂ) |>.1 hK.isBounded
  let R' := max R 1 + 1
  have hR' : 0 < R' := by dsimp [R']; linarith [le_max_right R (1 : ℝ)]
  have hK' : K ⊆ Metric.ball (0 : ℂ) R' :=
    hR.trans (Metric.ball_subset_ball (by dsimp [R']; linarith [le_max_left R (1 : ℝ)]))
  obtain ⟨κ, hκ, hevent⟩ := ae_exists_compact_center_square_power_bound hH hHm hγ hγ2 R' hR'
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [ae_exists_compact_bound_iSup_normalized_recentred_square_mass
    hH hHm hγ hγ2 hp hpq hq K hK, hevent] with ω hnorm hpow
  refine ⟨hnorm, ?_⟩
  obtain ⟨C, hC, hCevent⟩ := hpow
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCevent] with m hm z hz n
  exact hm z (hK' hz) n

/-- Almost surely, at each square scale the original approximation masses
are finite uniformly over compact centers and all dyadic levels. -/
theorem ae_exists_compact_center_all_level_square_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) (K : Set ℂ) (hK : IsCompact K) :
    ∀ᵐ ω ∂P, ∀ m, ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ z ∈ K, ∀ n,
      lqgApprox γ (fun s w => H s w ω) (radius n)
        (sqQ (sqCorner z (radius m)) m) ≤ A := by
  classical
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball (0 : ℂ) |>.1 hK.isBounded
  filter_upwards [ae_exists_compact_bound_iSup_normalized_recentred_square_mass
    hH hHm hγ hγ2 hp hpq hq K hK] with ω hω m
  obtain ⟨A, hA, hnorm⟩ := hω m
  have hε : 0 < 2 * radius m := mul_pos (by norm_num) (radius_pos m)
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    ((Real.continuous_exp.comp (continuous_const.mul (hH.continuous _ hε ω))).continuousOn)
  let S : Set ℂ := Metric.closedBall 0 (R + radius m)
  have hS : Bornology.IsBounded S := Metric.isBounded_closedBall
  have hsub (z : ℂ) (hz : z ∈ K) : sqQ (sqCorner z (radius m)) m ⊆ S := by
    intro w hw
    have hz' : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hz
    have hw' := norm_sub_le_of_mem_centred_sqQ z m hw
    show w ∈ Metric.closedBall 0 (R + radius m)
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_sub_norm_le w z
    linarith
  let D : ℕ → ℝ≥0∞ := fun n => lqgApprox γ (fun s w => H s w ω) (radius n) S
  have hD (n : ℕ) : D n ≠ ⊤ := by
    have h := lqgApprox_rescaled_apply_ne_top_of_isBounded hH ω γ
      (ε := 1) (r := radius n) (by norm_num) (radius_pos n) hS
    simpa [D] using h
  let F : ℝ≥0∞ := ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2)) * ENNReal.ofReal B *
    ENNReal.ofReal ((2 * radius m) ^ 2) * A
  let E : ℝ≥0∞ := ∑ n ∈ Finset.range m, D n
  have hF : F ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hA.ne
  have hE : E ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun n _ => hD n)
  refine ⟨F + E, lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hF, hE⟩), ?_⟩
  intro z hz n
  by_cases hn : m ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    rw [lqgApprox_square_eq_mul_normalized_recentred_square_mass]
    have hexp : ENNReal.ofReal (Real.exp (γ * H (2 * radius m) z ω)) ≤ ENNReal.ofReal B :=
      ENNReal.ofReal_le_ofReal (hB ⟨z, hz, rfl⟩)
    have hc : ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2) *
        Real.exp (γ * H (2 * radius m) z ω)) ≤
        ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2)) * ENNReal.ofReal B := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _)]
      exact mul_le_mul' le_rfl hexp
    calc
      _ ≤ (ENNReal.ofReal ((2 * radius m) ^ (γ ^ 2 / 2)) * ENNReal.ofReal B) *
          (ENNReal.ofReal ((2 * radius m) ^ 2) * A) :=
        mul_le_mul' hc (mul_le_mul' le_rfl (hnorm z hz k))
      _ = F := by dsimp [F]; ring
      _ ≤ F + E := le_self_add
  · have hn' : n ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    calc
      _ ≤ D n := measure_mono (hsub z hz)
      _ ≤ E := Finset.single_le_sum (fun _ _ => by positivity) hn'
      _ ≤ F + E := le_add_self

/-- On one common event, recentred square masses are uniformly finite over
compact centers at each scale, and the original masses at every level obey
one positive-power bound at every scale. -/
theorem ae_exists_compact_center_recentred_and_all_scale_square_power_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) (K : Set ℂ) (hK : IsCompact K) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P,
      (∀ m, ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ z ∈ K, ∀ k,
        normalizedRecentredSquareMass H γ z m k ω ≤ A) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ m, ∀ z ∈ K, ∀ n,
        lqgApprox γ (fun s w => H s w ω) (radius n)
          (sqQ (sqCorner z (radius (m + 1))) (m + 1)) ≤
            C * ENNReal.ofReal (radius m ^ κ) := by
  classical
  obtain ⟨κ, hκ, hevent⟩ := ae_exists_compact_center_recentred_and_square_power_bounds
    hH hHm hγ hγ2 hp hpq hq K hK
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hevent, ae_exists_compact_center_all_level_square_bound
    hH hHm hγ hγ2 hp hpq hq K hK] with ω hevent hfixed
  obtain ⟨hnorm, C₀, hC₀, hCevent⟩ := hevent
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hCevent
  choose A hA hbound using hfixed
  let X : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (radius m ^ κ)
  have hX0 (m : ℕ) : X m ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (radius_pos m) κ)).ne'
  have hXt (m : ℕ) : X m ≠ ⊤ := ENNReal.ofReal_ne_top
  let D : ℝ≥0∞ := ∑ m ∈ Finset.range N, A (m + 1) * (X m)⁻¹
  have hD : D ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun m _ =>
    ENNReal.mul_ne_top (hA (m + 1)).ne (ENNReal.inv_ne_top.mpr (hX0 m)))
  refine ⟨hnorm, C₀ + D, ENNReal.add_lt_top.mpr ⟨hC₀, lt_top_iff_ne_top.mpr hD⟩, ?_⟩
  intro m z hz n
  by_cases hm : N ≤ m
  · exact (hN m hm z hz n).trans (mul_le_mul' (le_add_right le_rfl) le_rfl)
  · have hmem : m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hsum : A (m + 1) * (X m)⁻¹ ≤ D := by
      dsimp [D]
      exact Finset.single_le_sum (f := fun j => A (j + 1) * (X j)⁻¹) (fun _ _ => by positivity) hmem
    calc
      _ ≤ A (m + 1) := hbound (m + 1) z hz n
      _ = (A (m + 1) * (X m)⁻¹) * X m := by rw [mul_assoc, ENNReal.inv_mul_cancel (hX0 m) (hXt m), mul_one]
      _ ≤ (C₀ + D) * X m := mul_le_mul' (hsum.trans le_add_self) le_rfl

/-- Simultaneous compact-center bounds for recentred square masses and for
all original approximations, with the power written at the square scale. -/
theorem ae_exists_compact_center_recentred_and_square_scale_power_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}
    (hH : LQGDimension.IsGFFCircleAverage H P)
    (hHm : ∀ r z, Measurable (H r z)) {γ p q : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hp : 1 < p) (hpq : p < q)
    (hq : q < 4 / γ ^ 2) (K : Set ℂ) (hK : IsCompact K) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ ω ∂P,
      (∀ m, ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ z ∈ K, ∀ k,
        normalizedRecentredSquareMass H γ z m k ω ≤ A) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ m, ∀ z ∈ K, ∀ n,
        lqgApprox γ (fun s w => H s w ω) (radius n)
          (sqQ (sqCorner z (radius m)) m) ≤ C * ENNReal.ofReal (radius m ^ κ) := by
  obtain ⟨κ, hκ, hevent⟩ := ae_exists_compact_center_recentred_and_all_scale_square_power_bounds
    hH hHm hγ hγ2 hp hpq hq K hK
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hevent, ae_exists_compact_center_all_level_square_bound
    hH hHm hγ hγ2 hp hpq hq K hK] with ω hevent hfixed
  obtain ⟨hnorm, C, hC, hbound⟩ := hevent
  obtain ⟨A, hA, hA_bound⟩ := hfixed 0
  let D := A + C * ENNReal.ofReal ((2 : ℝ) ^ κ)
  have hD : D < ⊤ := ENNReal.add_lt_top.mpr ⟨hA, ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top⟩
  refine ⟨hnorm, D, hD, ?_⟩
  intro m z hz n
  cases m with
  | zero =>
    have hb := hA_bound z hz n
    have hle : A ≤ D := le_add_right le_rfl
    simpa [QuantumZipper.radius] using hb.trans hle
  | succ m =>
    have hscale : radius m = 2 * radius (m + 1) := by unfold radius; rw [pow_succ]; ring
    have hr : ENNReal.ofReal (radius m ^ κ) =
        ENNReal.ofReal ((2 : ℝ) ^ κ) * ENNReal.ofReal (radius (m + 1) ^ κ) := by
      rw [hscale, Real.mul_rpow (by norm_num) (radius_pos _).le, ENNReal.ofReal_mul (by positivity)]
    have hb := hbound m z hz n
    rw [hr] at hb
    calc
      _ ≤ C * (ENNReal.ofReal ((2 : ℝ) ^ κ) * ENNReal.ofReal (radius (m + 1) ^ κ)) := hb
      _ = (C * ENNReal.ofReal ((2 : ℝ) ^ κ)) * ENNReal.ofReal (radius (m + 1) ^ κ) := by rw [mul_assoc]
      _ ≤ D * ENNReal.ofReal (radius (m + 1) ^ κ) := mul_le_mul' le_add_self le_rfl

end LatticeProb.LQG
