import LatticeProb.Walk.ReflectedGMS.GMS.GoodStartEvent
import LatticeProb.Walk.ReflectedGMS.GMS.WalkExitLawSeparation
import LatticeProb.Walk.ReflectedGMS.GMS.HarmonicMeasureContinuity
import LatticeProb.Prob.TotalVariationAndPhaseConvergence.AETotalVariationImage
import Mathlib.Tactic.Module

/-!
# From a good starting point to the nearby starting points (proof of Lemma 3.14)

In the proof of Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515, p. 45) a starting
point `z` of a square `S` close to a good starting point `w` (conditions 1 and 3) is handled by
Lemma 3.12, condition 1 at `w` and the continuity of Euclidean harmonic measure in the base point:
by condition 3 the walk started from `w` disconnects the cell of `z` from the boundary of the
block between `S` and `S^P` with high probability before hitting it, so by Lemma 3.12 the exit
laws from `S^P` of the walks started from `z` and from `w` are close; by condition 1 the latter is
close to the harmonic measure seen from `w`, which is close to the harmonic measure seen from `z`.

* `tvDist_walkExitLaw_le_of_separation`: Lemma 3.12 for the exit law of the walk, in total
  variation (so it survives every common measurable image, such as the chart of a square);
* `convex_openParentBlock`, `isBounded_openParentBlock`, `convex_preimage_unitChart`,
  `isBounded_preimage_unitChart`, `unitInnerBlock_subset_unitOpenParentBlock`: the geometry of
  the blocks in the chart of a square;
* `map_unitChart_euclideanHarmonicMeasure`: harmonic measure of the parent block in the chart;
* `levyProkhorovEDist_chart_walkExitLaw_lt_of_goodStartAt`: the transfer from a good starting
  point to a nearby starting point, in the chart of the square.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

noncomputable section

private theorem measure_setOf_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Ω → Prop} (h : ∀ᵐ ω ∂μ, P ω) : μ {ω | P ω} = 1 := by
  apply le_antisymm prob_le_one
  have h0 : μ {ω | P ω}ᶜ = 0 := by
    rw [compl_ofPred]
    exact ae_iff.1 h
  calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
    _ = μ ({ω | P ω} ∪ {ω | P ω}ᶜ) := by rw [union_compl_self]
    _ ≤ μ {ω | P ω} + μ {ω | P ω}ᶜ := measure_union_le _ _
    _ = μ {ω | P ω} := by rw [h0, add_zero]

/-- **Lemma 3.12 for the exit law of the walk, in total variation** (Gwynne–Miller–Sheffield,
arXiv:1807.07515). Under the hypotheses of `levyProkhorovEDist_walkExitLaw_le_of_separation`: if
with probability at least `1 - δ` the walk started from `x` separates the cells of `B` from the
cells meeting `∂V` before it hits them, then the exit laws from `U` of the walks started from `x`
and from `y ∈ B` are at total variation distance at most `δ`. -/
theorem tvDist_walkExitLaw_le_of_separation {H : CellConfig} [Countable H.cells]
    (hH : H.IsCellConfiguration) (hne : ∀ K : H.cells, ∃ K' : H.cells, H.Adj K K')
    (hrec : H.Recurrent) (hleave : H.LeavesBoundedSets) {U V : Set Plane} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U) (hV : IsOpen V) (hVU : V ⊆ U)
    (p : H.cells → Plane) (hp : ∀ K : H.cells, p K ∈ ((K : Cell) : Set Plane))
    (hlast : ∀ K : H.cells, (((K : Cell) : Set Plane) ∩ frontier V).Nonempty →
      ((K : Cell) : Set Plane) ⊆ U)
    (B : Set H.cells) {x y : H.cells} {Qx Qy : Measure (ℕ → H.cells)}
    (hQx : H.IsSRWLaw x Qx) (hQy : H.IsSRWLaw y Qy)
    (hxV : (((x : Cell) : Set Plane) ∩ V).Nonempty) (hyV : (((y : Cell) : Set Plane) ∩ V).Nonempty)
    (hyB : y ∈ B) {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : 1 - δ ≤ (Qx {ω | GraphSeparates H.graph
      (traceBefore id {K : H.cells | (((K : Cell) : Set Plane) ∩ frontier V).Nonempty} ω) B
      {K : H.cells | (((K : Cell) : Set Plane) ∩ frontier V).Nonempty}}).toReal) :
    QuantumZipper.TV.tvDist (H.walkExitLaw p U Qx) (H.walkExitLaw p U Qy) ≤
      ENNReal.ofReal δ := by
  have hpos : ∀ K, 0 < H.holding K :=
    LatticeProb.CellConfigWalk.holding_pos_of_forall_exists_adj hH hne
  have hgood : ∀ {z : H.cells} {Q : Measure (ℕ → H.cells)}, H.IsSRWLaw z Q →
      (((z : Cell) : Set Plane) ∩ V).Nonempty →
      ∀ᵐ ω ∂Q, (((ω 0 : Cell) : Set Plane) ∩ V).Nonempty ∧ (∀ n, H.Adj (ω n) (ω (n + 1))) ∧
        H.JumpTimesUnbounded ω ∧ ∃ n, Disjoint ((ω n : Cell) : Set Plane) U := by
    intro z Q hQ hzV
    filter_upwards [ae_zero_eq_of_isSRWLaw hQ,
      LatticeProb.CellConfigWalk.ae_valid_paths_of_recurrent H hH hne hrec hQ,
      hleave z Q hQ U hUb] with ω h0 hval hleaveω
    refine ⟨?_, hval.2, hval.1, hleaveω⟩
    rw [h0]
    exact hzV
  have hhit : ∀ {z : H.cells} {Q : Measure (ℕ → H.cells)}, H.IsSRWLaw z Q →
      (((z : Cell) : Set Plane) ∩ V).Nonempty →
      ∀ᵐ ω ∂Q, hitTime {K : H.cells | (((K : Cell) : Set Plane) ∩ frontier V).Nonempty} ω ≠ ⊤ :=
    fun hQ hzV => (hgood hQ hzV).mono fun ω h => by
      obtain ⟨n, hn⟩ := h.2.2.2
      exact hitTime_frontier_ne_top_of_disjoint hH hV h.2.1 h.1 (hn.mono_right hVU)
  have hQxP := hQx.1
  have hQyP := hQy.1
  let I : Set H.cells := {K : H.cells | (((K : Cell) : Set Plane) ∩ frontier V).Nonempty}
  let f : (ℕ → H.cells) → Plane := fun ω =>
    (H.interpolatedWalk p 1 ω) (continuousExitTime U 0 (H.interpolatedWalk p 1 ω)).toNNReal
  have hscale : ∀ z ∈ U, ((1 : ℝ≥0) : ℝ) • z ∈ U := fun z hz => by
    rwa [NNReal.coe_one, one_smul]
  have hrestart : ∀ {z : H.cells} {Q : Measure (ℕ → H.cells)}, H.IsSRWLaw z Q →
      (((z : Cell) : Set Plane) ∩ V).Nonempty →
      ∀ᵐ ω ∂Q, f ω = f (stopShift (hitTime I) ω) := by
    intro z Q hQ hzV
    filter_upwards [hgood hQ hzV, hhit hQ hzV] with ω hω hh
    obtain ⟨n, hn⟩ := hω.2.2.2
    exact LatticeProb.CellConfigSRW.exitPosition_stopShift_hit_frontier H hH hV hVU hconv hU p hp
      ω hω.1 hω.2.1 hpos hω.2.2.1 hlast one_pos hscale hh
      (LatticeProb.CellConfigInterpolation.continuousExitTime_ne_top_of_visit H p ω hpos
        hω.2.2.1 one_pos U n (by
          rw [NNReal.coe_one, one_smul]
          exact fun hU' => Set.disjoint_left.1 hn (hp (ω n)) hU'))
  have hfinx : ∀ᵐ ω ∂Qx, hitTime I ω < ⊤ :=
    (hhit hQx hxV).mono fun ω h => lt_top_iff_ne_top.mpr h
  have hfiny : ∀ᵐ ω ∂Qy, hitTime I ω < ⊤ :=
    (hhit hQy hyV).mono fun ω h => lt_top_iff_ne_top.mpr h
  rw [walkExitLaw_eq_map_exitPointFrom hrec hpos hQx p hU,
    walkExitLaw_eq_map_exitPointFrom hrec hpos hQy p hU]
  have hfun : (fun ω => exitPointFrom U 0 (H.interpolatedWalk p 1 ω)) = f := by
    funext ω
    exact zero_add _
  rw [hfun]
  exact LatticeProb.CellConfigSRW.tvDist_observable_le_of_set_separation_ae H hH I B hQx hQy hyB
    hδ hD (measure_setOf_eq_one_of_ae (hhit hQx hxV)) (measure_setOf_eq_one_of_ae (hhit hQy hyV))
    f f f
    (LatticeProb.CellConfigSRW.aemeasurable_exitPosition_stopShift_hit H hH hne hrec I hQx hfinx
      p 1 hU)
    (LatticeProb.CellConfigSRW.aemeasurable_exitPosition_stopShift_hit H hH hne hrec I hQy hfiny
      p 1 hU)
    (hrestart hQx hxV) (hrestart hQy hyV)

/-- Three Lévy–Prokhorov steps: `d(A, D) < a + b + c` from `d(A, B) ≤ a`, `d(B, C) < b` and
`d(C, D) < c`. -/
theorem levyProkhorovEDist_lt_of_three {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {A B C D : Measure X} [IsFiniteMeasure B] [IsFiniteMeasure C]
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hAB : levyProkhorovEDist A B ≤ ENNReal.ofReal a)
    (hBC : levyProkhorovEDist B C < ENNReal.ofReal b)
    (hCD : levyProkhorovEDist C D < ENNReal.ofReal c) :
    levyProkhorovEDist A D < ENNReal.ofReal (a + b + c) := by
  calc levyProkhorovEDist A D
      ≤ levyProkhorovEDist A B + levyProkhorovEDist B D := levyProkhorovEDist_triangle _ _ _
    _ ≤ levyProkhorovEDist A B + (levyProkhorovEDist B C + levyProkhorovEDist C D) :=
        add_le_add le_rfl (levyProkhorovEDist_triangle _ _ _)
    _ ≤ ENNReal.ofReal a + (levyProkhorovEDist B C + levyProkhorovEDist C D) :=
        add_le_add hAB le_rfl
    _ < ENNReal.ofReal a + (ENNReal.ofReal b + ENNReal.ofReal c) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (ENNReal.add_lt_add hBC hCD)
    _ = ENNReal.ofReal (a + b + c) := by
        rw [← ENNReal.ofReal_add hb hc, ← ENNReal.ofReal_add ha (add_nonneg hb hc), add_assoc]

/-- The interior of a parent block is convex. -/
theorem convex_openParentBlock (a b ℓ : ℝ) : Convex ℝ (openParentBlock a b ℓ) := by
  have hX : Convex ℝ
      {w : ℂ | a - ℓ < w.re ∧ w.re < a + 2 * ℓ ∧ b - ℓ < w.im ∧ w.im < b + 2 * ℓ} := by
    refine convex_iff_forall_pos.2 fun x hx y hy s t hs ht hst => ?_
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
    obtain rfl : t = 1 - s := by linarith
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_pos hs (sub_pos.2 hx1), mul_pos ht (sub_pos.2 hy1)]
    · nlinarith [mul_pos hs (sub_pos.2 hx2), mul_pos ht (sub_pos.2 hy2)]
    · nlinarith [mul_pos hs (sub_pos.2 hx3), mul_pos ht (sub_pos.2 hy3)]
    · nlinarith [mul_pos hs (sub_pos.2 hx4), mul_pos ht (sub_pos.2 hy4)]
  unfold openParentBlock
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
  exact ⟨s • x + t • y, hX hx hy hs ht hst, by rw [map_add, map_smul, map_smul]⟩

/-- The interior of a parent block is bounded. -/
theorem isBounded_openParentBlock (a b ℓ : ℝ) : Bornology.IsBounded (openParentBlock a b ℓ) := by
  rw [openParentBlock_eq_reProdIm]
  exact (((isCompact_Icc (a := a - ℓ) (b := a + 2 * ℓ)).reProdIm
    (isCompact_Icc (a := b - ℓ) (b := b + 2 * ℓ))).image planeCoord.continuous).isBounded.subset
    (image_mono fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩)

/-- Preimages of convex sets under the chart of a square are convex. -/
theorem convex_preimage_unitChart (ℓ : ℝ) (c : Plane) {S : Set Plane} (hS : Convex ℝ S) :
    Convex ℝ (unitChart ℓ c ⁻¹' S) := by
  intro x hx y hy a b ha hb hab
  have h := hS hx hy ha hb hab
  show unitChart ℓ c (a • x + b • y) ∈ S
  convert h using 1
  obtain rfl : b = 1 - a := by linarith
  simp only [unitChart, positiveSimilarity_apply]
  module

/-- Preimages of bounded sets under the chart of a square are bounded. -/
theorem isBounded_preimage_unitChart {ℓ : ℝ} (hℓ : 0 < ℓ) (c : Plane) {S : Set Plane}
    (hS : Bornology.IsBounded S) : Bornology.IsBounded (unitChart ℓ c ⁻¹' S) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := c) (r := ℓ * R)).subset fun x hx => ?_
  have h := hR hx
  rw [mem_closedBall_zero_iff] at h
  rw [Metric.mem_closedBall, dist_eq_norm]
  simp only [unitChart, positiveSimilarity_apply, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hℓ] at h
  calc ‖x - c‖ = ℓ * (ℓ⁻¹ * ‖x - c‖) := by rw [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]
    _ ≤ ℓ * R := mul_le_mul_of_nonneg_left h hℓ.le

/-- The chart of a square is onto. -/
theorem surjective_unitChart {ℓ : ℝ} (hℓ : 0 < ℓ) (c : Plane) :
    Function.Surjective (unitChart ℓ c) := fun y =>
  ⟨ℓ • y + c, by
    simp only [unitChart, positiveSimilarity_apply, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ hℓ.ne', one_smul]⟩

/-- The block `(-1/2, 3/2)²` lies in the parent block `(-1, 2)²` of the unit square. -/
theorem unitInnerBlock_subset_unitOpenParentBlock : unitInnerBlock ⊆ unitOpenParentBlock := by
  unfold unitInnerBlock unitOpenParentBlock openParentBlock
  refine image_mono fun w hw => ?_
  simp only [mem_ofPred_eq] at hw ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Harmonic measure in the chart of a square**: the harmonic measure of the parent block seen
from `x`, in the chart of the square, is the harmonic measure of `(-1, 2)²` seen from the image of
`x`. -/
theorem map_unitChart_euclideanHarmonicMeasure (target : AnisotropicBrownianTarget) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (c x : Plane) :
    (euclideanHarmonicMeasure target (unitChart ℓ c ⁻¹' unitOpenParentBlock) x).map
        (unitChart ℓ c) =
      euclideanHarmonicMeasure target unitOpenParentBlock (unitChart ℓ c x) := by
  have hU : IsOpen (unitChart ℓ c ⁻¹' unitOpenParentBlock) :=
    isOpen_unitOpenParentBlock.preimage (continuous_unitChart ℓ c)
  have h : euclideanHarmonicMeasure target
      (unitChart ℓ c '' (unitChart ℓ c ⁻¹' unitOpenParentBlock)) (unitChart ℓ c x) =
      (euclideanHarmonicMeasure target (unitChart ℓ c ⁻¹' unitOpenParentBlock) x).map
        (unitChart ℓ c) :=
    euclideanHarmonicMeasure_positiveSimilarity target hU (inv_pos.2 hℓ) c x
  rw [image_preimage_eq _ (surjective_unitChart hℓ c)] at h
  exact h.symm

/-- The image of the exit law of the walk under any map is a finite measure. -/
theorem isFiniteMeasure_map_walkExitLaw {H : CellConfig} (p : H.cells → Plane) (U : Set Plane)
    {K₀ : H.cells} {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K₀ Q) (g : Plane → Plane) :
    IsFiniteMeasure ((H.walkExitLaw p U Q).map g) := by
  have := hQ.1
  unfold CellConfig.walkExitLaw
  infer_instance

/-- The harmonic measure of the parent block, in the chart of the square, is a finite measure. -/
theorem isFiniteMeasure_map_unitChart_euclideanHarmonicMeasure
    (target : AnisotropicBrownianTarget) {ℓ : ℝ} (hℓ : 0 < ℓ) (c x : Plane) :
    IsFiniteMeasure
      ((euclideanHarmonicMeasure target (unitChart ℓ c ⁻¹' unitOpenParentBlock) x).map
        (unitChart ℓ c)) := by
  rw [map_unitChart_euclideanHarmonicMeasure target hℓ]
  have := isProbabilityMeasure_euclideanHarmonicMeasure target isOpen_unitOpenParentBlock
    (unitChart ℓ c x)
  infer_instance

/-- Closeness of harmonic measures of `(-1, 2)²` gives closeness of the harmonic measures of the
parent block in the chart of the square. -/
theorem levyProkhorovEDist_map_unitChart_euclideanHarmonicMeasure_lt
    (target : AnisotropicBrownianTarget) {ℓ : ℝ} (hℓ : 0 < ℓ) {c w z : Plane} {δ' : ℝ}
    (hhm : levyProkhorovDist
      (euclideanHarmonicMeasure target unitOpenParentBlock (unitChart ℓ c w))
      (euclideanHarmonicMeasure target unitOpenParentBlock (unitChart ℓ c z)) < δ') :
    levyProkhorovEDist
      ((euclideanHarmonicMeasure target (unitChart ℓ c ⁻¹' unitOpenParentBlock) w).map
        (unitChart ℓ c))
      ((euclideanHarmonicMeasure target (unitChart ℓ c ⁻¹' unitOpenParentBlock) z).map
        (unitChart ℓ c)) < ENNReal.ofReal δ' := by
  rw [map_unitChart_euclideanHarmonicMeasure target hℓ, map_unitChart_euclideanHarmonicMeasure
    target hℓ]
  have hw := isProbabilityMeasure_euclideanHarmonicMeasure target isOpen_unitOpenParentBlock
    (unitChart ℓ c w)
  have hz := isProbabilityMeasure_euclideanHarmonicMeasure target isOpen_unitOpenParentBlock
    (unitChart ℓ c z)
  have hne : levyProkhorovEDist
      (euclideanHarmonicMeasure target unitOpenParentBlock (unitChart ℓ c w))
      (euclideanHarmonicMeasure target unitOpenParentBlock (unitChart ℓ c z)) ≠ ⊤ :=
    levyProkhorovEDist_ne_top _ _
  have h0 : 0 < δ' := ENNReal.toReal_nonneg.trans_lt hhm
  rw [← ENNReal.ofReal_toReal hne]
  exact (ENNReal.ofReal_lt_ofReal_iff h0).2 hhm

/-- Lemma 3.12 in the chart of a square: if with probability at least `1 - δ` the walk started
from the cell `Kw` of `w` separates the cells meeting the ball of radius `η` around `w` (in the
chart) from the cells meeting the boundary of the block `(-1/2, 3/2)²` (in the chart) before it
hits them, then the exit laws from the parent block of the walks started from `Kw` and from a
cell `K` containing a point `z` of that ball, both in the chart, are at Lévy–Prokhorov distance
at most `δ`. -/
theorem levyProkhorovEDist_map_unitChart_walkExitLaw_le {H : CellConfig} [Countable H.cells]
    (hH : H.IsCellConfiguration) (hne : ∀ K : H.cells, ∃ K' : H.cells, H.Adj K K')
    (hrec : H.Recurrent) (hleave : H.LeavesBoundedSets) {δ η ℓ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 ≤ δ)
    {c w z : Plane} {Kw K : H.cells} (hwK : w ∈ ((Kw : Cell) : Set Plane))
    (hwV : unitChart ℓ c w ∈ unitInnerBlock) (hzV : unitChart ℓ c z ∈ unitInnerBlock)
    (hzw : dist (unitChart ℓ c z) (unitChart ℓ c w) < η)
    (hlast : ∀ K : H.cells,
      (((K : Cell) : Set Plane) ∩ frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty →
        ((K : Cell) : Set Plane) ⊆ unitChart ℓ c ⁻¹' unitOpenParentBlock)
    (hzK : z ∈ ((K : Cell) : Set Plane)) {Qw Q : Measure (ℕ → H.cells)}
    (hQw : H.IsSRWLaw Kw Qw) (hQ : H.IsSRWLaw K Q)
    (hD : 1 - δ ≤ (Qw {ω | GraphSeparates H.graph
      (traceBefore id {K : H.cells |
        (((K : Cell) : Set Plane) ∩ frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty} ω)
      {K : H.cells | (((K : Cell) : Set Plane) ∩
        unitChart ℓ c ⁻¹' Metric.ball (unitChart ℓ c w) η).Nonempty}
      {K : H.cells | (((K : Cell) : Set Plane) ∩
        frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty}}).toReal) :
    levyProkhorovEDist
      ((H.walkExitLaw (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
        (unitChart ℓ c ⁻¹' unitOpenParentBlock) Qw).map (unitChart ℓ c))
      ((H.walkExitLaw (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
        (unitChart ℓ c ⁻¹' unitOpenParentBlock) Q).map (unitChart ℓ c)) ≤
      ENNReal.ofReal δ := by
  have hT : Measurable (unitChart ℓ c) := (continuous_unitChart ℓ c).measurable
  have hU : IsOpen (unitChart ℓ c ⁻¹' unitOpenParentBlock) :=
    isOpen_unitOpenParentBlock.preimage (continuous_unitChart ℓ c)
  have hV : IsOpen (unitChart ℓ c ⁻¹' unitInnerBlock) :=
    (isOpen_openParentBlock _ _ _).preimage (continuous_unitChart ℓ c)
  have hUb : Bornology.IsBounded (unitChart ℓ c ⁻¹' unitOpenParentBlock) :=
    isBounded_preimage_unitChart hℓ c (isBounded_openParentBlock 0 0 1)
  have hUc : Convex ℝ (unitChart ℓ c ⁻¹' unitOpenParentBlock) :=
    convex_preimage_unitChart ℓ c (convex_openParentBlock 0 0 1)
  have hVU : unitChart ℓ c ⁻¹' unitInnerBlock ⊆ unitChart ℓ c ⁻¹' unitOpenParentBlock :=
    preimage_mono unitInnerBlock_subset_unitOpenParentBlock
  have hxV : (((Kw : Cell) : Set Plane) ∩ unitChart ℓ c ⁻¹' unitInnerBlock).Nonempty :=
    ⟨w, hwK, Set.mem_preimage.2 hwV⟩
  have hyV : (((K : Cell) : Set Plane) ∩ unitChart ℓ c ⁻¹' unitInnerBlock).Nonempty :=
    ⟨z, hzK, Set.mem_preimage.2 hzV⟩
  have hyB : K ∈ {K' : H.cells | (((K' : Cell) : Set Plane) ∩
      unitChart ℓ c ⁻¹' Metric.ball (unitChart ℓ c w) η).Nonempty} :=
    show Set.Nonempty _ from ⟨z, hzK, Set.mem_preimage.2 (Metric.mem_ball.2 hzw)⟩
  have hTV : QuantumZipper.TV.tvDist
      (H.walkExitLaw (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
        (unitChart ℓ c ⁻¹' unitOpenParentBlock) Qw)
      (H.walkExitLaw (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
        (unitChart ℓ c ⁻¹' unitOpenParentBlock) Q) ≤ ENNReal.ofReal δ :=
    tvDist_walkExitLaw_le_of_separation hH hne hrec hleave hU hUb hUc hV hVU
      (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
      (fun K => InvarianceAssembly.lexMin_mem (K : Cell)) hlast _ hQw hQ hxV hyV hyB hδ hD
  exact (LatticeProb.levyProkhorovEDist_map_le_tvDist_of_aemeasurable _ _ hT.aemeasurable
    hT.aemeasurable).trans hTV

open CellConfig in
/-- **From a good starting point to a nearby starting point** (proof of Lemma 3.14 of
arXiv:1807.07515, p. 45), in the chart `T = unitChart ℓ c` of a square. Let `w` be a good
starting point (`GoodStartAt`, accuracy `δ`, disconnection radius `η`) with `T w` in the block
`(-1/2, 3/2)²`, let the cells meeting the boundary of `T⁻¹ (-1/2, 3/2)²` lie in the parent block
`T⁻¹ (-1, 2)²`, and let `z` be a point with `T z` in `(-1/2, 3/2)²` at distance less than `η`
from `T w`, at which the harmonic measure of `(-1, 2)²` is within `δ'` of the one seen from
`T w`. Then for every cell `K` containing `z` and every law `Q` of the simple random walk started
from `K`, the exit law from the parent block of the walk interpolated through the lexicographic
minima of the cells and the harmonic measure seen from `z`, both in the chart, are at
Lévy–Prokhorov distance less than `2 δ + δ'`. -/
theorem levyProkhorovEDist_chart_walkExitLaw_lt_of_goodStartAt {H : CellConfig}
    [Countable H.cells] (hH : H.IsCellConfiguration)
    (hne : ∀ K : H.cells, ∃ K' : H.cells, H.Adj K K') (hrec : H.Recurrent)
    (hleave : H.LeavesBoundedSets) {target : AnisotropicBrownianTarget} {δ η ℓ δ' : ℝ}
    (hℓ : 0 < ℓ) (hδ : 0 ≤ δ) {c w z : Plane} (hgood : H.GoodStartAt target δ η ℓ c w)
    (hwV : unitChart ℓ c w ∈ unitInnerBlock) (hzV : unitChart ℓ c z ∈ unitInnerBlock)
    (hzw : dist (unitChart ℓ c z) (unitChart ℓ c w) < η)
    (hlast : ∀ K : H.cells,
      (((K : Cell) : Set Plane) ∩ frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty →
        ((K : Cell) : Set Plane) ⊆ unitChart ℓ c ⁻¹' unitOpenParentBlock)
    (hhm : levyProkhorovDist
      (euclideanHarmonicMeasure target unitOpenParentBlock (unitChart ℓ c w))
      (euclideanHarmonicMeasure target unitOpenParentBlock (unitChart ℓ c z)) < δ')
    {K : H.cells} (hzK : z ∈ ((K : Cell) : Set Plane)) {Q : Measure (ℕ → H.cells)}
    (hQ : H.IsSRWLaw K Q) :
    levyProkhorovEDist
        ((H.walkExitLaw (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
          (unitChart ℓ c ⁻¹' unitOpenParentBlock) Q).map (unitChart ℓ c))
        ((euclideanHarmonicMeasure target (unitChart ℓ c ⁻¹' unitOpenParentBlock) z).map
          (unitChart ℓ c)) < ENNReal.ofReal (2 * δ + δ') := by
  obtain ⟨Kw, hwK, Qw, hQw, h1, h3⟩ := hgood
  have hA := levyProkhorovEDist_map_unitChart_walkExitLaw_le hH hne hrec hleave hℓ hδ hwK hwV
    hzV hzw hlast hzK hQw hQ h3
  rw [levyProkhorovEDist_comm] at hA
  have hC := levyProkhorovEDist_map_unitChart_euclideanHarmonicMeasure_lt target hℓ hhm
  have hδ' : 0 ≤ δ' := ENNReal.toReal_nonneg.trans hhm.le
  have hBfin := isFiniteMeasure_map_walkExitLaw (fun K : H.cells =>
    InvarianceAssembly.lexMin (K : Cell)) (unitChart ℓ c ⁻¹' unitOpenParentBlock) hQw
    (unitChart ℓ c)
  have hCfin := isFiniteMeasure_map_unitChart_euclideanHarmonicMeasure target hℓ c w
  rw [show 2 * δ + δ' = δ + δ + δ' by ring]
  exact levyProkhorovEDist_lt_of_three hδ hδ hδ' hA h1 hC

end

end ReflectedGMS.GMS
