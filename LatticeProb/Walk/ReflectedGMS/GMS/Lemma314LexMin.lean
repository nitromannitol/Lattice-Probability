import LatticeProb.Walk.ReflectedGMS.GMS.ParentBlockSmallCells
import LatticeProb.Walk.ReflectedGMS.GMS.GoodStartTransfer
import LatticeProb.Walk.ReflectedGMS.GMS.GoodStartDensity
import LatticeProb.Walk.ReflectedGMS.GMS.Lemma314Statement
import LatticeProb.Prob.LevyProkhorovDistance.LevyProkhorovIsometricEmbedding
import LatticeProb.Walk.CellWalks.CellConfigSRWChain
import LatticeProb.Prob.CellConfigurations.CellConfigWalkMeasurable

/-!
# Gwynne–Miller–Sheffield, Lemma 3.14 for the walk through the lexicographic minima

Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515, §3.3, pp. 44–45): almost surely,
uniformly over the starting points `z ∈ S_k`, the exit law of the linearly interpolated walk from
the parent block `S_k^P` is close, at the scale `|S_k|`, to the Euclidean harmonic measure of
`∂S_k^P` seen from `z`. This module assembles the printed proof for the walk interpolated through
the lexicographic minima of the cells (a covariant choice of points):

* by Theorem 1.16, the origin satisfies condition 1 of the proof for all large `k`
  (`eventually_levyProkhorovEDist_originWalkExitLaw_lt`); together with condition 3 at the origin
  (`OriginDisconnection`, taken as a hypothesis) the origin is a good start
  (`ae_ae_eventually_goodStartEvent_origin`);
* the re-sampling step with uniform starting points (Lemma 2.3 with Theorem 1.16; taken as the
  hypothesis `LatticeProb.CellConfigCappedSquare.BadStartFractionTendsToZero`) gives that the
  Lebesgue fraction of bad starts in `S_k` tends to `0`, so every point of `S_k` is close to a
  good start (`eventually_forall_exists_good_near`, condition 2);
* Lemma 3.12 (in `levyProkhorovEDist_chart_walkExitLaw_lt_of_goodStartAt`), the smallness of the
  cells near `∂S_k^P` (`ae_ae_eventually_cells_frontier_subset_parentBlock`) and the continuity
  of harmonic measure in the base point
  (`exists_pos_forall_levyProkhorovDist_euclideanHarmonicMeasure_lt`) transfer the estimate from
  a good start to every nearby start (`ae_ae_eventually_levyProkhorovEDist_lexMin_lt`);
* letting the accuracy tend to `0` along `1/(n+1)` gives the statement of Lemma 3.14 for these
  points (`lemma3_14_lexMin`).

The almost sure joint continuity of the Brownian exit point from `(-1, 2)²` at the starts of
`[0, 1]²` (`ExitPointContinuousAt`), the measurability of the good-start event, and the fact that
the walk leaves bounded sets are also hypotheses here.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

noncomputable section

/-! ### The chart of the square around the origin -/

/-- A closed square determines its lower left corner and its side length. -/
theorem eq_of_cornerSquare_eq {a b ℓ a' b' ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ')
    (h : cornerSquare a b ℓ = cornerSquare a' b' ℓ') : a = a' ∧ b = b' ∧ ℓ = ℓ' := by
  have key : ∀ z : ℂ, z ∈ cornerSquare a b ℓ ↔ z ∈ cornerSquare a' b' ℓ' := fun z => by rw [h]
  have h1 := (key ⟨a, b⟩).1 (mem_cornerSquare.2
    ⟨le_rfl, le_add_of_nonneg_right hℓ, le_rfl, le_add_of_nonneg_right hℓ⟩)
  have h2 := (key ⟨a + ℓ, b + ℓ⟩).1 (mem_cornerSquare.2
    ⟨le_add_of_nonneg_right hℓ, le_rfl, le_add_of_nonneg_right hℓ, le_rfl⟩)
  have h3 := (key ⟨a', b'⟩).2 (mem_cornerSquare.2
    ⟨le_rfl, le_add_of_nonneg_right hℓ', le_rfl, le_add_of_nonneg_right hℓ'⟩)
  have h4 := (key ⟨a' + ℓ', b' + ℓ'⟩).2 (mem_cornerSquare.2
    ⟨le_add_of_nonneg_right hℓ', le_rfl, le_add_of_nonneg_right hℓ', le_rfl⟩)
  simp only [mem_cornerSquare] at h1 h2 h3 h4
  obtain ⟨h11, -, h13, -⟩ := h1
  obtain ⟨-, h22, -, -⟩ := h2
  obtain ⟨h31, -, h33, -⟩ := h3
  obtain ⟨-, h42, -, -⟩ := h4
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The chart of the square `S_k` around the origin is `x ↦ |S_k|⁻¹ x - originOffset q k`. -/
theorem unitChart_originSquare (q : DyadicCoord) (k : ℤ) :
    unitChart (dyadicSide q k)
        (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) =
      fun x => (dyadicSide q k)⁻¹ • x - originOffset q k := by
  funext x
  have hc : (dyadicSide q k)⁻¹ •
      planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩ = originOffset q k := by
    rw [originOffset, ← LinearIsometryEquiv.map_smul]
    congr 1
    apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, inv_mul_eq_div]
  rw [unitChart, positiveSimilarity_apply, smul_sub, hc]

/-- The parent block `(-1, 2)²` in the chart of `S_k` is the interior of `S_k^P`. -/
theorem preimage_unitChart_originSquare (q : DyadicCoord) (k : ℤ) :
    unitChart (dyadicSide q k)
        (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) ⁻¹'
      unitOpenParentBlock = originOpenParentBlock q k := by
  rw [unitChart_originSquare, originOpenParentBlock_eq_preimage]

/-- **Lévy–Prokhorov distances in the chart of `S_k`.** The chart of `S_k` differs from the
scaling by `|S_k|⁻¹` by a translation, which does not change Lévy–Prokhorov distances. -/
theorem levyProkhorovEDist_map_unitChart_originSquare (q : DyadicCoord) (k : ℤ)
    (m₁ m₂ : Measure Plane) :
    levyProkhorovEDist
        (m₁.map (unitChart (dyadicSide q k)
          (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩)))
        (m₂.map (unitChart (dyadicSide q k)
          (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩))) =
      levyProkhorovEDist (m₁.map fun x => (dyadicSide q k)⁻¹ • x)
        (m₂.map fun x => (dyadicSide q k)⁻¹ • x) := by
  have hsplit : unitChart (dyadicSide q k)
      (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) =
      (fun y : Plane => y + -originOffset q k) ∘ fun x : Plane => (dyadicSide q k)⁻¹ • x := by
    rw [unitChart_originSquare]
    funext x
    simp only [Function.comp_apply, sub_eq_add_neg]
  have hT : Isometry fun y : Plane => y + -originOffset q k :=
    fun x y => edist_add_right x y _
  rw [hsplit, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
    ← Measure.map_map (measurable_add_const _) (measurable_const_smul _)]
  exact LatticeProb.levyProkhorovEDist_map_eq_of_isometry hT
    (MeasurableEquiv.addRight (-originOffset q k)).measurableEmbedding _ _

/-- Distances in the chart of a square of side `ℓ > 0` are distances divided by `ℓ`. -/
theorem dist_unitChart {ℓ : ℝ} (hℓ : 0 < ℓ) (c x y : Plane) :
    dist (unitChart ℓ c x) (unitChart ℓ c y) = ℓ⁻¹ * dist x y := by
  simp only [unitChart, positiveSimilarity_apply, dist_smul₀, dist_sub_right, Real.norm_eq_abs,
    abs_inv, abs_of_pos hℓ]

theorem isCompact_unitSquareStarts : IsCompact unitSquareStarts :=
  (isCompact_Icc.reProdIm isCompact_Icc).image planeCoord.continuous

/-- The closed unit square `[0, 1]²` lies in the block `(-1/2, 3/2)²`. -/
theorem unitSquareStarts_subset_unitInnerBlock : unitSquareStarts ⊆ unitInnerBlock := by
  rw [unitInnerBlock, openParentBlock_eq_reProdIm, unitSquareStarts]
  refine image_mono fun w hw => ?_
  rw [Complex.mem_reProdIm, mem_Icc, mem_Icc] at hw
  rw [Complex.mem_reProdIm, mem_Ioo, mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]

/-- The chart of the square with lower left corner `(a, b)` and side `ℓ > 0` takes the points of
the square to `[0, 1]²`. -/
theorem unitChart_mem_unitSquareStarts {a b ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ cornerSquare a b ℓ) :
    unitChart ℓ (planeCoord ⟨a, b⟩) (planeCoord z) ∈ unitSquareStarts := by
  rw [mem_cornerSquare] at hz
  have hinv : ∀ t : ℝ, ℓ⁻¹ * t = t / ℓ := fun t => inv_mul_eq_div ℓ t
  rw [unitSquareStarts, mem_planeCoord_image_iff, symm_unitChart,
    LinearIsometryEquiv.symm_apply_apply]
  simp only [Complex.mem_reProdIm, mem_Icc, Complex.smul_re, Complex.smul_im, Complex.sub_re,
    Complex.sub_im, smul_eq_mul, hinv]
  simp only [le_div_iff₀ hℓ, div_le_iff₀ hℓ]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]

/-! ### The origin is a good start -/

/-- **Condition 3 of the proof of Lemma 3.14 of arXiv:1807.07515 at the origin** (p. 45), with
accuracy `δ` and disconnection radius `η`: for almost every configuration, for every cell `K₀`
containing the origin and every law `Q` of the simple random walk started from `K₀`, for almost
every dyadic system, for all large `k`, with probability at least `1 - δ` the trace of the walk
before it hits the cells meeting the boundary of the block `(-1/2, 3/2)²` in the chart of `S_k`
separates the cells meeting the ball of radius `η` around the origin (in the chart) from those
cells. In the printed proof this follows from Theorem 1.16 and the fact that a planar Brownian
motion started from `0` disconnects a small ball around `0` from `∞` before leaving the unit ball
with probability close to `1`.

This declaration states a proposition; it does not assert that it has been proved. -/
def OriginDisconnection (μ : Measure GMSSpace) (δ η : ℝ) : Prop :=
  ∀ᵐ H ∂μ, ∀ K₀ : H.1.cells, (0 : Plane) ∈ ((K₀ : Cell) : Set Plane) →
    ∀ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K₀ Q → ∀ᵐ q ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      1 - δ ≤ (Q {ω | GraphSeparates H.1.graph
        (traceBefore id {K : H.1.cells | (((K : Cell) : Set Plane) ∩
          frontier (unitChart (dyadicSide q k)
            (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) ⁻¹'
              unitInnerBlock)).Nonempty} ω)
        {K : H.1.cells | (((K : Cell) : Set Plane) ∩
          unitChart (dyadicSide q k)
            (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) ⁻¹'
              Metric.ball (unitChart (dyadicSide q k)
                (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) 0) η).Nonempty}
        {K : H.1.cells | (((K : Cell) : Set Plane) ∩
          frontier (unitChart (dyadicSide q k)
            (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) ⁻¹'
              unitInnerBlock)).Nonempty}}).toReal

/-- **The origin is a good start for all large squares around it** (proof of Lemma 3.14 of
arXiv:1807.07515, conditions 1 and 3 at the origin). Condition 1 follows from the convergence of
Theorem 1.16 for the walk through the lexicographic minima of the cells and the joint continuity
of the Brownian exit point; condition 3 is `OriginDisconnection`. -/
theorem ae_ae_eventually_goodStartEvent_origin {μ : Measure GMSSpace}
    (hL : ConnectedAlongLines μ) {target : AnisotropicBrownianTarget}
    (hconv : ∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
      ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target)
    (hrec : ∀ᵐ H ∂μ, H.1.Recurrent)
    (hcont : ∀ z ∈ unitSquareStarts, ExitPointContinuousAt target unitOpenParentBlock z)
    {δ η : ℝ} (hδ : 0 < δ) (horigin : OriginDisconnection μ δ η) :
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ᶠ j : ℤ in atTop,
      goodStartEvent target δ η (squareAt q.1 q.2.1 q.2.2 j 0) H 0 := by
  filter_upwards [hconv, hrec, LatticeProb.CellConfigWalk.ae_forall_exists_adj hL, horigin]
    with H hHc hHr hHa hHo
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
  obtain ⟨Q, hQ⟩ : ∃ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K₀ Q :=
    ⟨_, LatticeProb.CellConfigSRW.isSRWLaw_walkLaw (H := H.1) (hH := H.2) hpi⟩
  have hcont' : ∀ w ∈ originOffsets, ExitPointContinuousAt target unitOpenParentBlock (-w) :=
    fun w hw => hcont _ (neg_mem_unitSquareStarts hw)
  filter_upwards [hHo K₀ h0K Q hQ] with q hq3
  have h1 := eventually_levyProkhorovEDist_originWalkExitLaw_lt hHr hpos hQ
    (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell))
    (hHc K₀ Q hQ _ fun K => InvarianceAssembly.lexMin_mem (K : Cell)) hcont' q hδ
  filter_upwards [h1, hq3] with k hk1 hk3
  refine ⟨⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩, dyadicSide q k,
    dyadicSide_pos q k, rfl, ?_⟩
  rw [show planeCoord (0 : ℂ) = 0 from map_zero planeCoord]
  refine ⟨K₀, h0K, Q, hQ, ?_, hk3⟩
  rw [preimage_unitChart_originSquare, levyProkhorovEDist_map_unitChart_originSquare]
  exact hk1

/-! ### Lemma 3.14 -/

/-- **Lemma 3.14 of arXiv:1807.07515 at a fixed accuracy**, for the walk through the
lexicographic minima of the cells: for every `ε > 0`, almost surely, for all large `k`, for every
`z ∈ S_k`, every cell `K` containing `z` and every law `Q` of the simple random walk started
from `K`, the exit law of `Ŷ` from `S_k^P` and the Euclidean harmonic measure of `∂S_k^P` seen
from `z`, both scaled by `|S_k|⁻¹`, are at Lévy–Prokhorov distance less than `ε`. The proof takes
good starts with accuracy `ε/4` (conditions 1 and 3), their density (condition 2, from the
re-sampling hypothesis `hbad`), Lemma 3.12 and the continuity of harmonic measure. -/
theorem ae_ae_eventually_levyProkhorovEDist_lexMin_lt {μ : Measure GMSSpace}
    [IsProbabilityMeasure μ] (hMT : MassTransport μ) (hFE : FiniteExpectation μ)
    (hL : ConnectedAlongLines μ) {target : AnisotropicBrownianTarget}
    (hconv : ∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
      ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target)
    (hrec : ∀ᵐ H ∂μ, H.1.Recurrent) (hleave : ∀ᵐ H ∂μ, H.1.LeavesBoundedSets)
    (hcont : ∀ z ∈ unitSquareStarts, ExitPointContinuousAt target unitOpenParentBlock z)
    (hbad : BadStartFractionTendsToZero μ)
    (hmeas : ∀ δ η : ℝ, MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      goodStartEvent target δ η (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2})
    (horigin : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ OriginDisconnection μ δ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      ∀ z ∈ planeCoord '' squareAt q.1 q.2.1 q.2.2 k 0, ∀ K : H.1.cells,
        z ∈ ((K : Cell) : Set Plane) →
        ∀ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K Q →
          levyProkhorovEDist
            ((H.1.walkExitLaw (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell))
              (originOpenParentBlock q k) Q).map fun x => (dyadicSide q k)⁻¹ • x)
            ((euclideanHarmonicMeasure target (originOpenParentBlock q k) z).map
              fun x => (dyadicSide q k)⁻¹ • x) < ENNReal.ofReal ε := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨η, hη, hor⟩ := horigin (ε / 4) hε4
  obtain ⟨ρ, hρ, hhm⟩ := exists_pos_forall_levyProkhorovDist_euclideanHarmonicMeasure_lt
    isOpen_unitOpenParentBlock isCompact_unitSquareStarts hcont hε4
  obtain ⟨η₁, hη₁0, hη₁1, hη₁η, hη₁ρ⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧ η₁ ≤ η ∧ η₁ ≤ ρ :=
    ⟨min (min η ρ) 1, lt_min (lt_min hη hρ) one_pos, min_le_right _ _,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  have horig := ae_ae_eventually_goodStartEvent_origin hL hconv hrec hcont hε4 hor
  have hfrac := hbad (goodStartEvent target (ε / 4) η) (hmeas (ε / 4) η)
    (goodStartEvent_similarity target (ε / 4) η) horig
  filter_upwards [hfrac, ae_ae_eventually_cells_frontier_subset_parentBlock hMT hL hFE, hrec,
    hleave, LatticeProb.CellConfigWalk.ae_forall_exists_adj hL] with H hHf hHl hHr hHlv hHa
  have : Countable H.1.cells :=
    LatticeProb.CellConfigWalk.countable_cells_of_locallyFinite H.2.locallyFinite
  filter_upwards [hHf, hHl] with q hqf hql
  filter_upwards [eventually_forall_exists_good_near q
    (G := fun k w => goodStartEvent target (ε / 4) η (squareAt q.1 q.2.1 q.2.2 k 0) H w)
    hqf hη₁0 hη₁1, hql] with k hk hkl
  rintro _ ⟨z, hz, rfl⟩ K hzK Q hQ
  obtain ⟨w, hw, ⟨c, ℓ, hℓ, hS, hG⟩, hzw⟩ := hk z hz
  have hS0 : squareAt q.1 q.2.1 q.2.2 k 0 = cornerSquare (gridFloor q.1 q.2.1 k 0)
      (gridFloor q.1 q.2.2 k 0) (dyadicSide q k) := rfl
  obtain ⟨ha, hb, hℓeq⟩ :=
    eq_of_cornerSquare_eq (dyadicSide_pos q k).le hℓ.le (hS0.symm.trans hS)
  have hc : c = ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩ :=
    Complex.ext ha.symm hb.symm
  subst hc hℓeq
  have hℓk := dyadicSide_pos q k
  rw [hS0] at hz hw
  have hzS := unitChart_mem_unitSquareStarts hℓk hz
  have hwS := unitChart_mem_unitSquareStarts hℓk hw
  have hd : dist (unitChart (dyadicSide q k)
      (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) (planeCoord z))
      (unitChart (dyadicSide q k)
        (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) (planeCoord w)) <
      η₁ := by
    rw [dist_unitChart hℓk, LinearIsometryEquiv.dist_map]
    have h1 := mul_lt_mul_of_pos_left hzw (inv_pos.2 hℓk)
    rwa [mul_comm η₁, ← mul_assoc, inv_mul_cancel₀ hℓk.ne', one_mul] at h1
  have hhm' := hhm _ hwS _ hzS (by rw [dist_comm]; exact hd.trans_le hη₁ρ)
  have hlt := levyProkhorovEDist_chart_walkExitLaw_lt_of_goodStartAt H.2 hHa hHr hHlv hℓk
    hε4.le hG (unitSquareStarts_subset_unitInnerBlock hwS)
    (unitSquareStarts_subset_unitInnerBlock hzS) (hd.trans_le hη₁η) hkl hhm' hzK hQ
  rw [preimage_unitChart_originSquare, levyProkhorovEDist_map_unitChart_originSquare] at hlt
  refine hlt.trans_le (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-- **Lemma 3.14 of arXiv:1807.07515 for the walk through the lexicographic minima of the
cells.** Under the hypotheses of Theorem 1.16, with the Brownian target of its convergence, and
with the re-sampling step (`hbad`), the measurability of the good-start events (`hmeas`), the
disconnection at the origin (`horigin`), the continuity of the Brownian exit point (`hcont`) and
the escape of the walk from bounded sets (`hleave`) as hypotheses: almost surely, for every
`δ > 0`, for all large `k`, for every `z ∈ S_k`, every cell `K` containing `z` and every law `Q`
of the simple random walk started from `K`, the exit law of `Ŷ` from `S_k^P` and the Euclidean
harmonic measure of `∂S_k^P` seen from `z`, both scaled by `|S_k|⁻¹`, are at Lévy–Prokhorov
distance less than `δ`. -/
theorem lemma3_14_lexMin {μ : Measure GMSSpace} [IsProbabilityMeasure μ]
    (hMT : MassTransport μ) (hFE : FiniteExpectation μ) (hL : ConnectedAlongLines μ)
    {target : AnisotropicBrownianTarget}
    (hconv : ∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
      ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target)
    (hrec : ∀ᵐ H ∂μ, H.1.Recurrent) (hleave : ∀ᵐ H ∂μ, H.1.LeavesBoundedSets)
    (hcont : ∀ z ∈ unitSquareStarts, ExitPointContinuousAt target unitOpenParentBlock z)
    (hbad : BadStartFractionTendsToZero μ)
    (hmeas : ∀ δ η : ℝ, MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      goodStartEvent target δ η (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2})
    (horigin : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ OriginDisconnection μ δ η) :
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℤ in atTop,
      ∀ z ∈ planeCoord '' squareAt q.1 q.2.1 q.2.2 k 0, ∀ K : H.1.cells,
        z ∈ ((K : Cell) : Set Plane) →
        ∀ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K Q →
          levyProkhorovEDist
            ((H.1.walkExitLaw (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell))
              (originOpenParentBlock q k) Q).map fun x => (dyadicSide q k)⁻¹ • x)
            ((euclideanHarmonicMeasure target (originOpenParentBlock q k) z).map
              fun x => (dyadicSide q k)⁻¹ • x) < ENNReal.ofReal δ := by
  have h := fun n : ℕ => ae_ae_eventually_levyProkhorovEDist_lexMin_lt hMT hFE hL hconv hrec
    hleave hcont hbad hmeas horigin (Nat.one_div_pos_of_nat (n := n))
  filter_upwards [ae_all_iff.2 h] with H hH
  filter_upwards [ae_all_iff.2 hH] with q hq δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hq n] with k hk z hz K hzK Q hQ
  exact (hk z hz K hzK Q hQ).trans_le (ENNReal.ofReal_le_ofReal hn.le)

end

end ReflectedGMS.GMS
