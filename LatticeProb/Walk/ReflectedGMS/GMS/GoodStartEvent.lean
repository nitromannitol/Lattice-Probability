import LatticeProb.Walk.ReflectedGMS.GMS.WalkSimilarityCovariance
import LatticeProb.Walk.ReflectedGMS.GMS.OriginParentBlock
import LatticeProb.Walk.ReflectedGMS.GMS.UniformStartBadFraction
import LatticeProb.Walk.ReflectedGMS.InvarianceAssembly
import LatticeProb.Prob.CellConfigurations.CellConfigWalkMeasurable
import LatticeProb.Prob.CellConfigurations.CellConfigSimilarity

/-!
# The good starting points of Lemma 3.14 and their covariance under similarities

In the proof of Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515, p. 45) a starting
point `w` of a square `S` is good if (condition 1) the exit law of the walk started from the cell
of `w` from the parent block `S^P` is close to the Euclidean harmonic measure of `∂S^P` seen from
`w`, and (condition 3) with high probability the walk disconnects a small ball around `w` from
the boundary of a block between `S` and `S^P` before it hits that boundary. The dyadic
re-sampling step (Lemma 2.3) applies to events which are covariant under the similarities of the
plane. This module defines the event in the chart `x ↦ ℓ⁻¹ (x - c)` of the square with lower left
corner `c` and side length `ℓ`, for the walk interpolated through the lexicographic minima of the
cells (a choice of points which is itself covariant), and proves its covariance.

* `unitChart ℓ c`: the chart `x ↦ ℓ⁻¹ (x - c)`;
* `CellConfig.GoodStartAt`: conditions 1 and 3 in the chart;
* `CellConfig.GoodStartAt.relabel`: good starting points are carried by relabellings of the cells
  by positive similarities;
* `goodStartEvent`: the event `E(S, H, w)` on squares, configurations and points of `ℂ`;
* `goodStartEvent_similarity`: its covariance, in the form of the hypothesis of
  `LatticeProb.CellConfigCappedSquare.BadStartFractionTendsToZero`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

noncomputable section

/-- The chart `x ↦ ℓ⁻¹ (x - c)` of the plane, which takes the square with lower left corner `c`
and side length `ℓ` to the unit square `[0, 1]²`. -/
def unitChart (ℓ : ℝ) (c : Plane) : Plane → Plane := positiveSimilarity ℓ⁻¹ c

theorem continuous_unitChart (ℓ : ℝ) (c : Plane) : Continuous (unitChart ℓ c) := by
  unfold unitChart positiveSimilarity
  fun_prop

/-- The chart of the image of a square under `T z = s (z - u)`: `unitChart (s ℓ) (T c) ∘ T` is
`unitChart ℓ c`. -/
theorem unitChart_positiveSimilarity {s : ℝ} (hs : 0 < s) (u : Plane) (ℓ : ℝ) (c x : Plane) :
    unitChart (s * ℓ) (positiveSimilarity s u c) (positiveSimilarity s u x) = unitChart ℓ c x := by
  simp only [unitChart, positiveSimilarity_apply]
  rw [← smul_sub, sub_sub_sub_cancel_right, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hs.ne', one_mul]

/-- Sets given in the chart of a square are carried by `T z = s (z - u)` to the same sets in the
chart of the image square. -/
theorem image_preimage_unitChart {s : ℝ} (hs : 0 < s) (u : Plane) (ℓ : ℝ) (c : Plane)
    (X : Set Plane) :
    positiveSimilarity s u '' (unitChart ℓ c ⁻¹' X) =
      unitChart (s * ℓ) (positiveSimilarity s u c) ⁻¹' X := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show unitChart (s * ℓ) (positiveSimilarity s u c) (positiveSimilarity s u x) ∈ X
    rw [unitChart_positiveSimilarity hs]
    exact hx
  · intro hy
    refine ⟨positiveSimilarity s⁻¹ (-s • u) y, ?_, positiveSimilarity_inverse_right s u y hs⟩
    show unitChart ℓ c (positiveSimilarity s⁻¹ (-s • u) y) ∈ X
    rw [← unitChart_positiveSimilarity hs u ℓ c, positiveSimilarity_inverse_right s u y hs]
    exact hy

/-- The open square `(-1/2, 3/2)²`, between the unit square `[0, 1]²` and its parent block
`(-1, 2)²`. -/
def unitInnerBlock : Set Plane := openParentBlock (1 / 6) (1 / 6) (2 / 3)

namespace CellConfig

/-- **Good starting points** (conditions 1 and 3 in the proof of Lemma 3.14 of arXiv:1807.07515,
p. 45), in the chart `unitChart ℓ c` of the square `S` with lower left corner `c` and side length
`ℓ`: the point `w` lies in a cell `K` such that, for the simple random walk started from `K` (law
`Q`), interpolated through the lexicographic minima of the cells,
1. the law of the point where it leaves the parent block `S^P` and the Euclidean harmonic measure
   of `∂S^P` seen from `w`, both in the chart, are at Lévy–Prokhorov distance less than `δ`;
3. with probability at least `1 - δ`, the trace of the walk before it hits the cells meeting the
   boundary of the block `(-1/2, 3/2)²` (in the chart) separates the cells meeting the ball of
   radius `η` around `w` (in the chart) from those cells. -/
def GoodStartAt (H : CellConfig) (target : AnisotropicBrownianTarget) (δ η ℓ : ℝ)
    (c w : Plane) : Prop :=
  ∃ K : H.cells, w ∈ ((K : Cell) : Set Plane) ∧ ∃ Q : Measure (ℕ → H.cells), H.IsSRWLaw K Q ∧
    levyProkhorovEDist
        ((H.walkExitLaw (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
          (unitChart ℓ c ⁻¹' unitOpenParentBlock) Q).map (unitChart ℓ c))
        ((euclideanHarmonicMeasure target (unitChart ℓ c ⁻¹' unitOpenParentBlock) w).map
          (unitChart ℓ c)) < ENNReal.ofReal δ ∧
      1 - δ ≤ (Q {ω | GraphSeparates H.graph
        (traceBefore id {K : H.cells |
          (((K : Cell) : Set Plane) ∩ frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty} ω)
        {K : H.cells | (((K : Cell) : Set Plane) ∩
          unitChart ℓ c ⁻¹' Metric.ball (unitChart ℓ c w) η).Nonempty}
        {K : H.cells | (((K : Cell) : Set Plane) ∩
          frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty}}).toReal

/-- The lexicographic minimum of a cell is carried by a relabelling by a positive similarity. -/
theorem lexMin_relabel {H H' : CellConfig} {s : ℝ} (hs : 0 < s) {u : Plane}
    (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (K : H.cells) :
    InvarianceAssembly.lexMin (e K : Cell) =
      positiveSimilarity s u (InvarianceAssembly.lexMin (K : Cell)) := by
  apply InvarianceAssembly.isLexMin_unique (InvarianceAssembly.isLexMin_lexMin (e K : Cell))
  rw [he K]
  exact InvarianceAssembly.isLexMin_positiveSimilarity
    (InvarianceAssembly.isLexMin_lexMin (K : Cell)) hs u

/-- **Good starting points are carried by relabellings by positive similarities**: if every cell
of `H` is mapped by `T z = s (z - u)` to its label in `H'` and the conductances are unchanged,
then `T w` is a good starting point of `H'` for the image square whenever `w` is one of `H`. -/
theorem GoodStartAt.relabel {H H' : CellConfig} [Countable H.cells] {s : ℝ} (hs : 0 < s)
    (u : Plane) (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') {target : AnisotropicBrownianTarget}
    {δ η ℓ : ℝ} {c w : Plane} (h : H.GoodStartAt target δ η ℓ c w) :
    H'.GoodStartAt target δ η (s * ℓ) (positiveSimilarity s u c) (positiveSimilarity s u w) := by
  obtain ⟨K, hwK, Q, hQ, h1, h3⟩ := h
  have hQ' := isSRWLaw_relabel e hc hQ
  have hQ'P := hQ'.1
  have hT : Continuous (positiveSimilarity s u) :=
    (positiveSimilarityHomeomorph s u hs).continuous
  have hN' := continuous_unitChart (s * ℓ) (positiveSimilarity s u c)
  have hU : IsOpen (unitChart ℓ c ⁻¹' unitOpenParentBlock) :=
    isOpen_unitOpenParentBlock.preimage (continuous_unitChart ℓ c)
  have hcomp : unitChart (s * ℓ) (positiveSimilarity s u c) ∘ positiveSimilarity s u =
      unitChart ℓ c :=
    funext (unitChart_positiveSimilarity hs u ℓ c)
  have hfront : positiveSimilarity s u '' frontier (unitChart ℓ c ⁻¹' unitInnerBlock) =
      frontier (unitChart (s * ℓ) (positiveSimilarity s u c) ⁻¹' unitInnerBlock) := by
    rw [← image_preimage_unitChart hs u ℓ c]
    exact (positiveSimilarityHomeomorph s u hs).image_frontier _
  have hball : positiveSimilarity s u '' (unitChart ℓ c ⁻¹' Metric.ball (unitChart ℓ c w) η) =
      unitChart (s * ℓ) (positiveSimilarity s u c) ⁻¹' Metric.ball
        (unitChart (s * ℓ) (positiveSimilarity s u c) (positiveSimilarity s u w)) η := by
    rw [image_preimage_unitChart hs u ℓ c, unitChart_positiveSimilarity hs u ℓ c]
  have hsep := measure_separation_le_relabel hs e he hc
    (frontier (unitChart ℓ c ⁻¹' unitInnerBlock))
    (unitChart ℓ c ⁻¹' Metric.ball (unitChart ℓ c w) η) Q
  rw [hfront, hball] at hsep
  refine ⟨e K, ?_, Q.map fun ω n => e (ω n), hQ', ?_,
    h3.trans (ENNReal.toReal_mono (measure_ne_top _ _) hsep)⟩
  · rw [he K]
    exact mem_image_of_mem _ hwK
  · rw [← image_preimage_unitChart hs u ℓ c unitOpenParentBlock,
      walkExitLaw_relabel hs u e (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
        (fun K' : H'.cells => InvarianceAssembly.lexMin (K' : Cell)) (lexMin_relabel hs e he) hU Q,
      euclideanHarmonicMeasure_positiveSimilarity target hU hs u w,
      Measure.map_map hN'.measurable hT.measurable, Measure.map_map hN'.measurable hT.measurable,
      hcomp]
    exact h1

end CellConfig

/-- The image of the square `[a, a + ℓ] × [b, b + ℓ]` (`c = a + b i`) under `z ↦ s z + b'` is the
square with lower left corner `s c + b'` and side length `s ℓ`. -/
theorem image_smul_add_cornerSquare {s : ℝ} (hs : 0 < s) (b c : ℂ) (ℓ : ℝ) :
    (fun z : ℂ => s • z + b) '' cornerSquare c.re c.im ℓ =
      cornerSquare (s • c + b).re (s • c + b).im (s * ℓ) := by
  have hcomp : (fun z : ℂ => s • z + b) = (fun z : ℂ => z + b) ∘ fun z : ℂ => s • z := rfl
  rw [hcomp, image_comp, image_smul_cornerSquare hs, image_add_cornerSquare]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]

/-- **The good-start event** `E(S, H, w)` of the proof of Lemma 3.14 of arXiv:1807.07515: `S` is a
square `[a, a + ℓ] × [b, b + ℓ]` with `ℓ > 0` and `w` is a good starting point for it
(`CellConfig.GoodStartAt`, in the chart of `S`), with accuracy `δ` and disconnection radius `η`
(relative to `ℓ`). -/
def goodStartEvent (target : AnisotropicBrownianTarget) (δ η : ℝ) (S : Set ℂ) (H : GMSSpace)
    (w : ℂ) : Prop :=
  ∃ (c : ℂ) (ℓ : ℝ), 0 < ℓ ∧ S = cornerSquare c.re c.im ℓ ∧
    H.1.GoodStartAt target δ η ℓ (planeCoord c) (planeCoord w)

/-- **Covariance of the good-start event under the similarities of the plane**: the covariance
hypothesis of `LatticeProb.CellConfigCappedSquare.BadStartFractionTendsToZero` holds for
`goodStartEvent target δ η`. -/
theorem goodStartEvent_similarity (target : AnisotropicBrownianTarget) (δ η : ℝ) :
    ∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ (S : Set ℂ) (w : ℂ),
        (goodStartEvent target δ η ((fun z : ℂ => s • z + similarityOffset s u) '' S) H'
          (s • w + similarityOffset s u) ↔ goodStartEvent target δ η S H w) := by
  intro s u hs H H' hsim S w
  obtain ⟨H'1, hH'1⟩ := H'
  have h1 : H'1 = H.1.similarity s u hs := hsim
  subst h1
  have : Countable H.1.cells :=
    LatticeProb.CellConfigWalk.countable_cells_of_locallyFinite H.2.locallyFinite
  have : Countable (H.1.similarity s u hs).cells :=
    LatticeProb.CellConfigWalk.countable_cells_of_locallyFinite hH'1.locallyFinite
  have hinv : 0 < s⁻¹ := inv_pos.mpr hs
  have hid : ∀ z : ℂ, s⁻¹ • (s • z + similarityOffset s u) + similarityOffset s⁻¹ (-s • u) = z :=
    fun z => planeCoord.injective (by
      rw [planeCoord_smul_add_similarityOffset, planeCoord_smul_add_similarityOffset,
        positiveSimilarity_inverse_left s u _ hs])
  have he : ∀ K : H.1.cells, ((CellConfig.similarityCellEquiv s u hs K : Cell) : Set Plane) =
      positiveSimilarity s u '' ((K : Cell) : Set Plane) :=
    fun K => CellConfig.coe_similarityCellEquiv_eq_image hs K
  have hc : ∀ K K' : H.1.cells,
      (H.1.similarity s u hs).c (CellConfig.similarityCellEquiv s u hs K)
        (CellConfig.similarityCellEquiv s u hs K') = H.1.c K K' :=
    fun K K' => CellConfig.similarity_c_transformCell s u hs K K'
  constructor
  · rintro ⟨c, ℓ, hℓ, hS, hG⟩
    refine ⟨s⁻¹ • c + similarityOffset s⁻¹ (-s • u), s⁻¹ * ℓ, mul_pos hinv hℓ, ?_, ?_⟩
    · calc S = (fun z : ℂ => s⁻¹ • z + similarityOffset s⁻¹ (-s • u)) ''
            ((fun z : ℂ => s • z + similarityOffset s u) '' S) := by
            rw [image_image]
            simp only [hid, image_id']
        _ = _ := by rw [hS, image_smul_add_cornerSquare hinv]
    · have hG' := CellConfig.GoodStartAt.relabel hinv (-s • u)
        (CellConfig.similarityCellEquiv s u hs).symm
        (CellConfig.coe_symm_relabel hs (CellConfig.similarityCellEquiv s u hs) he)
        (CellConfig.c_symm_relabel (CellConfig.similarityCellEquiv s u hs) hc) hG
      rw [planeCoord_smul_add_similarityOffset, positiveSimilarity_inverse_left s u _ hs] at hG'
      rwa [planeCoord_smul_add_similarityOffset]
  · rintro ⟨c, ℓ, hℓ, hS, hG⟩
    refine ⟨s • c + similarityOffset s u, s * ℓ, mul_pos hs hℓ, ?_, ?_⟩
    · rw [hS, image_smul_add_cornerSquare hs]
    · rw [planeCoord_smul_add_similarityOffset, planeCoord_smul_add_similarityOffset]
      exact CellConfig.GoodStartAt.relabel hs u (CellConfig.similarityCellEquiv s u hs) he hc hG

end

end ReflectedGMS.GMS
