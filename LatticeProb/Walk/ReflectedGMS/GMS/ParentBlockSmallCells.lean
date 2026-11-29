import LatticeProb.Walk.ReflectedGMS.GMS.GoodStartEvent
import LatticeProb.Prob.CellConfigurations.CellConfigCellDiameterSublinear

/-!
# Gwynne–Miller–Sheffield, Lemma 3.14: the cells meeting the boundary of the inner block

In the proof of Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515, p. 45), Lemma 3.12
is applied to the walk stopped when it first hits a cell meeting the boundary of a block between
the square `S_k` and its parent block `S_k^P`; the exit point of the walk from `S_k^P` is determined
after that time only if those cells lie in `S_k^P`. This module derives this from the smallness
of the cells (Lemma 2.9 of arXiv:1807.07515) and the dyadic ancestors of side `4 |S_k|` (Lemma 2.8):

* `SmallMeetingCells ε H S`: every cell of `H` meeting `S` has `diam(K)² ≤ ε² Area(S)`;
* `measurableSet_smallMeetingCells_cornerSquare`: the event is measurable in the parameters of a
  closed square;
* `ae_ae_eventually_smallMeetingCells_squareAt`: Lemma 2.9 in this form;
* `subset_preimage_unitOpenParentBlock_of_smallMeetingCells`: if the cells meeting the square
  `[a - ℓ, a + 3ℓ] × [b - ℓ, b + 3ℓ]` have diameter at most `ℓ / 4`, then every cell meeting the
  boundary of the block `(-1/2, 3/2)²` in the chart of the square with lower left corner `(a, b)`
  and side length `ℓ` lies in the parent block `(-1, 2)²` in that chart;
* `ae_ae_eventually_cells_frontier_subset_parentBlock`: almost surely this holds for the squares
  `S_k` around the origin for all large `k`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

noncomputable section

/-- The event `E_ε(S, H)`: every cell `K` of `H` meeting `S` has `diam(K)² ≤ ε² Area(S)` (for a
square, `diam(K) ≤ ε |S|`). -/
def SmallMeetingCells (ε : ℝ) (H : GMSSpace) (S : Set ℂ) : Prop :=
  ∀ K : H.1.cells, (complexCells H.1 K ∩ S).Nonempty →
    ENNReal.ofReal (Metric.diam ((K : Cell) : Set Plane) ^ 2) ≤ ENNReal.ofReal (ε ^ 2) * volume S

/-- The parameters of the closed squares meeting a compact set form a closed set. -/
theorem isClosed_inter_cornerSquare_nonempty {A : Set ℂ} (hA : IsCompact A) :
    IsClosed {p : ℝ × ℝ × ℝ | (A ∩ cornerSquare p.1 p.2.1 p.2.2).Nonempty} := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hre : Continuous fun x : (ℝ × ℝ × ℝ) × A => (x.2 : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have him : Continuous fun x : (ℝ × ℝ × ℝ) × A => (x.2 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  have ha : Continuous fun x : (ℝ × ℝ × ℝ) × A => x.1.1 := continuous_fst.comp continuous_fst
  have hb : Continuous fun x : (ℝ × ℝ × ℝ) × A => x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hl : Continuous fun x : (ℝ × ℝ × ℝ) × A => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hC : IsClosed ({x : (ℝ × ℝ × ℝ) × A | x.1.1 ≤ (x.2 : ℂ).re} ∩
      ({x : (ℝ × ℝ × ℝ) × A | (x.2 : ℂ).re ≤ x.1.1 + x.1.2.2} ∩
        ({x : (ℝ × ℝ × ℝ) × A | x.1.2.1 ≤ (x.2 : ℂ).im} ∩
          {x : (ℝ × ℝ × ℝ) × A | (x.2 : ℂ).im ≤ x.1.2.1 + x.1.2.2}))) :=
    (isClosed_le ha hre).inter ((isClosed_le hre (ha.add hl)).inter
      ((isClosed_le hb him).inter (isClosed_le him (hb.add hl))))
  have heq : {p : ℝ × ℝ × ℝ | (A ∩ cornerSquare p.1 p.2.1 p.2.2).Nonempty} =
      Prod.fst '' ({x : (ℝ × ℝ × ℝ) × A | x.1.1 ≤ (x.2 : ℂ).re} ∩
        ({x : (ℝ × ℝ × ℝ) × A | (x.2 : ℂ).re ≤ x.1.1 + x.1.2.2} ∩
          ({x : (ℝ × ℝ × ℝ) × A | x.1.2.1 ≤ (x.2 : ℂ).im} ∩
            {x : (ℝ × ℝ × ℝ) × A | (x.2 : ℂ).im ≤ x.1.2.1 + x.1.2.2}))) := by
    ext p
    constructor
    · rintro ⟨z, hzA, hz⟩
      exact ⟨(p, ⟨z, hzA⟩), mem_cornerSquare.1 hz, rfl⟩
    · rintro ⟨⟨p', z⟩, hz, rfl⟩
      exact ⟨z, z.2, mem_cornerSquare.2 hz⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hC

/-- The event `SmallMeetingCells ε H` is measurable in the parameters of a closed square. -/
theorem measurableSet_smallMeetingCells_cornerSquare (ε : ℝ) (H : GMSSpace) :
    MeasurableSet {p : ℝ × ℝ × ℝ | SmallMeetingCells ε H (cornerSquare p.1 p.2.1 p.2.2)} := by
  have := countable_cells H.2
  have hm : Measurable fun p : ℝ × ℝ × ℝ => volume (cornerSquare p.1 p.2.1 p.2.2) := by
    simp_rw [volume_cornerSquare]
    exact (ENNReal.measurable_ofReal.comp measurable_snd.snd).mul
      (ENNReal.measurable_ofReal.comp measurable_snd.snd)
  have heq : {p : ℝ × ℝ × ℝ | SmallMeetingCells ε H (cornerSquare p.1 p.2.1 p.2.2)} =
      ⋂ K : H.1.cells,
        ({p : ℝ × ℝ × ℝ | (complexCells H.1 K ∩ cornerSquare p.1 p.2.1 p.2.2).Nonempty}ᶜ ∪
          {p : ℝ × ℝ × ℝ | ENNReal.ofReal (Metric.diam ((K : Cell) : Set Plane) ^ 2) ≤
            ENNReal.ofReal (ε ^ 2) * volume (cornerSquare p.1 p.2.1 p.2.2)}) := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, SmallMeetingCells,
      imp_iff_not_or]
  rw [heq]
  exact MeasurableSet.iInter fun K =>
    (isClosed_inter_cornerSquare_nonempty (isCompact_complexCells K)).measurableSet.compl.union
      (measurableSet_le measurable_const (measurable_const.mul hm))

/-- A diameter bound `d ≤ ε ℓ` in the area form `d² ≤ ε² ℓ²`. -/
theorem ofReal_sq_le_ofReal_sq_mul {d ε ℓ : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ ε * ℓ) (hℓ : 0 ≤ ℓ) :
    ENNReal.ofReal (d ^ 2) ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal ℓ * ENNReal.ofReal ℓ) := by
  rw [← ENNReal.ofReal_mul hℓ, ← ENNReal.ofReal_mul (sq_nonneg ε)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc d ^ 2 ≤ (ε * ℓ) ^ 2 := pow_le_pow_left₀ hd0 hd 2
    _ = ε ^ 2 * (ℓ * ℓ) := by ring

/-- **The cells meeting the squares around the origin are small** (Lemma 2.9 of
arXiv:1807.07515, in the form of the event `SmallMeetingCells`): for `0 < ε < 1`, almost surely,
for all large `k`, every cell `K` meeting `S_k` has `diam(K)² ≤ ε² Area(S_k)`. -/
theorem ae_ae_eventually_smallMeetingCells_squareAt {μ : Measure GMSSpace} [IsFiniteMeasure μ]
    (hMT : MassTransport μ) (hL : ConnectedAlongLines μ) (hFE : FiniteExpectation μ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      SmallMeetingCells ε H (squareAt q.1 q.2.1 q.2.2 k 0) := by
  filter_upwards [ae_ae_eventually_diam_le_int hMT hL hFE] with H hH
  filter_upwards [hH] with q hq
  filter_upwards [hq ε ⟨hε0, hε1⟩] with k hk
  intro K hK
  obtain ⟨z, hzK, hzS⟩ := hK
  have hmem : (K : Cell) ∈ H.1.restrict (planeCoord '' squareAt q.1 q.2.1 q.2.2 k 0) :=
    ⟨K.2, planeCoord z, Set.mem_preimage.1 hzK, Set.mem_image_of_mem planeCoord hzS⟩
  have hd := hk (K : Cell) hmem
  have hℓ : (0 : ℝ) ≤ (2 : ℝ) ^ (q.1 + (k : ℝ)) := by positivity
  rw [show squareAt q.1 q.2.1 q.2.2 k 0 = cornerSquare (gridFloor q.1 q.2.1 k (0 : ℂ).re)
      (gridFloor q.1 q.2.2 k (0 : ℂ).im) ((2 : ℝ) ^ (q.1 + (k : ℝ))) from rfl,
    volume_cornerSquare]
  exact ofReal_sq_le_ofReal_sq_mul Metric.diam_nonneg hd hℓ

/-- The block `(-1/2, 3/2)²` lies in the closed block `[-1/2, 3/2]²`. -/
theorem unitInnerBlock_subset_closedInnerBlock :
    unitInnerBlock ⊆ planeCoord '' (Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Icc (-1 / 2 : ℝ) (3 / 2)) := by
  rw [unitInnerBlock, openParentBlock_eq_reProdIm]
  refine image_mono fun w hw => ?_
  rw [Complex.mem_reProdIm, mem_Ioo, mem_Ioo] at hw
  rw [Complex.mem_reProdIm, mem_Icc, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]

/-- A point on the boundary of the preimage of `(-1/2, 3/2)²` under the chart lies in the preimage
of `[-1/2, 3/2]²`. -/
theorem symm_unitChart_mem_of_mem_frontier {ℓ : ℝ} {c x : Plane}
    (hx : x ∈ frontier (unitChart ℓ c ⁻¹' unitInnerBlock)) :
    planeCoord.symm (unitChart ℓ c x) ∈ Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Icc (-1 / 2 : ℝ) (3 / 2) := by
  have hcl : IsClosed (planeCoord '' (Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Icc (-1 / 2 : ℝ) (3 / 2))) :=
    ((isCompact_Icc.reProdIm isCompact_Icc).image planeCoord.continuous).isClosed
  have h1 : x ∈ unitChart ℓ c ⁻¹'
      (planeCoord '' (Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Icc (-1 / 2 : ℝ) (3 / 2))) :=
    closure_minimal (preimage_mono unitInnerBlock_subset_closedInnerBlock)
      (hcl.preimage (continuous_unitChart ℓ c)) (frontier_subset_closure hx)
  exact (mem_planeCoord_image_iff _ _).1 (Set.mem_preimage.1 h1)

/-- The chart of the square with lower left corner `(a, b)` and side length `ℓ` in the coordinates
of `ℂ`. -/
theorem symm_unitChart (ℓ a b : ℝ) (y : Plane) :
    planeCoord.symm (unitChart ℓ (planeCoord ⟨a, b⟩) y) =
      ℓ⁻¹ • (planeCoord.symm y - ⟨a, b⟩) := by
  simp only [unitChart, positiveSimilarity_apply, map_smul, map_sub,
    LinearIsometryEquiv.symm_apply_apply]

/-- **The cells meeting the boundary of the inner block lie in the parent block.** If every cell
meeting the square `[a - ℓ, a + 3ℓ] × [b - ℓ, b + 3ℓ]` has `diam(K)² ≤ (1/16)² (4ℓ)²`, then every
cell meeting the boundary of the preimage of `(-1/2, 3/2)²` under the chart of the square with
lower left corner `(a, b)` and side length `ℓ` lies in the preimage of `(-1, 2)²`. -/
theorem subset_preimage_unitOpenParentBlock_of_smallMeetingCells {H : GMSSpace} {a b ℓ : ℝ}
    (hℓ : 0 < ℓ) (hsmall : SmallMeetingCells (1 / 16) H (cornerSquare (a - ℓ) (b - ℓ) (4 * ℓ)))
    (K : H.1.cells)
    (hK : (((K : Cell) : Set Plane) ∩
      frontier (unitChart ℓ (planeCoord ⟨a, b⟩) ⁻¹' unitInnerBlock)).Nonempty) :
    ((K : Cell) : Set Plane) ⊆ unitChart ℓ (planeCoord ⟨a, b⟩) ⁻¹' unitOpenParentBlock := by
  obtain ⟨x, hxK, hxF⟩ := hK
  have hinv : ∀ t : ℝ, ℓ⁻¹ * t = t / ℓ := fun t => inv_mul_eq_div ℓ t
  have hx := symm_unitChart_mem_of_mem_frontier hxF
  rw [symm_unitChart] at hx
  simp only [Complex.mem_reProdIm, mem_Icc, Complex.smul_re, Complex.smul_im, Complex.sub_re,
    Complex.sub_im, smul_eq_mul, hinv] at hx
  simp only [le_div_iff₀ hℓ, div_le_iff₀ hℓ] at hx
  have hmeet : (complexCells H.1 K ∩ cornerSquare (a - ℓ) (b - ℓ) (4 * ℓ)).Nonempty := by
    refine ⟨planeCoord.symm x, ?_, ?_⟩
    · show planeCoord (planeCoord.symm x) ∈ ((K : Cell) : Set Plane)
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hxK
    · rw [mem_cornerSquare]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  have hd := hsmall K hmeet
  rw [volume_cornerSquare, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 * ℓ by positivity),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (1 / 16) ^ 2 by positivity),
    ENNReal.ofReal_le_ofReal_iff (show (0 : ℝ) ≤ (1 / 16) ^ 2 * (4 * ℓ * (4 * ℓ)) by
      positivity)] at hd
  have hd0 : 0 ≤ Metric.diam ((K : Cell) : Set Plane) := Metric.diam_nonneg
  have hdiam : Metric.diam ((K : Cell) : Set Plane) ≤ ℓ / 4 := by nlinarith
  intro y hyK
  have hyx : dist y x ≤ ℓ / 4 :=
    (Metric.dist_le_diam_of_mem (K : Cell).isCompact.isBounded hyK hxK).trans hdiam
  have e : planeCoord.symm y - planeCoord.symm x = planeCoord.symm (y - x) :=
    (map_sub planeCoord.symm y x).symm
  have hre : |(planeCoord.symm y).re - (planeCoord.symm x).re| ≤ ℓ / 4 := by
    have h := Complex.abs_re_le_norm (planeCoord.symm y - planeCoord.symm x)
    rw [Complex.sub_re, e, LinearIsometryEquiv.norm_map, ← dist_eq_norm] at h
    exact h.trans hyx
  have him : |(planeCoord.symm y).im - (planeCoord.symm x).im| ≤ ℓ / 4 := by
    have h := Complex.abs_im_le_norm (planeCoord.symm y - planeCoord.symm x)
    rw [Complex.sub_im, e, LinearIsometryEquiv.norm_map, ← dist_eq_norm] at h
    exact h.trans hyx
  rw [abs_le] at hre him
  rw [Set.mem_preimage, unitOpenParentBlock, openParentBlock_eq_reProdIm, mem_planeCoord_image_iff,
    symm_unitChart]
  simp only [Complex.mem_reProdIm, mem_Ioo, Complex.smul_re, Complex.smul_im, Complex.sub_re,
    Complex.sub_im, smul_eq_mul, hinv]
  simp only [lt_div_iff₀ hℓ, div_lt_iff₀ hℓ]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2, hre.1, hre.2, him.1, him.2]

/-- **The cells meeting the boundary of the inner block of `S_k` lie in `S_k^P`** (used with
Lemma 3.12 in the proof of Lemma 3.14 of arXiv:1807.07515): under the mass-transport principle,
connectedness along lines and the finite-expectation hypothesis, almost surely, for all large `k`,
every cell meeting the boundary of the preimage of `(-1/2, 3/2)²` under the chart of `S_k` lies in
the preimage of `(-1, 2)²`, which is the interior of `S_k^P`. The proof applies Lemma 2.8 (the
dyadic ancestor of side `4 |S_k|` containing `S_k^P`) to the event of Lemma 2.9. -/
theorem ae_ae_eventually_cells_frontier_subset_parentBlock {μ : Measure GMSSpace}
    [IsFiniteMeasure μ] (hMT : MassTransport μ) (hL : ConnectedAlongLines μ)
    (hFE : FiniteExpectation μ) :
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ᶠ k : ℤ in atTop, ∀ K : H.1.cells,
      (((K : Cell) : Set Plane) ∩ frontier (unitChart (dyadicSide q k)
        (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) ⁻¹'
          unitInnerBlock)).Nonempty →
      ((K : Cell) : Set Plane) ⊆ unitChart (dyadicSide q k)
        (planeCoord ⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩) ⁻¹'
          unitOpenParentBlock := by
  have hanc := ae_ae_eventually_dyadicAncestor_side_four (μ := μ)
    (E := fun S H => SmallMeetingCells (1 / 16) H S)
    (Eventually.of_forall fun H => measurableSet_smallMeetingCells_cornerSquare (1 / 16) H)
    (ae_ae_eventually_smallMeetingCells_squareAt hMT hL hFE (by norm_num) (by norm_num))
  filter_upwards [hanc] with H hH
  filter_upwards [hH] with q hq
  filter_upwards [hq] with k hk
  intro K hK
  have hk' : SmallMeetingCells (1 / 16) H (cornerSquare (gridFloor q.1 q.2.1 k 0 - dyadicSide q k)
      (gridFloor q.1 q.2.2 k 0 - dyadicSide q k) (4 * dyadicSide q k)) := by
    simpa only [Complex.zero_re, Complex.zero_im, dyadicSide] using hk
  exact subset_preimage_unitOpenParentBlock_of_smallMeetingCells (dyadicSide_pos q k) hk' K hK

end

end ReflectedGMS.GMS
