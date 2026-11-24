import LatticeProb.Bonanno.ReflectedGMS.GMS.CompactOffsetExitLaw

/-!
# The parent block of the square around the origin, after scaling

Notation 3.13 of Gwynne, Miller and Sheffield (arXiv:1807.07515): for a square `S`, `S^P` is the
square with the same centre as `S` and side length `3|S|`. For the square `S_k` of generation `k`
of the dyadic system containing the origin, with lower left corner `(a, b)` and side length `ℓ`,
the interior of `S_k^P` scaled by `ℓ⁻¹` is the open square `(-1, 2)²` translated by the offset
`(a, b)/ℓ`, which lies in the closed square `[-1, 0]²` (the origin lies in `S_k`).

* `unitOpenParentBlock`: the open square `(-1, 2)²`;
* `isOpen_openParentBlock`: the interior of a parent block is open;
* `originOpenParentBlock_eq_preimage`: `S_k^P = ℓ (unitOpenParentBlock + originOffset q k)`;
* `originOffset_mem_originOffsets`, `isCompact_originOffsets`: the offsets lie in the compact
  square `[-1, 0]²`;
* `neg_mem_unitSquareStarts`: the corresponding starting points `-originOffset q k` lie in the
  closed unit square `[0, 1]²`, inside `(-1, 2)²`;
* `tendsto_dyadicSide_atTop`: the side lengths tend to infinity;
* `eventually_levyProkhorovEDist_originWalkExitLaw_lt`: the starting point of Theorem 1.16 is a
  good start for all large origin squares: for the walk of Theorem 1.16, the exit law of `Ŷ` from
  `S_k^P` and the Euclidean harmonic measure of `∂S_k^P` seen from the origin, both scaled by
  `|S_k|⁻¹`, are eventually `δ`-close in Lévy–Prokhorov distance.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

noncomputable section

/-- The open square `(-1, 2)²`, the interior of the parent block of the unit square `[0, 1]²`. -/
def unitOpenParentBlock : Set Plane := openParentBlock 0 0 1

/-- The closed square `[-1, 0]²` of offsets, in the plane. -/
def originOffsets : Set Plane := planeCoord '' (Icc (-1) 0 ×ℂ Icc (-1) 0)

/-- The closed unit square `[0, 1]²`, in the plane. -/
def unitSquareStarts : Set Plane := planeCoord '' (Icc 0 1 ×ℂ Icc 0 1)

/-- The offset `(a, b)/ℓ` of the square `S_k = [a, a + ℓ] × [b, b + ℓ]` of generation `k`
containing the origin. -/
def originOffset (q : DyadicCoord) (k : ℤ) : Plane :=
  planeCoord ⟨gridFloor q.1 q.2.1 k 0 / dyadicSide q k, gridFloor q.1 q.2.2 k 0 / dyadicSide q k⟩

theorem dyadicSide_pos (q : DyadicCoord) (k : ℤ) : 0 < dyadicSide q k := by
  unfold dyadicSide
  positivity

/-- The side lengths of the squares around the origin tend to infinity. -/
theorem tendsto_dyadicSide_atTop (q : DyadicCoord) :
    Tendsto (fun k : ℤ => dyadicSide q k) atTop atTop :=
  (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
    (tendsto_atTop_add_const_left atTop q.1 ((tendsto_intCast_atTop_iff (R := ℝ)).2 tendsto_id))

theorem openParentBlock_eq_reProdIm (a b ℓ : ℝ) :
    openParentBlock a b ℓ =
      planeCoord '' (Ioo (a - ℓ) (a + 2 * ℓ) ×ℂ Ioo (b - ℓ) (b + 2 * ℓ)) := by
  unfold openParentBlock
  congr 1
  ext w
  simp only [mem_ofPred_eq, Complex.mem_reProdIm, mem_Ioo, and_assoc]

/-- The interior of a parent block is open. -/
theorem isOpen_openParentBlock (a b ℓ : ℝ) : IsOpen (openParentBlock a b ℓ) := by
  rw [openParentBlock_eq_reProdIm]
  exact planeCoord.toHomeomorph.isOpenMap _ (isOpen_Ioo.reProdIm isOpen_Ioo)

theorem isOpen_unitOpenParentBlock : IsOpen unitOpenParentBlock :=
  isOpen_openParentBlock 0 0 1

theorem isCompact_originOffsets : IsCompact originOffsets :=
  (isCompact_Icc.reProdIm isCompact_Icc).image planeCoord.continuous

theorem mem_planeCoord_image_iff (S : Set ℂ) (x : Plane) :
    x ∈ planeCoord '' S ↔ planeCoord.symm x ∈ S :=
  ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun h => ⟨_, h, planeCoord.apply_symm_apply x⟩⟩

/-- **Scaling a parent block.** For `ℓ > 0`, the open square
`(a - ℓ, a + 2ℓ) × (b - ℓ, b + 2ℓ)` is the set of points `x` with `ℓ⁻¹ x - (a, b)/ℓ ∈ (-1, 2)²`. -/
theorem openParentBlock_eq_preimage (a b : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    openParentBlock a b ℓ = (fun x : Plane => ℓ⁻¹ • x - planeCoord ⟨a / ℓ, b / ℓ⟩) ⁻¹'
      unitOpenParentBlock := by
  have hrw : ∀ t c : ℝ, ℓ⁻¹ * t - c / ℓ = (t - c) / ℓ := fun t c => by ring
  ext x
  simp only [mem_preimage, unitOpenParentBlock, openParentBlock, mem_planeCoord_image_iff,
    map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply, mem_ofPred_eq, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, hrw, lt_div_iff₀ hℓ,
    div_lt_iff₀ hℓ]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The scaled parent block of the square around the origin.** The interior of `S_k^P` is the
dilate by `|S_k|` of `(-1, 2)²` translated by `originOffset q k`. -/
theorem originOpenParentBlock_eq_preimage (q : DyadicCoord) (k : ℤ) :
    originOpenParentBlock q k = (fun x : Plane => (dyadicSide q k)⁻¹ • x - originOffset q k) ⁻¹'
      unitOpenParentBlock :=
  openParentBlock_eq_preimage _ _ (dyadicSide_pos q k)

/-- The offsets of the squares around the origin lie in `[-1, 0]²`. -/
theorem originOffset_mem_originOffsets (q : DyadicCoord) (k : ℤ) :
    originOffset q k ∈ originOffsets := by
  have hℓ := dyadicSide_pos q k
  have ha : gridFloor q.1 q.2.1 k 0 ≤ 0 := latticeFloor_le hℓ _ _
  have ha' : 0 < gridFloor q.1 q.2.1 k 0 + dyadicSide q k := lt_latticeFloor_add hℓ _ _
  have hb : gridFloor q.1 q.2.2 k 0 ≤ 0 := latticeFloor_le hℓ _ _
  have hb' : 0 < gridFloor q.1 q.2.2 k 0 + dyadicSide q k := lt_latticeFloor_add hℓ _ _
  have h1 : -1 ≤ gridFloor q.1 q.2.1 k 0 / dyadicSide q k := by
    rw [le_div_iff₀ hℓ]; linarith
  have h2 : gridFloor q.1 q.2.1 k 0 / dyadicSide q k ≤ 0 := by
    rw [div_le_iff₀ hℓ]; linarith
  have h3 : -1 ≤ gridFloor q.1 q.2.2 k 0 / dyadicSide q k := by
    rw [le_div_iff₀ hℓ]; linarith
  have h4 : gridFloor q.1 q.2.2 k 0 / dyadicSide q k ≤ 0 := by
    rw [div_le_iff₀ hℓ]; linarith
  exact ⟨_, Complex.mem_reProdIm.2 ⟨mem_Icc.2 ⟨h1, h2⟩, mem_Icc.2 ⟨h3, h4⟩⟩, rfl⟩

/-- The starting points `-w`, `w ∈ [-1, 0]²`, lie in the closed unit square. -/
theorem neg_mem_unitSquareStarts {w : Plane} (hw : w ∈ originOffsets) :
    -w ∈ unitSquareStarts := by
  obtain ⟨c, hc, rfl⟩ := hw
  rw [Complex.mem_reProdIm, mem_Icc, mem_Icc] at hc
  refine ⟨-c, Complex.mem_reProdIm.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, mem_Icc.2 ⟨?_, ?_⟩⟩,
    map_neg planeCoord c⟩ <;>
    simp only [Complex.neg_re, Complex.neg_im] <;> linarith [hc.1.1, hc.1.2, hc.2.1, hc.2.2]

/-- **The origin is a good start for all large squares around it.** Let `H` be a recurrent
configuration with positive holding times, `Q` the law of the jump chain of the simple random walk
started from `K₀`, and assume the convergence of Theorem 1.16 for the walk `Ŷ` with points `p`.
Assume that almost every Brownian path is a point of joint continuity of the exit point from
`(-1, 2)²` at every start in `[0, 1]²`. Then for every dyadic system `q` and every `δ > 0`, for
all large `k`, the Lévy–Prokhorov distance between the law of the point where `Ŷ` exits `S_k^P`
and the Euclidean harmonic measure of `∂S_k^P` seen from the origin, both scaled by `|S_k|⁻¹`, is
less than `δ`. -/
theorem eventually_levyProkhorovEDist_originWalkExitLaw_lt {H : CellConfig} [Countable H.cells]
    (hrec : H.Recurrent) (hpos : ∀ K, 0 < H.holding K) {K₀ : H.cells}
    {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K₀ Q) (p : H.cells → Plane)
    {target : AnisotropicBrownianTarget}
    (hconv : ConvergesWeaklyInC Q (H.interpolatedWalk p) target)
    (hcont : ∀ w ∈ originOffsets, ExitPointContinuousAt target unitOpenParentBlock (-w))
    (q : DyadicCoord) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℤ in atTop, levyProkhorovEDist
      ((H.walkExitLaw p (originOpenParentBlock q k) Q).map fun x => (dyadicSide q k)⁻¹ • x)
      ((euclideanHarmonicMeasure target (originOpenParentBlock q k) 0).map
        fun x => (dyadicSide q k)⁻¹ • x) < ENNReal.ofReal δ := by
  have hQP := hQ.1
  have hT : Tendsto (fun k : ℤ => levyProkhorovDist
      ((H.walkExitLaw p (originOpenParentBlock q k) Q).map fun x => (dyadicSide q k)⁻¹ • x)
      ((euclideanHarmonicMeasure target (originOpenParentBlock q k) 0).map
        fun x => (dyadicSide q k)⁻¹ • x)) atTop (𝓝 0) := by
    rw [tendsto_iff_seq_tendsto]
    intro ks hks
    have hes : ∀ n, 0 < (dyadicSide q (ks n))⁻¹.toNNReal := fun n =>
      Real.toNNReal_pos.2 (inv_pos.2 (dyadicSide_pos q (ks n)))
    have hes0 : Tendsto (fun n => (dyadicSide q (ks n))⁻¹.toNNReal) atTop (𝓝 0) := by
      have h0 := (continuous_real_toNNReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp ((tendsto_dyadicSide_atTop q).comp hks))
      rw [Real.toNNReal_zero] at h0
      exact h0
    refine (tendsto_levyProkhorovDist_walkExitLaw_of_isCompact hrec hpos hQ p hconv
      isOpen_unitOpenParentBlock isCompact_originOffsets hcont hes hes0
      (fun n => originOffset_mem_originOffsets q (ks n))).congr fun n => ?_
    have hnn : 0 ≤ (dyadicSide q (ks n))⁻¹ := (inv_pos.2 (dyadicSide_pos q (ks n))).le
    simp only [Function.comp_apply, originOpenParentBlock_eq_preimage,
      Real.coe_toNNReal _ hnn]
  filter_upwards [hT.eventually (gt_mem_nhds hδ)] with k hk
  have h1 : IsFiniteMeasure ((H.walkExitLaw p (originOpenParentBlock q k) Q).map
      fun x => (dyadicSide q k)⁻¹ • x) := by
    unfold CellConfig.walkExitLaw
    infer_instance
  have h2 : IsFiniteMeasure ((euclideanHarmonicMeasure target (originOpenParentBlock q k) 0).map
      fun x => (dyadicSide q k)⁻¹ • x) := by
    unfold euclideanHarmonicMeasure
    infer_instance
  exact (ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)).symm.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hδ).2 hk)

end

end ReflectedGMS.GMS
