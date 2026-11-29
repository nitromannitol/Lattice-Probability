import LatticeProb.Walk.ReflectedGMS.GMS.BadStartFractionErgodic
import LatticeProb.Prob.CellConfigurations.CellConfigKernelAverage

/-!
# Diameter-squared degree sums over the squares of a window

Let `H` be a random cell configuration satisfying the mass-transport principle, ergodicity modulo
scaling and the finite expectation hypothesis of Gwynne–Miller–Sheffield (arXiv:1807.07515,
Theorem 1.16), and `S_k` the square of generation `k` of an independent uniform dyadic system
containing the origin. This module proves the bound (1) of the written proof of the uniform-start
step of GMS Theorem 3.10 ("Uniform starting points for the GMS invariance principle", section
"From area fraction to all graph starts"): there is a deterministic `C` such that almost surely,
for every `n`, for all large `k`, every square `Q` of half side `r ∈ [|S_k| / (n + 1), n |S_k|]`
centred in the box of half side `n |S_k|` around the origin, whose meeting cells have diameters at
most `r`, satisfies `Σ_{H ∩ Q ≠ ∅} diam(H)² (π(H) + π*(H)) ≤ C r²`.

Following the written proof, the window is covered by one dyadic ancestor of `S_k` of a fixed
larger size, and the square `Q` (enlarged by the diameters of its cells) by at most four dyadic
descendants of that ancestor, of side comparable to `r` and of depth in a fixed finite range. The
eventual bound for these descendants comes from Lemma 2.8 of arXiv:1807.07515
(`ae_ae_eventually_forall_dyadicAncestors`, `ae_ae_eventually_forall_dyadicDescendants`) applied to
the integral test `∫_S F ≤ c |S|` for the function `F` of (2.4), which holds at the origin squares
by the ergodic lemma (Lemma 2.7), as in the proof of Lemma 2.10.

## Main results

* `integralDiamSqDegreeLe_similarity`, `measurableSet_integralDiamSqDegreeLe`: the integral test is
  covariant under the similarities of the plane and Borel.
* `ae_ae_eventually_ancestors_descendantsGood`: Lemma 2.8 for the descendants of the ancestors.
* `diamSqDegreeSum_le_of_descendantsGood`: the deterministic covering step.
* `exists_ae_ae_eventually_window_diamSqDegreeSum_le`: the bound (1).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LatticeProb.CellConfigCappedSquare

open ReflectedGMS ReflectedGMS.GMS CellMass CappedSquare DyadicOffset

noncomputable section

/-! ### Squares and grid intervals -/

/-- A closed square of positive side determines its lower left corner and its side. -/
theorem eq_of_cornerSquare_eq_cornerSquare_of_pos {a b ℓ a' b' ℓ' : ℝ} (hℓ' : 0 < ℓ')
    (h : cornerSquare a b ℓ = cornerSquare a' b' ℓ') : a = a' ∧ b = b' ∧ ℓ = ℓ' := by
  have key : ∀ z : ℂ, z ∈ cornerSquare a b ℓ ↔ z ∈ cornerSquare a' b' ℓ' := fun z => by rw [h]
  have h3 := (key ⟨a', b'⟩).2 (mem_cornerSquare.2
    ⟨le_rfl, le_add_of_nonneg_right hℓ'.le, le_rfl, le_add_of_nonneg_right hℓ'.le⟩)
  have h4 := (key ⟨a' + ℓ', b' + ℓ'⟩).2 (mem_cornerSquare.2
    ⟨le_add_of_nonneg_right hℓ'.le, le_rfl, le_add_of_nonneg_right hℓ'.le, le_rfl⟩)
  simp only [mem_cornerSquare] at h3 h4
  obtain ⟨h31, -, h33, -⟩ := h3
  obtain ⟨-, h42, -, -⟩ := h4
  have hℓ : 0 ≤ ℓ := by linarith
  have h1 := (key ⟨a, b⟩).1 (mem_cornerSquare.2
    ⟨le_rfl, le_add_of_nonneg_right hℓ, le_rfl, le_add_of_nonneg_right hℓ⟩)
  have h2 := (key ⟨a + ℓ, b + ℓ⟩).1 (mem_cornerSquare.2
    ⟨le_add_of_nonneg_right hℓ, le_rfl, le_add_of_nonneg_right hℓ, le_rfl⟩)
  simp only [mem_cornerSquare] at h1 h2
  obtain ⟨h11, -, h13, -⟩ := h1
  obtain ⟨-, h22, -, -⟩ := h2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem gridFloor_le_self (s : ℝ) (o : ℕ → ℝ) (j : ℤ) (x : ℝ) : gridFloor s o j x ≤ x :=
  latticeFloor_le (Real.rpow_pos_of_pos two_pos _) _ _

theorem lt_gridFloor_add_self (s : ℝ) (o : ℕ → ℝ) (j : ℤ) (x : ℝ) :
    x < gridFloor s o j x + (2 : ℝ) ^ (s + (j : ℝ)) :=
  lt_latticeFloor_add (Real.rpow_pos_of_pos two_pos _) _ _

/-- **Two consecutive grid intervals.** An interval `[x, x + σ]` with `σ ≤ τ`, inside
`[c, c + (N - 1) τ]`, lies in the union of two consecutive intervals `[c + i τ, c + (i + 1) τ]`
and `[c + (i + 1) τ, c + (i + 2) τ]` of the grid of mesh `τ` from `c`, with `i + 1 < N`. -/
theorem exists_grid_intervals_cover {c τ σ x : ℝ} {N : ℕ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hστ : σ ≤ τ) (hcx : c ≤ x) (hxN : x + σ ≤ c + ((N : ℝ) - 1) * τ) :
    ∃ i : ℕ, i + 1 < N ∧ ∀ y : ℝ, x ≤ y → y ≤ x + σ →
      (c + (i : ℝ) * τ ≤ y ∧ y ≤ c + (i : ℝ) * τ + τ) ∨
        (c + ((i + 1 : ℕ) : ℝ) * τ ≤ y ∧ y ≤ c + ((i + 1 : ℕ) : ℝ) * τ + τ) := by
  have h0 : 0 ≤ (x - c) / τ := div_nonneg (by linarith) hτ.le
  have h1 : (⌊(x - c) / τ⌋₊ : ℝ) * τ ≤ x - c := (le_div_iff₀ hτ).1 (Nat.floor_le h0)
  have h2 : x - c < ((⌊(x - c) / τ⌋₊ : ℝ) + 1) * τ :=
    (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one _)
  refine ⟨⌊(x - c) / τ⌋₊, ?_, ?_⟩
  · have h3 : (⌊(x - c) / τ⌋₊ : ℝ) < (N : ℝ) - 1 := by
      by_contra hcon
      rw [not_lt] at hcon
      have : ((N : ℝ) - 1) * τ ≤ (⌊(x - c) / τ⌋₊ : ℝ) * τ :=
        mul_le_mul_of_nonneg_right hcon hτ.le
      linarith
    have h4 : ((⌊(x - c) / τ⌋₊ + 1 : ℕ) : ℝ) < N := by
      push_cast
      linarith
    exact_mod_cast h4
  · intro y hxy hyx
    push_cast
    by_cases hy : y ≤ c + ((⌊(x - c) / τ⌋₊ : ℝ) + 1) * τ
    · left
      constructor <;> linarith
    · right
      rw [not_le] at hy
      constructor <;> linarith

/-- **Four tiles.** A square whose two side intervals each lie in two consecutive grid intervals
lies in the union of the four corresponding grid squares. -/
theorem cornerSquare_subset_four_tiles {c₁ c₂ τ σ x y : ℝ} {i j : ℕ}
    (hx : ∀ t : ℝ, x ≤ t → t ≤ x + σ → (c₁ + (i : ℝ) * τ ≤ t ∧ t ≤ c₁ + (i : ℝ) * τ + τ) ∨
      (c₁ + ((i + 1 : ℕ) : ℝ) * τ ≤ t ∧ t ≤ c₁ + ((i + 1 : ℕ) : ℝ) * τ + τ))
    (hy : ∀ t : ℝ, y ≤ t → t ≤ y + σ → (c₂ + (j : ℝ) * τ ≤ t ∧ t ≤ c₂ + (j : ℝ) * τ + τ) ∨
      (c₂ + ((j + 1 : ℕ) : ℝ) * τ ≤ t ∧ t ≤ c₂ + ((j + 1 : ℕ) : ℝ) * τ + τ)) :
    cornerSquare x y σ ⊆
      (cornerSquare (c₁ + (i : ℝ) * τ) (c₂ + (j : ℝ) * τ) τ ∪
        cornerSquare (c₁ + ((i + 1 : ℕ) : ℝ) * τ) (c₂ + (j : ℝ) * τ) τ) ∪
      (cornerSquare (c₁ + (i : ℝ) * τ) (c₂ + ((j + 1 : ℕ) : ℝ) * τ) τ ∪
        cornerSquare (c₁ + ((i + 1 : ℕ) : ℝ) * τ) (c₂ + ((j + 1 : ℕ) : ℝ) * τ) τ) := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := mem_cornerSquare.1 hz
  rcases hx z.re h1 h2 with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases hy z.im h3 h4 with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · exact Or.inl (Or.inl (mem_cornerSquare.2 ⟨hx1, hx2, hy1, hy2⟩))
  · exact Or.inr (Or.inl (mem_cornerSquare.2 ⟨hx1, hx2, hy1, hy2⟩))
  · exact Or.inl (Or.inr (mem_cornerSquare.2 ⟨hx1, hx2, hy1, hy2⟩))
  · exact Or.inr (Or.inr (mem_cornerSquare.2 ⟨hx1, hx2, hy1, hy2⟩))

/-! ### Change of variables under a similarity -/

/-- The similarity `z ↦ s z + b` of the plane (`s > 0`) as a measurable equivalence. -/
def similarityMeasurableEquiv {s : ℝ} (hs : 0 < s) (b : ℂ) : ℂ ≃ᵐ ℂ :=
  ((Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addRight b)).toMeasurableEquiv

theorem coe_similarityMeasurableEquiv {s : ℝ} (hs : 0 < s) (b : ℂ) :
    ⇑(similarityMeasurableEquiv hs b) = fun z : ℂ => s • z + b := rfl

/-- Lebesgue measure is mapped by `z ↦ s z + b` to `s⁻²` times itself. -/
theorem map_similarityMeasurableEquiv_volume {s : ℝ} (hs : 0 < s) (b : ℂ) :
    Measure.map (similarityMeasurableEquiv hs b) volume =
      ENNReal.ofReal ((s ^ 2)⁻¹) • volume := by
  refine Measure.ext fun T hT => ?_
  rw [Measure.map_apply (similarityMeasurableEquiv hs b).measurable hT, Measure.smul_apply,
    smul_eq_mul, ← lintegral_indicator_one hT,
    ← lintegral_comp_smul_add_complex (measurable_one.indicator hT) hs b,
    ← lintegral_indicator_one ((similarityMeasurableEquiv hs b).measurable hT)]
  rfl

theorem volume_preimage_similarityMeasurableEquiv {s : ℝ} (hs : 0 < s) (b : ℂ) (T : Set ℂ) :
    volume (similarityMeasurableEquiv hs b ⁻¹' T) = ENNReal.ofReal ((s ^ 2)⁻¹) * volume T := by
  rw [← MeasurableEquiv.map_apply, map_similarityMeasurableEquiv_volume hs b, Measure.smul_apply,
    smul_eq_mul]

/-- **Planar change of variables over a set** for the similarity `z ↦ s z + b`. -/
theorem setLIntegral_comp_similarityMeasurableEquiv {s : ℝ} (hs : 0 < s) (b : ℂ) (S : Set ℂ)
    (f : ℂ → ℝ≥0∞) :
    ∫⁻ w in S, f (similarityMeasurableEquiv hs b w) =
      ENNReal.ofReal ((s ^ 2)⁻¹) * ∫⁻ z in similarityMeasurableEquiv hs b '' S, f z := by
  have hmap : Measure.map (similarityMeasurableEquiv hs b) (volume.restrict S) =
      ENNReal.ofReal ((s ^ 2)⁻¹) • volume.restrict (similarityMeasurableEquiv hs b '' S) := by
    rw [← Measure.restrict_smul, ← map_similarityMeasurableEquiv_volume hs b,
      MeasurableEquiv.restrict_map,
      Set.preimage_image_eq S (similarityMeasurableEquiv hs b).injective]
  rw [← lintegral_map_equiv f (similarityMeasurableEquiv hs b), hmap, lintegral_smul_measure,
    smul_eq_mul]

/-! ### The integral test -/

/-- **The integral test of a square** `∫_S F ≤ c |S|` for the function `F` of (2.4) of
arXiv:1807.07515 (`rootedDiamSqDegreeAt`). -/
def IntegralDiamSqDegreeLe (c : ℝ≥0∞) (S : Set ℂ) (H : GMSSpace) : Prop :=
  ∫⁻ z in S, rootedDiamSqDegreeAt H z ≤ c * volume S

/-- **The integral test is covariant under the similarities of the plane.** -/
theorem integralDiamSqDegreeLe_similarity (c : ℝ≥0∞) :
    ∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ S : Set ℂ,
        (IntegralDiamSqDegreeLe c ((fun z : ℂ => s • z + similarityOffset s u) '' S) H' ↔
          IntegralDiamSqDegreeLe c S H) := by
  intro s u hs H H' hsim S
  have hF : ∀ w : ℂ,
      rootedDiamSqDegreeAt H' (similarityMeasurableEquiv hs (similarityOffset s u) w) =
        rootedDiamSqDegreeAt H w := fun w => by
    show rootedCellInf cellPiDensity H' (s • w + similarityOffset s u) +
        rootedCellInf cellPiStarDensity H' (s • w + similarityOffset s u) =
      rootedCellInf cellPiDensity H w + rootedCellInf cellPiStarDensity H w
    rw [rootedCellInf_similarity cellPiDensity_similarity hsim,
      rootedCellInf_similarity cellPiStarDensity_similarity hsim]
  have hI := setLIntegral_comp_similarityMeasurableEquiv hs (similarityOffset s u) S
    (rootedDiamSqDegreeAt H')
  simp only [hF] at hI
  have hV := volume_preimage_similarityMeasurableEquiv hs (similarityOffset s u)
    (similarityMeasurableEquiv hs (similarityOffset s u) '' S)
  rw [Set.preimage_image_eq S (similarityMeasurableEquiv hs (similarityOffset s u)).injective]
    at hV
  rw [coe_similarityMeasurableEquiv] at hI hV
  have h0 : ENNReal.ofReal ((s ^ 2)⁻¹) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  unfold IntegralDiamSqDegreeLe
  rw [hI, hV, mul_left_comm c, ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top]

/-- **The integral test is Borel** in the corner coordinates of the square and the
configuration. -/
theorem measurableSet_integralDiamSqDegreeLe (c : ℝ≥0∞) :
    MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace |
      IntegralDiamSqDegreeLe c (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2} := by
  have hE : MeasurableSet {x : ((ℝ × ℝ × ℝ) × GMSSpace) × ℂ |
      x.2 ∈ cornerSquare x.1.1.1 x.1.1.2.1 x.1.1.2.2} :=
    measurableSet_cornerSquare_graph.preimage (measurable_fst.fst.prodMk measurable_snd)
  have hG : Measurable fun x : ((ℝ × ℝ × ℝ) × GMSSpace) × ℂ =>
      rootedDiamSqDegreeAt x.1.2 x.2 :=
    measurable_rootedDiamSqDegreeAt.comp (measurable_fst.snd.prodMk measurable_snd)
  have hI := measurable_setLIntegral_section hE hG
  have hV : Measurable fun p : (ℝ × ℝ × ℝ) × GMSSpace =>
      volume (cornerSquare p.1.1 p.1.2.1 p.1.2.2) := by
    simp only [volume_cornerSquare]
    exact (ENNReal.measurable_ofReal.comp measurable_fst.snd.snd).mul
      (ENNReal.measurable_ofReal.comp measurable_fst.snd.snd)
  exact measurableSet_le hI (measurable_const.mul hV)

/-- **The integral test holds at the large origin squares** (the ergodic lemma, Lemma 2.7 of
arXiv:1807.07515, for the function `F` of (2.4), as in the proof of Lemma 2.10). -/
theorem exists_ae_ae_eventually_integralDiamSqDegreeLe_squareAt {μ : Measure GMSSpace}
    [IsProbabilityMeasure μ] (hMT : MassTransport μ) (herg : ErgodicModuloScaling μ)
    (hFE : FiniteExpectation μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ᶠ j : ℤ in atTop,
      IntegralDiamSqDegreeLe (ENNReal.ofReal C) (squareAt q.1 q.2.1 q.2.2 j 0) H := by
  have : IsProbabilityMeasure (unifIco 1) := isProbabilityMeasure_unifIco one_pos
  have hm0 : Measurable fun H : GMSSpace => rootedDiamSqDegreeAt H 0 :=
    measurable_rootedDiamSqDegreeAt.comp (measurable_id.prodMk measurable_const)
  have hfin' : ∫⁻ H, rootedDiamSqDegreeAt H 0 ∂μ ≠ ∞ :=
    (lintegral_rootedDiamSqDegreeAt_zero_lt_top hFE).ne
  have hmeas2 : Measurable fun p : GMSSpace × DyadicCoord => rootedDiamSqDegree (p.1, p.2, 0) :=
    measurable_rootedDiamSqDegree.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hfin : ∫⁻ p, rootedDiamSqDegree (p.1, p.2, 0) ∂μ.prod dyadicLaw ≠ ∞ := by
    rw [lintegral_prod _ hmeas2.aemeasurable]
    simpa only [rootedDiamSqDegree, lintegral_const, measure_univ, mul_one] using hfin'
  have hint : Integrable (fun H : GMSSpace => (rootedDiamSqDegreeAt H 0).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hm0.aemeasurable hfin'
  have hcond := Measure.ae_ae_of_ae_prod (condExp_fst_cappedSquareTailSigma herg hint)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = ∫ H, (rootedDiamSqDegreeAt H 0).toReal ∂μ := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by
    rw [hC₀]
    exact integral_nonneg fun H => ENNReal.toReal_nonneg
  refine ⟨C₀ + 1, by linarith, ?_⟩
  filter_upwards [ae_ae_tendsto_squareAt_average_condExp hMT measurable_rootedDiamSqDegree
    rootedDiamSqDegree_similarity hfin, hcond] with H hH hc
  filter_upwards [hH, hc] with q hq hcq
  have hq' : Tendsto (fun j : ℤ => (∫⁻ z, (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
      (squareAt q.1 q.2.1 q.2.2 j 0).indicator (fun _ => (1 : ℝ≥0∞)) z *
        rootedDiamSqDegree (H, q, z)).toReal) atTop
      (𝓝 (∫ H, (rootedDiamSqDegreeAt H 0).toReal ∂μ)) := by
    convert hq using 2
    exact hcq.symm
  have hf : Measurable fun z : ℂ => rootedDiamSqDegree (H, q, z) :=
    measurable_rootedDiamSqDegree.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hne : ∀ j : ℤ, (∫⁻ z, (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
      (squareAt q.1 q.2.1 q.2.2 j 0).indicator (fun _ => (1 : ℝ≥0∞)) z *
        rootedDiamSqDegree (H, q, z)) ≠ ∞ := fun j => by
    rw [lintegral_mul_indicator_one_mul (isCompact_squareAt j 0).isClosed.measurableSet _ hf]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (volume_squareAt_ne_zero q j))
      (setLIntegral_rootedDiamSqDegreeAt_lt_top H (isCompact_squareAt j 0)).ne
  have htend : Tendsto (fun j : ℤ => ∫⁻ z, (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
      (squareAt q.1 q.2.1 q.2.2 j 0).indicator (fun _ => (1 : ℝ≥0∞)) z *
        rootedDiamSqDegree (H, q, z)) atTop
      (𝓝 (ENNReal.ofReal (∫ H, (rootedDiamSqDegreeAt H 0).toReal ∂μ))) :=
    (ENNReal.tendsto_ofReal hq').congr fun j => ENNReal.ofReal_toReal (hne j)
  have hlt : ENNReal.ofReal (∫ H, (rootedDiamSqDegreeAt H 0).toReal ∂μ) <
      ENNReal.ofReal (C₀ + 1) := by
    rw [← hC₀]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  filter_upwards [htend.eventually (gt_mem_nhds hlt)] with j hj
  have hSm : MeasurableSet (squareAt q.1 q.2.1 q.2.2 j 0) :=
    (isCompact_squareAt j 0).isClosed.measurableSet
  have hj' : (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
      ∫⁻ z in squareAt q.1 q.2.1 q.2.2 j 0, rootedDiamSqDegreeAt H z <
        ENNReal.ofReal (C₀ + 1) := by
    rw [lintegral_mul_indicator_one_mul hSm _ hf] at hj
    exact hj
  have hv0 := volume_squareAt_ne_zero q j
  have hvt := volume_squareAt_ne_top q j
  unfold IntegralDiamSqDegreeLe
  calc ∫⁻ z in squareAt q.1 q.2.1 q.2.2 j 0, rootedDiamSqDegreeAt H z
      = volume (squareAt q.1 q.2.1 q.2.2 j 0) * ((volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
          ∫⁻ z in squareAt q.1 q.2.1 q.2.2 j 0, rootedDiamSqDegreeAt H z) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hv0 hvt, one_mul]
    _ ≤ volume (squareAt q.1 q.2.1 q.2.2 j 0) * ENNReal.ofReal (C₀ + 1) :=
        mul_le_mul' le_rfl hj'.le
    _ = ENNReal.ofReal (C₀ + 1) * volume (squareAt q.1 q.2.1 q.2.2 j 0) := mul_comm _ _

/-! ### Descendants of the ancestors (Lemma 2.8) -/

/-- The event that `E` holds at every dyadic descendant of depth at most `M` of the square `S`. -/
def DescendantsGood (E : Set ℂ → GMSSpace → Prop) (M : ℕ) (S : Set ℂ) (H : GMSSpace) : Prop :=
  ∀ a b ℓ : ℝ, 0 < ℓ → S = cornerSquare a b ℓ → ∀ m ≤ M, ∀ T ∈ dyadicDescendants m a b ℓ, E T H

theorem descendantsGood_cornerSquare_iff {E : Set ℂ → GMSSpace → Prop} {M : ℕ} {a b ℓ : ℝ}
    {H : GMSSpace} :
    DescendantsGood E M (cornerSquare a b ℓ) H ↔
      (0 < ℓ → ∀ m : ℕ, m ≤ M → ∀ n₁ n₂ : ℕ, n₁ < 2 ^ m → n₂ < 2 ^ m →
        E (cornerSquare (a + n₁ * (ℓ / 2 ^ m)) (b + n₂ * (ℓ / 2 ^ m)) (ℓ / 2 ^ m)) H) := by
  constructor
  · intro h hℓ m hm n₁ n₂ h₁ h₂
    exact h a b ℓ hℓ rfl m hm _ ⟨n₁, n₂, h₁, h₂, rfl⟩
  · intro h a' b' ℓ' hℓ' hS m hm T hT
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_cornerSquare_eq_cornerSquare_of_pos hℓ' hS
    obtain ⟨n₁, n₂, h₁, h₂, rfl⟩ := hT
    exact h hℓ' m hm n₁ n₂ h₁ h₂

theorem measurableSet_descendantsGood {E : Set ℂ → GMSSpace → Prop} {H : GMSSpace}
    (hE : MeasurableSet {p : ℝ × ℝ × ℝ | E (cornerSquare p.1 p.2.1 p.2.2) H}) (M : ℕ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | DescendantsGood E M (cornerSquare p.1 p.2.1 p.2.2) H} := by
  have heq : {p : ℝ × ℝ × ℝ | DescendantsGood E M (cornerSquare p.1 p.2.1 p.2.2) H} =
      {p : ℝ × ℝ × ℝ | 0 < p.2.2 → ∀ m : ℕ, m ≤ M → ∀ n₁ n₂ : ℕ, n₁ < 2 ^ m → n₂ < 2 ^ m →
        E (cornerSquare (p.1 + n₁ * (p.2.2 / 2 ^ m)) (p.2.1 + n₂ * (p.2.2 / 2 ^ m))
          (p.2.2 / 2 ^ m)) H} :=
    Set.ext fun _ => descendantsGood_cornerSquare_iff
  rw [heq]
  refine measurableSet_setOfPred.2 (Measurable.imp
    (measurableSet_setOfPred.1 (measurableSet_lt measurable_const measurable_snd.snd)) ?_)
  refine Measurable.forall fun m => Measurable.imp measurable_const <|
    Measurable.forall fun n₁ => Measurable.forall fun n₂ =>
      Measurable.imp measurable_const <| Measurable.imp measurable_const <|
        measurableSet_setOfPred.1 ?_
  exact measurableSet_cornerSquare_of (E := fun S => E S H) hE
    (measurable_fst.add (measurable_const.mul (measurable_snd.snd.div_const _)))
    (measurable_snd.fst.add (measurable_const.mul (measurable_snd.snd.div_const _)))
    (measurable_snd.snd.div_const _)

/-- **Descendants of the ancestors of the origin squares** (arXiv:1807.07515, Lemma 2.8, both
halves): for a covariant Borel event `E` of a square and a configuration which holds almost surely
at all large origin squares `S_k`, for every `l` and `M` almost surely, for all large `k`, `E`
holds at every dyadic descendant of depth at most `M` of every dyadic ancestor of `S_k` of depth at
most `l`. -/
theorem ae_ae_eventually_ancestors_descendantsGood {μ : Measure GMSSpace} [IsFiniteMeasure μ]
    (hMT : MassTransport μ) {E : Set ℂ → GMSSpace → Prop}
    (hEm : MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace |
      E (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2})
    (hcov : ∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ S : Set ℂ,
        (E ((fun z : ℂ => s • z + similarityOffset s u) '' S) H' ↔ E S H))
    (hE : ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      E (squareAt q.1 q.2.1 q.2.2 k 0) H) (l M : ℕ) :
    ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ᶠ k : ℤ in atTop, ∀ i ≤ l,
      ∀ S ∈ dyadicAncestors i (gridFloor q.1 q.2.1 k 0) (gridFloor q.1 q.2.2 k 0)
        ((2 : ℝ) ^ (q.1 + k)), DescendantsGood E M S H := by
  have hD : ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      DescendantsGood E M (squareAt q.1 q.2.1 q.2.2 k 0) H := by
    filter_upwards [ae_ae_eventually_forall_dyadicDescendants hMT hEm hcov hE M] with H hH
    filter_upwards [hH] with q hq
    filter_upwards [hq] with k hk
    intro a b ℓ hℓ hS m hm T hT
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_cornerSquare_eq_cornerSquare_of_pos hℓ hS
    exact hk m hm T hT
  exact ae_ae_eventually_forall_dyadicAncestors
    (Eventually.of_forall fun H => measurableSet_descendantsGood
      (hEm.preimage (measurable_id.prodMk measurable_const)) M) hD l

/-! ### The covering step -/

/-- **The covering step.** Let `(a₀, b₀)` be the lower left corner of a square of side `L`
containing the origin, and suppose the integral test `∫_T F ≤ c |T|` holds for every dyadic
descendant `T` of depth at most `l + n` of its ancestor of side `2^{l+1} L` with lower left corner
`(a₀ - 2^l L, b₀ - 2^l L)`, where `22 n + 1 ≤ 2^l`. Then every square `Q` of half side
`r ∈ [L / (n + 1), n L]` centred in the box of half side `n L` around the origin whose meeting
cells have diameters at most `r` satisfies `Σ_{H ∩ Q ≠ ∅} diam(H)² (π(H) + π*(H)) ≤ 1024 c r²`. -/
theorem diamSqDegreeSum_le_of_descendantsGood {H : GMSSpace} {c : ℝ} (hc : 0 ≤ c) {n l : ℕ}
    (hl : 22 * n + 1 ≤ 2 ^ l) {L a₀ b₀ : ℝ} (hL : 0 < L) (ha₀ : a₀ ≤ 0) (ha₀' : 0 < a₀ + L)
    (hb₀ : b₀ ≤ 0) (hb₀' : 0 < b₀ + L)
    (hgood : DescendantsGood (IntegralDiamSqDegreeLe (ENNReal.ofReal c)) (l + n)
      (cornerSquare (a₀ - 2 ^ l * L) (b₀ - 2 ^ l * L) (2 ^ (l + 1) * L)) H)
    {w : ℂ} (hw₁ : |w.re| ≤ n * L) (hw₂ : |w.im| ≤ n * L) {r : ℝ} (hr₁ : L / (n + 1) ≤ r)
    (hr₂ : r ≤ n * L)
    (hmesh : ∀ K : H.1.cells,
      (complexCells H.1 K ∩ cornerSquare (w.re - r) (w.im - r) (2 * r)).Nonempty →
        Metric.diam (K.1 : Set Plane) ≤ r) :
    diamSqDegreeSum H.1 (cornerSquare (w.re - r) (w.im - r) (2 * r)) ≤
      ENNReal.ofReal (1024 * c * r ^ 2) := by
  have hr : 0 < r := lt_of_lt_of_le (div_pos hL (by positivity)) hr₁
  have hlR : (22 * n + 1 : ℝ) ≤ 2 ^ l := by exact_mod_cast hl
  have hLl : (22 * n + 1) * L ≤ 2 ^ l * L := mul_le_mul_of_nonneg_right hlR hL.le
  -- the scale of the tiles
  have hΛ : 0 < 2 ^ (l + 1) * L := by positivity
  have hσ : 0 < 4 * (2 * r) := by positivity
  have hΛσ : 1 ≤ 2 ^ (l + 1) * L / (4 * (2 * r)) := by
    rw [le_div_iff₀ hσ, one_mul, pow_succ (2 : ℝ) l]
    linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hΛσ (by norm_num : (1 : ℝ) < 2)
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hστ : 4 * (2 * r) ≤ 2 ^ (l + 1) * L / 2 ^ m := by
    rw [le_div_iff₀ h2m]
    have := (le_div_iff₀ hσ).1 hm1
    linarith
  have hτσ : 2 ^ (l + 1) * L / 2 ^ m < 2 * (4 * (2 * r)) := by
    rw [div_lt_iff₀ h2m]
    have h := (div_lt_iff₀ hσ).1 hm2
    rw [pow_succ (2 : ℝ) m] at h
    linarith
  have hτ : 0 < 2 ^ (l + 1) * L / 2 ^ m := by positivity
  have hτΛ : (2 : ℝ) ^ m * (2 ^ (l + 1) * L / 2 ^ m) = 2 ^ (l + 1) * L := by field_simp
  -- the depth is at most `l + n`
  have hmM : m ≤ l + n := by
    have h1 := (le_div_iff₀ hσ).1 hm1
    have hr' : L ≤ r * (n + 1) := (div_le_iff₀ (by positivity)).1 hr₁
    have hpow : (n : ℝ) + 1 ≤ 2 ^ n := by
      have h := Nat.lt_two_pow_self (n := n)
      have h' : n + 1 ≤ 2 ^ n := h
      exact_mod_cast h'
    have h2 : (2 : ℝ) ^ m * 8 * r ≤ 2 ^ (l + 1) * 2 ^ n * r := by
      calc (2 : ℝ) ^ m * 8 * r = 2 ^ m * (4 * (2 * r)) := by ring
        _ ≤ 2 ^ (l + 1) * L := h1
        _ ≤ 2 ^ (l + 1) * (r * (n + 1)) := mul_le_mul_of_nonneg_left hr' (by positivity)
        _ ≤ 2 ^ (l + 1) * (r * 2 ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hr.le) (by positivity)
        _ = 2 ^ (l + 1) * 2 ^ n * r := by ring
    have h3 : (2 : ℝ) ^ m * 8 ≤ 2 ^ (l + 1) * 2 ^ n := le_of_mul_le_mul_right h2 hr
    have h4 : (2 : ℝ) ^ m < 2 ^ (l + n + 1) := by
      rw [show l + n + 1 = (l + 1) + n by ring, pow_add]
      linarith
    have h5 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h4
    omega
  -- the two grid intervals in each coordinate
  have hpl : (2 : ℝ) ^ (l + 1) * L = 2 * (2 ^ l * L) := by ring
  obtain ⟨i, hi, hcovx⟩ := exists_grid_intervals_cover (c := a₀ - 2 ^ l * L)
    (x := w.re - r - 2 * r) (N := 2 ^ m) hτ hσ hστ
    (by linarith [neg_abs_le w.re])
    (by push_cast; linarith [le_abs_self w.re])
  obtain ⟨j, hj, hcovy⟩ := exists_grid_intervals_cover (c := b₀ - 2 ^ l * L)
    (x := w.im - r - 2 * r) (N := 2 ^ m) hτ hσ hστ
    (by linarith [neg_abs_le w.im])
    (by push_cast; linarith [le_abs_self w.im])
  have hcover := cornerSquare_subset_four_tiles hcovx hcovy
  -- the integral bound on each tile
  have htile : ∀ T ∈ dyadicDescendants m (a₀ - 2 ^ l * L) (b₀ - 2 ^ l * L) (2 ^ (l + 1) * L),
      ∫⁻ z in T, rootedDiamSqDegreeAt H z ≤ ENNReal.ofReal (256 * c * r ^ 2) := by
    intro T hT
    have hE : IntegralDiamSqDegreeLe (ENNReal.ofReal c) T H := hgood _ _ _ hΛ rfl m hmM T hT
    obtain ⟨n₁, n₂, -, -, rfl⟩ := hT
    unfold IntegralDiamSqDegreeLe at hE
    refine hE.trans ?_
    rw [volume_cornerSquare, ← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : 2 ^ (l + 1) * L / 2 ^ m * (2 ^ (l + 1) * L / 2 ^ m) ≤ 256 * r ^ 2 :=
      calc 2 ^ (l + 1) * L / 2 ^ m * (2 ^ (l + 1) * L / 2 ^ m)
          ≤ 2 * (4 * (2 * r)) * (2 * (4 * (2 * r))) := mul_self_le_mul_self hτ.le hτσ.le
        _ = 256 * r ^ 2 := by ring
    calc c * (2 ^ (l + 1) * L / 2 ^ m * (2 ^ (l + 1) * L / 2 ^ m))
        ≤ c * (256 * r ^ 2) := mul_le_mul_of_nonneg_left hsq hc
      _ = 256 * c * r ^ 2 := by ring
  have hmem : ∀ i' j' : ℕ, i' < 2 ^ m → j' < 2 ^ m →
      cornerSquare (a₀ - 2 ^ l * L + (i' : ℝ) * (2 ^ (l + 1) * L / 2 ^ m))
        (b₀ - 2 ^ l * L + (j' : ℝ) * (2 ^ (l + 1) * L / 2 ^ m)) (2 ^ (l + 1) * L / 2 ^ m) ∈
        dyadicDescendants m (a₀ - 2 ^ l * L) (b₀ - 2 ^ l * L) (2 ^ (l + 1) * L) :=
    fun i' j' hi' hj' => ⟨i', j', hi', hj', rfl⟩
  have hi0 : i < 2 ^ m := by omega
  have hj0 : j < 2 ^ m := by omega
  -- the cells meeting the square lie in the enlarged square
  have hsub : diamSqDegreeSum H.1 (cornerSquare (w.re - r) (w.im - r) (2 * r)) ≤
      innerDiamSqDegreeSum H.1 (cornerSquare (w.re - r - 2 * r) (w.im - r - 2 * r)
        (4 * (2 * r))) := by
    refine ENNReal.tsum_le_tsum fun K => ?_
    by_cases hK : K ∈ {K : H.1.cells |
        (complexCells H.1 K ∩ cornerSquare (w.re - r) (w.im - r) (2 * r)).Nonempty}
    · have hKA : K ∈ {K : H.1.cells | complexCells H.1 K ⊆
          cornerSquare (w.re - r - 2 * r) (w.im - r - 2 * r) (4 * (2 * r))} :=
        complexCells_subset_cornerSquare hK ((hmesh K hK).trans_eq (by ring))
      simp only [Set.indicator_of_mem hK, Set.indicator_of_mem hKA, le_refl]
    · simp only [Set.indicator_of_notMem hK, zero_le]
  have hBm : MeasurableSet (cornerSquare (w.re - r - 2 * r) (w.im - r - 2 * r) (4 * (2 * r))) :=
    (isCompact_cornerSquare _ _ _).isClosed.measurableSet
  have h0 : (0 : ℝ) ≤ 256 * c * r ^ 2 := by positivity
  have h1 : (0 : ℝ) ≤ 256 * c * r ^ 2 + 256 * c * r ^ 2 := by positivity
  calc diamSqDegreeSum H.1 (cornerSquare (w.re - r) (w.im - r) (2 * r))
      ≤ innerDiamSqDegreeSum H.1 (cornerSquare (w.re - r - 2 * r) (w.im - r - 2 * r)
          (4 * (2 * r))) := hsub
    _ ≤ ∫⁻ z in cornerSquare (w.re - r - 2 * r) (w.im - r - 2 * r) (4 * (2 * r)),
          rootedDiamSqDegreeAt H z := innerDiamSqDegreeSum_le_setLIntegral H hBm
    _ ≤ ∫⁻ z in (cornerSquare (a₀ - 2 ^ l * L + (i : ℝ) * (2 ^ (l + 1) * L / 2 ^ m))
            (b₀ - 2 ^ l * L + (j : ℝ) * (2 ^ (l + 1) * L / 2 ^ m)) (2 ^ (l + 1) * L / 2 ^ m) ∪
          cornerSquare (a₀ - 2 ^ l * L + ((i + 1 : ℕ) : ℝ) * (2 ^ (l + 1) * L / 2 ^ m))
            (b₀ - 2 ^ l * L + (j : ℝ) * (2 ^ (l + 1) * L / 2 ^ m)) (2 ^ (l + 1) * L / 2 ^ m)) ∪
          (cornerSquare (a₀ - 2 ^ l * L + (i : ℝ) * (2 ^ (l + 1) * L / 2 ^ m))
            (b₀ - 2 ^ l * L + ((j + 1 : ℕ) : ℝ) * (2 ^ (l + 1) * L / 2 ^ m))
            (2 ^ (l + 1) * L / 2 ^ m) ∪
          cornerSquare (a₀ - 2 ^ l * L + ((i + 1 : ℕ) : ℝ) * (2 ^ (l + 1) * L / 2 ^ m))
            (b₀ - 2 ^ l * L + ((j + 1 : ℕ) : ℝ) * (2 ^ (l + 1) * L / 2 ^ m))
            (2 ^ (l + 1) * L / 2 ^ m)), rootedDiamSqDegreeAt H z :=
        lintegral_mono_set hcover
    _ ≤ (ENNReal.ofReal (256 * c * r ^ 2) + ENNReal.ofReal (256 * c * r ^ 2)) +
          (ENNReal.ofReal (256 * c * r ^ 2) + ENNReal.ofReal (256 * c * r ^ 2)) := by
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
        · exact (lintegral_union_le _ _ _).trans (add_le_add
            (htile _ (hmem i j hi0 hj0)) (htile _ (hmem (i + 1) j hi hj0)))
        · exact (lintegral_union_le _ _ _).trans (add_le_add
            (htile _ (hmem i (j + 1) hi0 hj)) (htile _ (hmem (i + 1) (j + 1) hi hj)))
    _ = ENNReal.ofReal (1024 * c * r ^ 2) := by
        rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add h1 h1]
        congr 1
        ring

/-! ### The bound (1) -/

/-- **Diameter-squared degree sums over the squares of a window** (the bound (1) of the written
proof of the uniform-start step of GMS Theorem 3.10, arXiv:1807.07515): under the mass-transport
principle, ergodicity modulo scaling and the finite expectation hypothesis, there is a
deterministic `C` such that almost surely, for every `n`, for all large `k`, every square `Q` of
half side `r ∈ [|S_k| / (n + 1), n |S_k|]` centred in the box of half side `n |S_k|` around the
origin, whose meeting cells have diameters at most `r`, satisfies
`Σ_{H ∩ Q ≠ ∅} diam(H)² (π(H) + π*(H)) ≤ C r²`. -/
theorem exists_ae_ae_eventually_window_diamSqDegreeSum_le {μ : Measure GMSSpace}
    [IsProbabilityMeasure μ] (hMT : MassTransport μ) (herg : ErgodicModuloScaling μ)
    (hFE : FiniteExpectation μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ n : ℕ, ∀ᶠ k : ℤ in atTop,
      ∀ w : ℂ, |w.re| ≤ n * (2 : ℝ) ^ (q.1 + (k : ℝ)) →
        |w.im| ≤ n * (2 : ℝ) ^ (q.1 + (k : ℝ)) →
      ∀ r : ℝ, (2 : ℝ) ^ (q.1 + (k : ℝ)) / (n + 1) ≤ r → r ≤ n * (2 : ℝ) ^ (q.1 + (k : ℝ)) →
        (∀ K : H.1.cells,
          (complexCells H.1 K ∩ cornerSquare (w.re - r) (w.im - r) (2 * r)).Nonempty →
            Metric.diam (K.1 : Set Plane) ≤ r) →
        diamSqDegreeSum H.1 (cornerSquare (w.re - r) (w.im - r) (2 * r)) ≤
          ENNReal.ofReal (1024 * C * r ^ 2) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_ae_ae_eventually_integralDiamSqDegreeLe_squareAt hMT herg hFE
  refine ⟨C₀, hC₀, ?_⟩
  have key : ∀ n : ℕ, ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      DescendantsGood (IntegralDiamSqDegreeLe (ENNReal.ofReal C₀)) (22 * n + 1 + n)
        (cornerSquare (gridFloor q.1 q.2.1 k 0 - 2 ^ (22 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ)))
          (gridFloor q.1 q.2.2 k 0 - 2 ^ (22 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ)))
          (2 ^ (22 * n + 1 + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ)))) H := fun n => by
    filter_upwards [ae_ae_eventually_ancestors_descendantsGood hMT
      (measurableSet_integralDiamSqDegreeLe _) (integralDiamSqDegreeLe_similarity _) h0
      (22 * n + 1 + 1) (22 * n + 1 + n)] with H hH
    filter_upwards [hH] with q hq
    filter_upwards [hq] with k hk
    have h := hk (22 * n + 1 + 1) le_rfl _ ⟨2 ^ (22 * n + 1), 2 ^ (22 * n + 1),
      pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _),
      pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _), rfl⟩
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  filter_upwards [ae_all_iff.2 key] with H hH
  filter_upwards [ae_all_iff.2 hH] with q hq n
  filter_upwards [hq n] with k hk
  intro w hw₁ hw₂ r hr₁ hr₂ hmesh
  exact diamSqDegreeSum_le_of_descendantsGood hC₀.le (Nat.lt_two_pow_self (n := 22 * n + 1)).le
    (Real.rpow_pos_of_pos two_pos _) (gridFloor_le_self _ _ _ _) (lt_gridFloor_add_self _ _ _ _)
    (gridFloor_le_self _ _ _ _) (lt_gridFloor_add_self _ _ _ _) hk hw₁ hw₂ hr₁ hr₂ hmesh

end

end LatticeProb.CellConfigCappedSquare
