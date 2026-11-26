import LatticeProb.Bonanno.ReflectedGMS.GMS.GoodPathStartOrigin
import LatticeProb.Bonanno.ReflectedGMS.GMS.BadStartFractionErgodic

/-!
# Few bad starting points in the windows around the origin

Let `H` be a random cell configuration satisfying the mass-transport principle and the hypotheses
of Gwynne–Miller–Sheffield (arXiv:1807.07515, Theorem 1.16), and `S_k` the square of generation `k`
of an independent uniform dyadic system containing the origin, of side `L_k = |S_k|`. This module
proves the bad-area part of the window step of the written proof of the uniform-start step of GMS
Theorem 3.10 ("Uniform starting points for the GMS invariance principle", section "From area
fraction to all graph starts": "the total rescaled bad area tends to zero"): almost surely, for every
dyadic system, every `n` and every `θ > 0`, for all large `k`, the area of the points of the box of
half side `n L_k` around the origin which are not good starts for the path law at scale `L_k` is at
most `θ L_k²`.

Following the written proof, the box is covered by one dyadic ancestor of `S_k` of a fixed larger
size `2 ^ m L_k`. The good-start test at depth `m` (`goodPathStartEventAtDepth`: good start at the
scale `|S| / 2 ^ m`) is Borel and covariant and holds at the origin for all large origin squares
(Theorem 1.16), so its bad fraction in `S_k` tends to `0` almost surely
(`badStartFractionTendsToZero`, the section "The good-start event and the almost-sure fraction" of
the written proof), and Lemma 2.8 of arXiv:1807.07515 (`ae_ae_eventually_forall_dyadicAncestors`)
carries the area bound from the squares `S_k` to their ancestors.

## Main results

* `goodPathStartEventAtDepth_similarity`, `measurableSet_goodPathStartEventAtDepth`,
  `ae_ae_eventually_goodPathStartEventAtDepth_origin`: the hypotheses of
  `BadStartFractionTendsToZero` for the depth-`m` test.
* `ae_ae_eventually_badStartAreaLe_squareAt`: the bad area in `S_k` is eventually at most `θ |S_k|²`.
* `ae_ae_eventually_window_badStartArea_le`: the bad area in the windows around the origin.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

noncomputable section

/-! ### The good-start test at depth `m` -/

/-- **The good-start event for the path law at depth `m`** `E_m(S, H, w)`: `S` is a square
`[a, a + ℓ] × [b, b + ℓ]` with `ℓ > 0` and `w` is a good start at tolerance `η` and at the scale
`ℓ / 2 ^ m` of the dyadic descendants of depth `m` of `S`. -/
def goodPathStartEventAtDepth (target : AnisotropicBrownianTarget) (η : ℝ) (m : ℕ) (S : Set ℂ)
    (H : GMSSpace) (w : ℂ) : Prop :=
  ∃ (c : ℂ) (ℓ : ℝ), 0 < ℓ ∧ S = cornerSquare c.re c.im ℓ ∧
    GoodPathStartAt target η (ℓ / 2 ^ m) H (planeCoord w)

theorem goodPathStartEventAtDepth_cornerSquare_iff (target : AnisotropicBrownianTarget)
    (η : ℝ) (m : ℕ) (a b ℓ : ℝ) (H : GMSSpace) (w : ℂ) :
    goodPathStartEventAtDepth target η m (cornerSquare a b ℓ) H w ↔
      0 < ℓ ∧ GoodPathStartAt target η (ℓ / 2 ^ m) H (planeCoord w) := by
  constructor
  · rintro ⟨c, ℓ', hℓ', hS, hG⟩
    have hc : c ∈ cornerSquare a b ℓ := by
      rw [hS]
      exact mem_cornerSquare.2 ⟨le_rfl, by linarith, le_rfl, by linarith⟩
    have hℓ0 : 0 ≤ ℓ := by
      obtain ⟨h1, h2, -, -⟩ := mem_cornerSquare.1 hc
      linarith
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_cornerSquare_eq hℓ0 hℓ'.le hS
    exact ⟨hℓ', hG⟩
  · rintro ⟨hℓ, hG⟩
    refine ⟨(a : ℂ) + b * Complex.I, ℓ, hℓ, ?_, hG⟩
    simp

/-- **Covariance of the depth-`m` good-start event under the similarities of the plane**: the
covariance hypothesis of `LatticeProb.CellConfigCappedSquare.BadStartFractionTendsToZero`. -/
theorem goodPathStartEventAtDepth_similarity (target : AnisotropicBrownianTarget) (η : ℝ)
    (m : ℕ) :
    ∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ (S : Set ℂ) (w : ℂ),
        (goodPathStartEventAtDepth target η m
            ((fun z : ℂ => s • z + similarityOffset s u) '' S) H'
          (s • w + similarityOffset s u) ↔ goodPathStartEventAtDepth target η m S H w) := by
  intro s u hs H H' hsim S w
  obtain ⟨H'1, hH'1⟩ := H'
  have h1 : H'1 = H.1.similarity s u hs := hsim
  subst h1
  have hinv : 0 < s⁻¹ := inv_pos.mpr hs
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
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
    · have hG' := GoodPathStartAt.relabel (H := ⟨H.1.similarity s u hs, hH'1⟩) (H' := H) hinv
        (CellConfig.similarityCellEquiv s u hs).symm
        (CellConfig.coe_symm_relabel hs (CellConfig.similarityCellEquiv s u hs) he)
        (CellConfig.c_symm_relabel (CellConfig.similarityCellEquiv s u hs) hc)
        (div_pos hℓ h2m) hG
      rw [planeCoord_smul_add_similarityOffset, positiveSimilarity_inverse_left s u _ hs,
        ← mul_div_assoc] at hG'
      exact hG'
  · rintro ⟨c, ℓ, hℓ, hS, hG⟩
    refine ⟨s • c + similarityOffset s u, s * ℓ, mul_pos hs hℓ, ?_, ?_⟩
    · rw [hS, image_smul_add_cornerSquare hs]
    · rw [planeCoord_smul_add_similarityOffset, mul_div_assoc]
      exact GoodPathStartAt.relabel (H' := ⟨H.1.similarity s u hs, hH'1⟩) hs
        (CellConfig.similarityCellEquiv s u hs) he hc (div_pos hℓ h2m) hG

/-- **The depth-`m` good-start events are Borel** in the corner coordinates of the square, the
configuration and the starting point. -/
theorem measurableSet_goodPathStartEventAtDepth (target : AnisotropicBrownianTarget) (η : ℝ)
    (m : ℕ) :
    MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      goodPathStartEventAtDepth target η m (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2} := by
  have hg : Measurable fun p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ =>
      ((p.1.2.2 / 2 ^ m, p.2.1, planeCoord p.2.2) : ℝ × GMSSpace × Plane) :=
    ((measurable_snd.comp (measurable_snd.comp measurable_fst)).div_const _).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (planeCoord.continuous.measurable.comp (measurable_snd.comp measurable_snd)))
  have heq : {p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      goodPathStartEventAtDepth target η m (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2} =
      (fun p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ =>
        ((p.1.2.2 / 2 ^ m, p.2.1, planeCoord p.2.2) : ℝ × GMSSpace × Plane)) ⁻¹'
        ({y | 0 < y.1} ∩ {y | GoodPathLabel target η y.1 y.2.1 y.2.2}) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff]
    rw [goodPathStartEventAtDepth_cornerSquare_iff]
    exact and_congr (div_pos_iff_of_pos_right (by positivity)).symm
      (goodPathStartAt_iff_goodPathLabel target η _ _ _)
  rw [heq]
  exact hg ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_goodPathLabel target η))

/-- **The origin is a good start at depth `m` for all large squares around it**: the event at
depth `m` for `S_j` is the event of `goodPathStartEvent` for `S_{j - m}`. -/
theorem ae_ae_eventually_goodPathStartEventAtDepth_origin {μ : Measure GMSSpace}
    (hL : ConnectedAlongLines μ) {target : AnisotropicBrownianTarget}
    (hconv : ∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
      ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target)
    (hrec : ∀ᵐ H ∂μ, H.1.Recurrent) {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ᶠ j : ℤ in atTop,
      goodPathStartEventAtDepth target η m (squareAt q.1 q.2.1 q.2.2 j 0) H 0 := by
  filter_upwards [ae_ae_eventually_goodPathStartEvent_origin hL hconv hrec hη] with H hH
  filter_upwards [hH] with q hq
  have hshift : Tendsto (fun j : ℤ => j - (m : ℤ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b + m, fun a ha => show b ≤ a - (m : ℤ) by omega⟩
  filter_upwards [hshift.eventually hq] with j hj₀
  have hj : goodPathStartEvent target η (squareAt q.1 q.2.1 q.2.2 (j - (m : ℤ)) 0) H 0 := hj₀
  rw [squareAt, goodPathStartEvent_cornerSquare_iff] at hj
  rw [squareAt, goodPathStartEventAtDepth_cornerSquare_iff]
  refine ⟨Real.rpow_pos_of_pos two_pos _, ?_⟩
  have hside : (2 : ℝ) ^ (q.1 + ((j - (m : ℤ) : ℤ) : ℝ)) = (2 : ℝ) ^ (q.1 + (j : ℝ)) / 2 ^ m := by
    rw [Int.cast_sub, Int.cast_natCast, ← add_sub_assoc, Real.rpow_sub two_pos,
      Real.rpow_natCast]
  rw [← hside]
  exact hj.2

/-- **The depth-`m` bad fraction in the squares around the origin tends to `0`** (the written
proof of the uniform-start step of GMS Theorem 3.10, section "The good-start event and the
almost-sure fraction", applied to the depth-`m` test). -/
theorem ae_ae_tendsto_badStartFraction_atDepth {μ : Measure GMSSpace} [IsFiniteMeasure μ]
    (hMT : MassTransport μ) (hL : ConnectedAlongLines μ) {target : AnisotropicBrownianTarget}
    (hconv : ∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
      ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target)
    (hrec : ∀ᵐ H ∂μ, H.1.Recurrent) {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, Tendsto (fun j : ℤ =>
      (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
        volume {z | z ∈ squareAt q.1 q.2.1 q.2.2 j 0 ∧
          ¬ goodPathStartEventAtDepth target η m (squareAt q.1 q.2.1 q.2.2 j 0) H z})
      atTop (𝓝 0) :=
  badStartFractionTendsToZero hMT (goodPathStartEventAtDepth target η m)
    (measurableSet_goodPathStartEventAtDepth target η m)
    (goodPathStartEventAtDepth_similarity target η m)
    (ae_ae_eventually_goodPathStartEventAtDepth_origin hL hconv hrec hη m)

/-! ### The bad-area test of a square -/

/-- **The bad-area test of a square** `S`: the points of `S` which are not good starts at depth
`m` for `S` have area at most `θ |S|²`. -/
def BadStartAreaLe (target : AnisotropicBrownianTarget) (η : ℝ) (m : ℕ) (θ : ℝ≥0∞)
    (S : Set ℂ) (H : GMSSpace) : Prop :=
  volume {z | z ∈ S ∧ ¬ goodPathStartEventAtDepth target η m S H z} ≤ θ * volume S

/-- **The bad-area test is Borel** in the corner coordinates of the square. -/
theorem measurableSet_badStartAreaLe (target : AnisotropicBrownianTarget) (η : ℝ) (m : ℕ)
    (θ : ℝ≥0∞) (H : GMSSpace) :
    MeasurableSet {p : ℝ × ℝ × ℝ |
      BadStartAreaLe target η m θ (cornerSquare p.1 p.2.1 p.2.2) H} := by
  have hf : Measurable fun x : (ℝ × ℝ × ℝ) × ℂ =>
      ((x.1, H, x.2) : (ℝ × ℝ × ℝ) × GMSSpace × ℂ) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hB : MeasurableSet {x : (ℝ × ℝ × ℝ) × ℂ |
      goodPathStartEventAtDepth target η m (cornerSquare x.1.1 x.1.2.1 x.1.2.2) H x.2} :=
    (measurableSet_goodPathStartEventAtDepth target η m).preimage hf
  have hT : MeasurableSet {x : (ℝ × ℝ × ℝ) × ℂ | x.2 ∈ cornerSquare x.1.1 x.1.2.1 x.1.2.2 ∧
      ¬ goodPathStartEventAtDepth target η m (cornerSquare x.1.1 x.1.2.1 x.1.2.2) H x.2} :=
    measurableSet_cornerSquare_graph.inter hB.compl
  have hA : Measurable fun p : ℝ × ℝ × ℝ => volume (Prod.mk p ⁻¹' {x : (ℝ × ℝ × ℝ) × ℂ |
      x.2 ∈ cornerSquare x.1.1 x.1.2.1 x.1.2.2 ∧
        ¬ goodPathStartEventAtDepth target η m (cornerSquare x.1.1 x.1.2.1 x.1.2.2) H x.2}) :=
    measurable_measure_prodMk_left hT
  have hV : Measurable fun p : ℝ × ℝ × ℝ => volume (cornerSquare p.1 p.2.1 p.2.2) := by
    simp only [volume_cornerSquare]
    exact (ENNReal.measurable_ofReal.comp measurable_snd.snd).mul
      (ENNReal.measurable_ofReal.comp measurable_snd.snd)
  exact measurableSet_le hA (measurable_const.mul hV)

theorem le_mul_of_inv_mul_lt_of_ne {a b θ : ℝ≥0∞} (h0 : a ≠ 0) (ht : a ≠ ∞)
    (h : a⁻¹ * b < θ) : b ≤ θ * a :=
  calc b = a * (a⁻¹ * b) := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ a * θ := mul_le_mul' le_rfl h.le
    _ = θ * a := mul_comm _ _

/-- **The bad-area test holds at the large origin squares**, for every `θ > 0`. -/
theorem ae_ae_eventually_badStartAreaLe_squareAt {μ : Measure GMSSpace} [IsFiniteMeasure μ]
    (hMT : MassTransport μ) (hL : ConnectedAlongLines μ) {target : AnisotropicBrownianTarget}
    (hconv : ∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
      ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target)
    (hrec : ∀ᵐ H ∂μ, H.1.Recurrent) {η : ℝ} (hη : 0 < η) (m : ℕ) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ᶠ j : ℤ in atTop,
      BadStartAreaLe target η m θ (squareAt q.1 q.2.1 q.2.2 j 0) H := by
  filter_upwards [ae_ae_tendsto_badStartFraction_atDepth hMT hL hconv hrec hη m] with H hH
  filter_upwards [hH] with q hq
  filter_upwards [hq.eventually (gt_mem_nhds hθ)] with j hj
  unfold BadStartAreaLe
  exact le_mul_of_inv_mul_lt_of_ne (volume_squareAt_ne_zero q j) (volume_squareAt_ne_top q j) hj

/-! ### The windows around the origin -/

/-- **The deterministic covering step**: if the box of half side `n L` around the origin lies in
the square `[a - n L, a - n L + 2 ^ m L] × [b - n L, b - n L + 2 ^ m L]` (`a, b ≤ 0 < a + L, b + L`
and `2 n + 1 ≤ 2 ^ m`), the bad-area test of that square at depth `m` bounds the area of the points
of the box which are not good starts at scale `L`. -/
theorem volume_box_not_goodPathStartAt_le {target : AnisotropicBrownianTarget} {η : ℝ}
    {H : GMSSpace} {n m : ℕ} {a b L θ : ℝ} (hL : 0 < L) (ha : a ≤ 0) (ha' : 0 < a + L)
    (hb : b ≤ 0) (hb' : 0 < b + L) (hm : 2 * (n : ℝ) + 1 ≤ 2 ^ m)
    (h : BadStartAreaLe target η m (ENNReal.ofReal θ)
      (cornerSquare (a - n * L) (b - n * L) (2 ^ m * L)) H) :
    volume {z : ℂ | |z.re| ≤ n * L ∧ |z.im| ≤ n * L ∧
        ¬ GoodPathStartAt target η L H (planeCoord z)} ≤
      ENNReal.ofReal θ * (ENNReal.ofReal (2 ^ m * L) * ENNReal.ofReal (2 ^ m * L)) := by
  have hmL : (2 * (n : ℝ) + 1) * L ≤ 2 ^ m * L := mul_le_mul_of_nonneg_right hm hL.le
  refine (measure_mono fun z hz => ?_).trans (h.trans_eq (by rw [volume_cornerSquare]))
  rw [Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨h1, h2, h3⟩ := hz
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  refine ⟨mem_cornerSquare.2 ⟨by linarith, by linarith, by linarith, by linarith⟩, fun hG => h3 ?_⟩
  have hG' := ((goodPathStartEventAtDepth_cornerSquare_iff target η m _ _ _ H z).1 hG).2
  rwa [mul_div_cancel_left₀ L (by positivity : (2 : ℝ) ^ m ≠ 0)] at hG'

/-- **Few bad starts in the windows around the origin** (the bad-area part of the window step of
the written proof of the uniform-start step of GMS Theorem 3.10, arXiv:1807.07515: "the total
rescaled bad area tends to zero"): under the mass-transport principle, connectedness along lines,
almost sure recurrence and the convergence of Theorem 1.16, for every tolerance `η > 0`, almost
surely, for almost every dyadic system, every `n` and every `θ > 0`, for all large `k`, the points
of the box of half side `n L_k` around the origin which are not good starts for the path law at
scale `L_k = |S_k|` have area at most `θ L_k²`. -/
theorem ae_ae_eventually_window_badStartArea_le {μ : Measure GMSSpace} [IsFiniteMeasure μ]
    (hMT : MassTransport μ) (hL : ConnectedAlongLines μ) {target : AnisotropicBrownianTarget}
    (hconv : ∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
      ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target)
    (hrec : ∀ᵐ H ∂μ, H.1.Recurrent) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ n : ℕ, ∀ θ : ℝ, 0 < θ → ∀ᶠ k : ℤ in atTop,
      volume {z : ℂ | |z.re| ≤ n * (2 : ℝ) ^ (q.1 + (k : ℝ)) ∧
          |z.im| ≤ n * (2 : ℝ) ^ (q.1 + (k : ℝ)) ∧
          ¬ GoodPathStartAt target η ((2 : ℝ) ^ (q.1 + (k : ℝ))) H (planeCoord z)} ≤
        ENNReal.ofReal (θ * ((2 : ℝ) ^ (q.1 + (k : ℝ))) ^ 2) := by
  have key : ∀ n j : ℕ, ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      BadStartAreaLe target η (2 * n + 1)
        (ENNReal.ofReal (1 / ((j : ℝ) + 1) / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1))))
        (cornerSquare (gridFloor q.1 q.2.1 k 0 - n * (2 : ℝ) ^ (q.1 + (k : ℝ)))
          (gridFloor q.1 q.2.2 k 0 - n * (2 : ℝ) ^ (q.1 + (k : ℝ)))
          (2 ^ (2 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ)))) H := fun n j => by
    have hθ : (0 : ℝ≥0∞) <
        ENNReal.ofReal (1 / ((j : ℝ) + 1) / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1))) :=
      ENNReal.ofReal_pos.2 (by positivity)
    have hn : n < 2 ^ (2 * n + 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    filter_upwards [ae_ae_eventually_forall_dyadicAncestors
      (E := BadStartAreaLe target η (2 * n + 1)
        (ENNReal.ofReal (1 / ((j : ℝ) + 1) / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1)))))
      (ae_of_all _ fun H => measurableSet_badStartAreaLe target η _ _ H)
      (ae_ae_eventually_badStartAreaLe_squareAt hMT hL hconv hrec hη (2 * n + 1) hθ)
      (2 * n + 1)] with H hH
    filter_upwards [hH] with q hq
    filter_upwards [hq] with k hk
    exact hk (2 * n + 1) le_rfl _ ⟨n, n, hn, hn, rfl⟩
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (key n)] with H hH
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (hH n)] with q hq n θ hθ
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hθ
  filter_upwards [hq n j] with k hk
  have hLpos : (0 : ℝ) < (2 : ℝ) ^ (q.1 + (k : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have ha : gridFloor q.1 q.2.1 k 0 ≤ 0 := latticeFloor_le hLpos _ _
  have ha' : 0 < gridFloor q.1 q.2.1 k 0 + (2 : ℝ) ^ (q.1 + (k : ℝ)) :=
    lt_latticeFloor_add hLpos _ _
  have hb : gridFloor q.1 q.2.2 k 0 ≤ 0 := latticeFloor_le hLpos _ _
  have hb' : 0 < gridFloor q.1 q.2.2 k 0 + (2 : ℝ) ^ (q.1 + (k : ℝ)) :=
    lt_latticeFloor_add hLpos _ _
  have hm : 2 * (n : ℝ) + 1 ≤ 2 ^ (2 * n + 1) := by
    have h := (Nat.lt_two_pow_self (n := 2 * n + 1)).le
    exact_mod_cast h
  have h2 : (0 : ℝ) < 2 ^ (2 * n + 1) := by positivity
  have hX : 0 ≤ (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ)) := by positivity
  have hθ0 : 0 ≤ 1 / ((j : ℝ) + 1) / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1)) := by
    positivity
  have heq : 1 / ((j : ℝ) + 1) / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1)) *
      ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ)) *
        ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ)))) =
      1 / ((j : ℝ) + 1) * ((2 : ℝ) ^ (q.1 + (k : ℝ))) ^ 2 := by
    field_simp
  calc _ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1) / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1))) *
        (ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ))) *
          ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ)))) :=
        volume_box_not_goodPathStartAt_le hLpos ha ha' hb hb' hm hk
    _ = ENNReal.ofReal (1 / ((j : ℝ) + 1) / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1)) *
        ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ)) *
          ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (q.1 + (k : ℝ))))) := by
        rw [ENNReal.ofReal_mul hθ0, ENNReal.ofReal_mul hX]
    _ ≤ ENNReal.ofReal (θ * ((2 : ℝ) ^ (q.1 + (k : ℝ))) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [heq]
        exact mul_le_mul_of_nonneg_right hj.le (sq_nonneg _)

end

end ReflectedGMS.GMS
