import LatticeProb.Walk.ReflectedGMS.GMS.Lemma314LexMin
import LatticeProb.Walk.ReflectedGMS.GMS.WalkSRWLaw
import LatticeProb.Prob.CellConfigurations.CellConfigCovariantDyadicRelatives

/-!
# Uniform exit laws for the squares of bounded relative depth

The first step of the proof of Theorem 3.10 of Gwynne, Miller and Sheffield (arXiv:1807.07515,
p. 45): "By Lemma 3.14 and two applications of Lemma 2.8, the following holds a.s. Let `D_{k,l}`
be the set of squares which are dyadic descendants of at least one of the four dyadic parents of
`S_k` and which have side length at least `2^{-l} |S_k|`. Then for `S ∈ D_{k,l}`, the maximum over
all `z ∈ S` of the Prokhorov distance between the conditional law of the point where the linearly
interpolated walk `Ŷ^z` exits `S^P` and the Euclidean harmonic measure on `∂S^P` as viewed from `z`
tends to `0` as `k → ∞`."

## Main definitions and results

* `CellConfig.UniformExitAt`: for every cell `K` containing `w` and the simple random walk from
  `K`, interpolated through the lexicographic minima of the cells, the exit law from the parent
  block of a square and the Euclidean harmonic measure of its boundary seen from `w`, both in the
  chart of the square, are at Lévy–Prokhorov distance less than `δ`.
* `uniformExitEvent target δ S H`: `S` is a closed square of positive side and every point of `S`
  satisfies `UniformExitAt`.
* `uniformExitEvent_similarity`: covariance of this event under the similarities of the plane.
* `ae_ae_eventually_uniformExitEvent_origin`: Lemma 3.14 (for the lexicographic minima) in the form
  of this event at the squares `S_k`.
* `ae_ae_eventually_forall_parentDescendants`: Lemma 2.8 applied twice, for the dyadic descendants of
  bounded depth of the four dyadic parents of `S_k`.
* `ae_ae_eventually_uniformExitEvent_parentDescendants`: the first step of the proof of Theorem 3.10.

The joint measurability of `uniformExitEvent` in the square and the configuration, which the
descendant half of Lemma 2.8 requires and which the printed proof does not discuss, is a hypothesis.
-/

open MeasureTheory Set Filter Topology
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

noncomputable section

namespace CellConfig

/-- **Uniform exit law at a starting point** (proof of Theorem 3.10 of arXiv:1807.07515, p. 45), in
the chart `unitChart ℓ c` of the square with lower left corner `c` and side `ℓ`: for every cell `K`
containing `w` and every law `Q` of the simple random walk started from `K`, interpolated through
the lexicographic minima of the cells, the law of the point where the walk leaves the parent block
`S^P` and the Euclidean harmonic measure of `∂S^P` seen from `w`, both in the chart, are at
Lévy–Prokhorov distance less than `δ`. -/
def UniformExitAt (H : CellConfig) (target : AnisotropicBrownianTarget) (δ ℓ : ℝ)
    (c w : Plane) : Prop :=
  ∀ K : H.cells, w ∈ ((K : Cell) : Set Plane) → ∀ Q : Measure (ℕ → H.cells), H.IsSRWLaw K Q →
    levyProkhorovEDist
        ((H.walkExitLaw (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
          (unitChart ℓ c ⁻¹' unitOpenParentBlock) Q).map (unitChart ℓ c))
        ((euclideanHarmonicMeasure target (unitChart ℓ c ⁻¹' unitOpenParentBlock) w).map
          (unitChart ℓ c)) < ENNReal.ofReal δ

/-- **Uniform exit laws are carried by relabellings by positive similarities**: if every cell of
`H` is mapped by `T z = s (z - u)` to its label in `H'` and the conductances are unchanged, then
`T w` satisfies `UniformExitAt` for the image square whenever `w` does. -/
theorem UniformExitAt.relabel {H H' : CellConfig} [Countable H.cells] {s : ℝ} (hs : 0 < s)
    (u : Plane) (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') {target : AnisotropicBrownianTarget}
    {δ ℓ : ℝ} {c w : Plane} (h : H.UniformExitAt target δ ℓ c w) :
    H'.UniformExitAt target δ (s * ℓ) (positiveSimilarity s u c) (positiveSimilarity s u w) := by
  intro K' hK' Q' hQ'
  have : Countable H'.cells := e.symm.injective.countable
  have hT : Continuous (positiveSimilarity s u) :=
    (positiveSimilarityHomeomorph s u hs).continuous
  have hN' := continuous_unitChart (s * ℓ) (positiveSimilarity s u c)
  have hU : IsOpen (unitChart ℓ c ⁻¹' unitOpenParentBlock) :=
    isOpen_unitOpenParentBlock.preimage (continuous_unitChart ℓ c)
  have hcomp : unitChart (s * ℓ) (positiveSimilarity s u c) ∘ positiveSimilarity s u =
      unitChart ℓ c :=
    funext (unitChart_positiveSimilarity hs u ℓ c)
  have hKe : e (e.symm K') = K' := e.apply_symm_apply K'
  have hwK : w ∈ ((e.symm K' : Cell) : Set Plane) := by
    have h1 := he (e.symm K')
    rw [hKe] at h1
    rw [h1] at hK'
    exact (positiveSimilarityHomeomorph s u hs).injective.mem_set_image.1 hK'
  have hQ : H.IsSRWLaw (e.symm K') (Q'.map fun ω n => e.symm (ω n)) :=
    isSRWLaw_relabel e.symm (c_symm_relabel e hc) hQ'
  have hQe : (Q'.map fun ω n => e.symm (ω n)).map (fun ω n => e (ω n)) = Q' := by
    have h2 := isSRWLaw_relabel e hc hQ
    rw [hKe] at h2
    exact h2.unique hQ'
  have h1 := h (e.symm K') hwK _ hQ
  rw [← hQe, ← image_preimage_unitChart hs u ℓ c unitOpenParentBlock,
    walkExitLaw_relabel hs u e (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell))
      (fun K' : H'.cells => InvarianceAssembly.lexMin (K' : Cell)) (lexMin_relabel hs e he) hU _,
    euclideanHarmonicMeasure_positiveSimilarity target hU hs u w,
    Measure.map_map hN'.measurable hT.measurable, Measure.map_map hN'.measurable hT.measurable,
    hcomp]
  exact h1

end CellConfig

/-- **The uniform exit event** `E_δ(S, H)` of the proof of Theorem 3.10 of arXiv:1807.07515: `S` is
a square `[a, a + ℓ] × [b, b + ℓ]` with `ℓ > 0` and every point of `S` satisfies
`CellConfig.UniformExitAt` with accuracy `δ`, in the chart of `S`. -/
def uniformExitEvent (target : AnisotropicBrownianTarget) (δ : ℝ) (S : Set ℂ) (H : GMSSpace) :
    Prop :=
  ∃ (c : ℂ) (ℓ : ℝ), 0 < ℓ ∧ S = cornerSquare c.re c.im ℓ ∧
    ∀ w ∈ S, H.1.UniformExitAt target δ ℓ (planeCoord c) (planeCoord w)

/-- The uniform exit event is monotone in the accuracy. -/
theorem uniformExitEvent.mono {target : AnisotropicBrownianTarget} {δ δ' : ℝ} {S : Set ℂ}
    {H : GMSSpace} (h : uniformExitEvent target δ S H) (hδ : δ ≤ δ') :
    uniformExitEvent target δ' S H := by
  obtain ⟨c, ℓ, hℓ, hS, hG⟩ := h
  exact ⟨c, ℓ, hℓ, hS, fun w hw K hK Q hQ =>
    (hG w hw K hK Q hQ).trans_le (ENNReal.ofReal_le_ofReal hδ)⟩

/-- **Covariance of the uniform exit event under the similarities of the plane**: the covariance
hypothesis of the descendant half of Lemma 2.8 holds for `uniformExitEvent target δ`. -/
theorem uniformExitEvent_similarity (target : AnisotropicBrownianTarget) (δ : ℝ) :
    ∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ S : Set ℂ,
        (uniformExitEvent target δ ((fun z : ℂ => s • z + similarityOffset s u) '' S) H' ↔
          uniformExitEvent target δ S H) := by
  intro s u hs H H' hsim S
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
    · intro w hw
      have hG' := CellConfig.UniformExitAt.relabel hinv (-s • u)
        (CellConfig.similarityCellEquiv s u hs).symm
        (CellConfig.coe_symm_relabel hs (CellConfig.similarityCellEquiv s u hs) he)
        (CellConfig.c_symm_relabel (CellConfig.similarityCellEquiv s u hs) hc)
        (hG (s • w + similarityOffset s u) (mem_image_of_mem _ hw))
      rw [planeCoord_smul_add_similarityOffset, positiveSimilarity_inverse_left s u _ hs] at hG'
      rwa [planeCoord_smul_add_similarityOffset]
  · rintro ⟨c, ℓ, hℓ, hS, hG⟩
    refine ⟨s • c + similarityOffset s u, s * ℓ, mul_pos hs hℓ, ?_, ?_⟩
    · rw [hS, image_smul_add_cornerSquare hs]
    · intro w' hw'
      obtain ⟨w, hw, hww'⟩ := hw'
      have hpw : planeCoord w' = positiveSimilarity s u (planeCoord w) := by
        rw [← hww', planeCoord_smul_add_similarityOffset]
      rw [hpw, planeCoord_smul_add_similarityOffset]
      exact CellConfig.UniformExitAt.relabel hs u (CellConfig.similarityCellEquiv s u hs) he hc
        (hG w hw)

/-- **Lemma 3.14 as a uniform exit event at the squares around the origin**: under the hypotheses
of `lemma3_14_lexMin`, almost surely, for almost every dyadic system and every `δ > 0`, for all
large `k`, the square `S_k` satisfies `uniformExitEvent target δ`. -/
theorem ae_ae_eventually_uniformExitEvent_origin {μ : Measure GMSSpace} [IsProbabilityMeasure μ]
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
      uniformExitEvent target δ (squareAt q.1 q.2.1 q.2.2 k 0) H := by
  filter_upwards [lemma3_14_lexMin hMT hFE hL hconv hrec hleave hcont hbad hmeas horigin]
    with H hH
  filter_upwards [hH] with q hq δ hδ
  filter_upwards [hq δ hδ] with k hk
  refine ⟨⟨gridFloor q.1 q.2.1 k 0, gridFloor q.1 q.2.2 k 0⟩, dyadicSide q k,
    Real.rpow_pos_of_pos two_pos _, rfl, ?_⟩
  intro w hw K hK Q hQ
  rw [preimage_unitChart_originSquare, levyProkhorovEDist_map_unitChart_originSquare]
  exact hk (planeCoord w) (mem_image_of_mem _ hw) K hK Q hQ

/-! ### Two applications of Lemma 2.8 -/

/-- A closed square of positive side determines the lower left corner and the side of every
square description `cornerSquare a b ℓ` of it. -/
theorem eq_of_cornerSquare_eq_of_pos {a b ℓ a' b' ℓ' : ℝ} (hℓ' : 0 < ℓ')
    (h : cornerSquare a b ℓ = cornerSquare a' b' ℓ') : a = a' ∧ b = b' ∧ ℓ = ℓ' := by
  rcases le_or_gt 0 ℓ with hℓ | hℓ
  · exact eq_of_cornerSquare_eq hℓ hℓ'.le h
  · exfalso
    have hmem : (⟨a', b'⟩ : ℂ) ∈ cornerSquare a b ℓ := by
      rw [h]
      exact mem_cornerSquare.2
        ⟨le_rfl, le_add_of_nonneg_right hℓ'.le, le_rfl, le_add_of_nonneg_right hℓ'.le⟩
    rw [mem_cornerSquare] at hmem
    linarith [hmem.1, hmem.2.1]

/-- The event that every dyadic descendant of depth at most `L` of the square `S` satisfies `E`. -/
def descendantsEvent (E : Set ℂ → GMSSpace → Prop) (L : ℕ) (S : Set ℂ) (H : GMSSpace) : Prop :=
  ∀ a b ℓ : ℝ, 0 < ℓ → S = cornerSquare a b ℓ →
    ∀ i ≤ L, ∀ S' ∈ dyadicDescendants i a b ℓ, E S' H

/-- If `E(·, H)` is measurable in the parameters of a square, so is `descendantsEvent E L (·, H)`. -/
theorem measurableSet_descendantsEvent {E : Set ℂ → GMSSpace → Prop} {H : GMSSpace}
    (hE : MeasurableSet {p : ℝ × ℝ × ℝ | E (cornerSquare p.1 p.2.1 p.2.2) H}) (L : ℕ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | descendantsEvent E L (cornerSquare p.1 p.2.1 p.2.2) H} := by
  have heq : {p : ℝ × ℝ × ℝ | descendantsEvent E L (cornerSquare p.1 p.2.1 p.2.2) H} =
      {p : ℝ × ℝ × ℝ | 0 < p.2.2}ᶜ ∪ {p : ℝ × ℝ × ℝ | ∀ i, i ≤ L → ∀ n₁ : ℕ, n₁ < 2 ^ i →
        ∀ n₂ : ℕ, n₂ < 2 ^ i → E (cornerSquare (p.1 + n₁ * (p.2.2 / 2 ^ i))
          (p.2.1 + n₂ * (p.2.2 / 2 ^ i)) (p.2.2 / 2 ^ i)) H} := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    constructor
    · intro h
      by_cases hp : 0 < p.2.2
      · exact Or.inr fun i hi n₁ hn₁ n₂ hn₂ =>
          h p.1 p.2.1 p.2.2 hp rfl i hi _ ⟨n₁, n₂, hn₁, hn₂, rfl⟩
      · exact Or.inl hp
    · rintro (hp | h) a b ℓ hℓ hS i hi S' ⟨n₁, n₂, hn₁, hn₂, hS'⟩
      · obtain ⟨-, -, rfl⟩ := eq_of_cornerSquare_eq_of_pos hℓ hS
        exact absurd hℓ hp
      · obtain ⟨rfl, rfl, rfl⟩ := eq_of_cornerSquare_eq_of_pos hℓ hS
        rw [hS']
        exact h i hi n₁ hn₁ n₂ hn₂
  rw [heq]
  refine (measurableSet_lt measurable_const measurable_snd.snd).compl.union ?_
  refine measurableSet_setOf_forall_countable fun i => measurableSet_setOf_imp ?_
  refine measurableSet_setOf_forall_countable fun n₁ => measurableSet_setOf_imp ?_
  refine measurableSet_setOf_forall_countable fun n₂ => measurableSet_setOf_imp ?_
  exact measurableSet_cornerSquare_of (E := fun S => E S H) hE
    (a := fun p : ℝ × ℝ × ℝ => p.1 + n₁ * (p.2.2 / 2 ^ i))
    (b := fun p : ℝ × ℝ × ℝ => p.2.1 + n₂ * (p.2.2 / 2 ^ i))
    (ℓ := fun p : ℝ × ℝ × ℝ => p.2.2 / 2 ^ i) (by fun_prop) (by fun_prop) (by fun_prop)

/-- **Lemma 2.8 of arXiv:1807.07515, applied twice**: for an event `E(S, H)` of a square and a
configuration which is jointly measurable in the parameters of the square and the configuration,
covariant under the similarities of the plane, and almost surely holds at the squares `S_k` for
all large `k`: for every `L`, almost surely, for almost every dyadic system, for all large `k`, `E`
holds at every dyadic descendant of depth at most `L` of each of the four dyadic parents of `S_k`
(the square of side `2 |S_k|` with lower left corner `(a - n₁ |S_k|, b - n₂ |S_k|)`, `n₁, n₂ < 2`,
when `S_k` has lower left corner `(a, b)`). -/
theorem ae_ae_eventually_forall_parentDescendants {μ : Measure GMSSpace} [IsFiniteMeasure μ]
    (hMT : MassTransport μ) {E : Set ℂ → GMSSpace → Prop}
    (hEm : MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace |
      E (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2})
    (hcov : ∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ S : Set ℂ,
        (E ((fun z : ℂ => s • z + similarityOffset s u) '' S) H' ↔ E S H))
    (hE : ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      E (squareAt q.1 q.2.1 q.2.2 k 0) H) (L : ℕ) :
    ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      ∀ n₁ n₂ : ℕ, n₁ < 2 → n₂ < 2 → ∀ i ≤ L, ∀ S ∈ dyadicDescendants i
        (gridFloor q.1 q.2.1 k 0 - n₁ * (2 : ℝ) ^ (q.1 + (k : ℝ)))
        (gridFloor q.1 q.2.2 k 0 - n₂ * (2 : ℝ) ^ (q.1 + (k : ℝ)))
        (2 * (2 : ℝ) ^ (q.1 + (k : ℝ))), E S H := by
  have hE' : ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      descendantsEvent E L (squareAt q.1 q.2.1 q.2.2 k 0) H := by
    filter_upwards [ae_ae_eventually_forall_dyadicDescendants hMT hEm hcov hE L] with H hH
    filter_upwards [hH] with q hq
    filter_upwards [hq] with k hk
    intro a b ℓ hℓ hS i hi S' hS'
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_cornerSquare_eq_of_pos hℓ hS
    exact hk i hi S' hS'
  have hsec : ∀ᵐ H ∂μ, MeasurableSet
      {p : ℝ × ℝ × ℝ | descendantsEvent E L (cornerSquare p.1 p.2.1 p.2.2) H} :=
    Filter.Eventually.of_forall fun H =>
      measurableSet_descendantsEvent (hEm.preimage (measurable_id.prodMk measurable_const)) L
  filter_upwards [ae_ae_eventually_forall_dyadicAncestors hsec hE' 1] with H hH
  filter_upwards [hH] with q hq
  filter_upwards [hq] with k hk
  intro n₁ n₂ hn₁ hn₂ i hi S hS
  have hP := hk 1 le_rfl _ ⟨n₁, n₂, by simpa using hn₁, by simpa using hn₂, rfl⟩
  rw [pow_one] at hP
  exact hP _ _ _ (by positivity) rfl i hi S hS

/-- **The first step of the proof of Theorem 3.10 of arXiv:1807.07515** (p. 45: "By Lemma 3.14 and
two applications of Lemma 2.8"). Under the hypotheses of `lemma3_14_lexMin` and the joint
measurability of the uniform exit events (`hmeasE`): almost surely, for almost every dyadic system,
for every `L` and every `δ > 0`, for all large `k`, every dyadic descendant `S` of depth at most `L`
of each of the four dyadic parents of `S_k` satisfies `uniformExitEvent target δ`: for every
`z ∈ S`, every cell `K` containing `z` and the simple random walk from `K`, the exit law of `Ŷ`
from `S^P` and the Euclidean harmonic measure of `∂S^P` seen from `z`, in the chart of `S`, are at
Lévy–Prokhorov distance less than `δ`. -/
theorem ae_ae_eventually_uniformExitEvent_parentDescendants {μ : Measure GMSSpace}
    [IsProbabilityMeasure μ]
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
    (horigin : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ OriginDisconnection μ δ η)
    (hmeasE : ∀ δ : ℝ, MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace |
      uniformExitEvent target δ (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2}) :
    ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ L : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℤ in atTop,
      ∀ n₁ n₂ : ℕ, n₁ < 2 → n₂ < 2 → ∀ i ≤ L, ∀ S ∈ dyadicDescendants i
        (gridFloor q.1 q.2.1 k 0 - n₁ * (2 : ℝ) ^ (q.1 + (k : ℝ)))
        (gridFloor q.1 q.2.2 k 0 - n₂ * (2 : ℝ) ^ (q.1 + (k : ℝ)))
        (2 * (2 : ℝ) ^ (q.1 + (k : ℝ))), uniformExitEvent target δ S H := by
  have hO := ae_ae_eventually_uniformExitEvent_origin hMT hFE hL hconv hrec hleave hcont hbad
    hmeas horigin
  have hn : ∀ L n : ℕ, ∀ᵐ H ∂μ, ∀ᵐ q : DyadicCoord ∂dyadicLaw, ∀ᶠ k : ℤ in atTop,
      ∀ n₁ n₂ : ℕ, n₁ < 2 → n₂ < 2 → ∀ i ≤ L, ∀ S ∈ dyadicDescendants i
        (gridFloor q.1 q.2.1 k 0 - n₁ * (2 : ℝ) ^ (q.1 + (k : ℝ)))
        (gridFloor q.1 q.2.2 k 0 - n₂ * (2 : ℝ) ^ (q.1 + (k : ℝ)))
        (2 * (2 : ℝ) ^ (q.1 + (k : ℝ))),
          uniformExitEvent target (1 / ((n : ℝ) + 1)) S H := by
    intro L n
    refine ae_ae_eventually_forall_parentDescendants hMT (hmeasE _)
      (uniformExitEvent_similarity target _) ?_ L
    filter_upwards [hO] with H hH
    filter_upwards [hH] with q hq
    exact hq _ (Nat.one_div_pos_of_nat (n := n))
  filter_upwards [ae_all_iff.2 fun L => ae_all_iff.2 (hn L)] with H hH
  filter_upwards [ae_all_iff.2 fun L => ae_all_iff.2 (hH L)] with q hq L δ hδ
  obtain ⟨n, hnδ⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hq L n] with k hk n₁ n₂ hn₁ hn₂ i hi S hS
  exact (hk n₁ n₂ hn₁ hn₂ i hi S hS).mono hnδ.le

end

end ReflectedGMS.GMS
