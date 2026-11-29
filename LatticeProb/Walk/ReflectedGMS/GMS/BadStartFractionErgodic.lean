import LatticeProb.Prob.CellConfigurations.CellConfigDiamSqDegreeSum
import LatticeProb.Prob.CellConfigurations.CellConfigKernelExactCovariance
import LatticeProb.Prob.CellConfigurations.CellConfigKernelReverse
import LatticeProb.Prob.CellConfigurations.CellConfigSquareMeasurable
import LatticeProb.Prob.CellConfigurations.CellConfigSimilarity
import LatticeProb.Prob.CellConfigurations.DyadicOffGrid
import LatticeProb.Walk.ReflectedGMS.GMS.UniformStartBadFraction

/-!
# Few bad starting points in the squares around the origin: the proof

This module proves `BadStartFractionTendsToZero μ` for every finite law `μ` of the configuration
satisfying the mass-transport principle. The printed proof of Lemma 3.14 of Gwynne, Miller and
Sheffield (arXiv:1807.07515, p. 45) uses this almost sure statement without proof; we follow the
written proof supplied for this step ("Uniform starting points for the GMS invariance principle",
section "The good-start event and the almost-sure fraction"):

* for a similarity-covariant test `E(S, H, z)` and `n ∈ ℕ`, let `F_n(H, D, w)` indicate that `E`
  fails at `w` for some square `S` of the dyadic system `D` containing `w` whose cell mass is at
  least `n` (`badScaleIndicator`). This is a measurable, similarity-invariant function; if `E`
  holds eventually along the squares `S_k` around the origin, then `F_n(H, D, 0) = 0` for large
  `n`, since the cell masses of the squares `S_k` are finite and increasing;
* every bad point `z ∈ S_k` (off the grid lines, a Lebesgue null set) has `F_n(H, D, z) = 1` as
  soon as the cell mass of `S_k` is at least `n`, because `S_k` is then a square of `D` containing
  `z`;
* by the ergodic lemma along the squares around the origin (arXiv:1807.07515, Lemma 2.7,
  `ae_ae_tendsto_squareAt_average_condExp`), the averages of `F_n` over `S_k` converge to
  `Y_n = E[F_n(H, D, 0) | 𝓘]`, so the limsup of the bad fraction is at most `Y_n` for every `n`;
* `E[Y_n] = P(F_n(H, D, 0) = 1) → 0`, and Markov's inequality gives `inf_n Y_n = 0` almost surely.

## Main results

* `badStartFractionTendsToZero`: `MassTransport μ → BadStartFractionTendsToZero μ`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LatticeProb.CellConfigCappedSquare

open ReflectedGMS ReflectedGMS.GMS CellMass CappedSquare DyadicOffset

noncomputable section

/-- The triples `(H, D, w)` such that the test `E` fails at `w` for some square of the dyadic
system `D` containing `w` whose cell mass for `H` is at least `n`. -/
def badScaleSet (E : Set ℂ → GMSSpace → ℂ → Prop) (n : ℕ) : Set (GMSSpace × DyadicCoord × ℂ) :=
  {p | ∃ i : ℤ, (n : ℝ≥0∞) ≤ cellMass volume (complexCells p.1.1)
      (squareAt p.2.1.1 p.2.1.2.1 p.2.1.2.2 i p.2.2) ∧
    ¬ E (squareAt p.2.1.1 p.2.1.2.1 p.2.1.2.2 i p.2.2) p.1 p.2.2}

/-- The scale-invariant failure indicator `F_n(H, D, w)` of the written proof. -/
def badScaleIndicator (E : Set ℂ → GMSSpace → ℂ → Prop) (n : ℕ) :
    GMSSpace × DyadicCoord × ℂ → ℝ≥0∞ :=
  (badScaleSet E n).indicator fun _ => 1

/-- The configurations and dyadic systems at which `F_n` fails at the origin. -/
def originBadSet (E : Set ℂ → GMSSpace → ℂ → Prop) (n : ℕ) : Set (GMSSpace × DyadicCoord) :=
  (fun p : GMSSpace × DyadicCoord => (p.1, p.2, (0 : ℂ))) ⁻¹' badScaleSet E n

/-- The limit `Y_n = E[F_n(H, D, 0) | 𝓘]` of the averages of `F_n` over the squares around the
origin. -/
def badScaleLimit (μ : Measure GMSSpace) (E : Set ℂ → GMSSpace → ℂ → Prop) (n : ℕ) :
    GMSSpace × DyadicCoord → ℝ :=
  (μ.prod dyadicLaw)[fun p => (badScaleIndicator E n (p.1, p.2, 0)).toReal |
    cappedSquareTailSigma]

section Measurability

variable {E : Set ℂ → GMSSpace → ℂ → Prop}

theorem measurableSet_badScaleSet
    (hE : MeasurableSet {x : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      E (cornerSquare x.1.1 x.1.2.1 x.1.2.2) x.2.1 x.2.2}) (n : ℕ) :
    MeasurableSet (badScaleSet E n) := by
  have hsq : ∀ i : ℤ, MeasurableSet {p : GMSSpace × DyadicCoord × ℂ |
      E (squareAt p.2.1.1 p.2.1.2.1 p.2.1.2.2 i p.2.2) p.1 p.2.2} := by
    intro i
    have hs : Measurable fun p : GMSSpace × DyadicCoord × ℂ => p.2.1.1 := measurable_snd.fst.fst
    have hw : Measurable fun p : GMSSpace × DyadicCoord × ℂ => p.2.2 := measurable_snd.snd
    have hf : Measurable fun p : GMSSpace × DyadicCoord × ℂ =>
        ((gridFloor p.2.1.1 p.2.1.2.1 i p.2.2.re, gridFloor p.2.1.1 p.2.1.2.2 i p.2.2.im,
          (2 : ℝ) ^ (p.2.1.1 + (i : ℝ))), p.1, p.2.2) :=
      ((measurable_gridFloor i hs measurable_snd.fst.snd.fst
        (Complex.measurable_re.comp hw)).prodMk
        ((measurable_gridFloor i hs measurable_snd.fst.snd.snd
          (Complex.measurable_im.comp hw)).prodMk
          (measurable_const.pow (hs.add_const _)))).prodMk (measurable_fst.prodMk hw)
    exact hE.preimage hf
  have hbad : badScaleSet E n = ⋃ i : ℤ,
      ({p : GMSSpace × DyadicCoord × ℂ | (n : ℝ≥0∞) ≤ cellMass volume (complexCells p.1.1)
          (squareAt p.2.1.1 p.2.1.2.1 p.2.1.2.2 i p.2.2)} ∩
        {p : GMSSpace × DyadicCoord × ℂ |
          E (squareAt p.2.1.1 p.2.1.2.1 p.2.1.2.2 i p.2.2) p.1 p.2.2}ᶜ) := by
    ext p
    simp only [badScaleSet, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
  rw [hbad]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_le measurable_const (measurable_cellMass_squareAt i)).inter (hsq i).compl

theorem measurable_badScaleIndicator
    (hE : MeasurableSet {x : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      E (cornerSquare x.1.1 x.1.2.1 x.1.2.2) x.2.1 x.2.2}) (n : ℕ) :
    Measurable (badScaleIndicator E n) :=
  measurable_const.indicator (measurableSet_badScaleSet hE n)

theorem measurableSet_originBadSet
    (hE : MeasurableSet {x : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      E (cornerSquare x.1.1 x.1.2.1 x.1.2.2) x.2.1 x.2.2}) (n : ℕ) :
    MeasurableSet (originBadSet E n) :=
  (measurableSet_badScaleSet hE n).preimage
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

end Measurability

theorem badScaleIndicator_le_one (E : Set ℂ → GMSSpace → ℂ → Prop) (n : ℕ)
    (p : GMSSpace × DyadicCoord × ℂ) : badScaleIndicator E n p ≤ 1 := by
  by_cases hp : p ∈ badScaleSet E n
  · simp only [badScaleIndicator, indicator_of_mem hp, le_refl]
  · simp only [badScaleIndicator, indicator_of_notMem hp, zero_le]

theorem antitone_originBadSet (E : Set ℂ → GMSSpace → ℂ → Prop) : Antitone (originBadSet E) := by
  intro n m hnm p hp
  obtain ⟨i, hi, hiE⟩ := hp
  exact ⟨i, (by exact_mod_cast hnm : (n : ℝ≥0∞) ≤ m).trans hi, hiE⟩

/-- **Similarity invariance of the failure set**: for a covariant test `E` and compatible offsets,
`F_n` takes the same value at `(H, D, w)` and at the image `(C(H - u), T D, T w)`. -/
theorem mem_badScaleSet_similarity {E : Set ℂ → GMSSpace → ℂ → Prop}
    (hcov : ∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ (S : Set ℂ) (w : ℂ),
        (E ((fun z : ℂ => s • z + similarityOffset s u) '' S) H'
          (s • w + similarityOffset s u) ↔ E S H w))
    (n : ℕ) {s : ℝ} {u : Plane} {hs : 0 < s} {H H' : GMSSpace} (hHH' : IsSimilar s u hs H H')
    (q : DyadicCoord) (h₁ : IsCompatible q.2.1) (h₂ : IsCompatible q.2.2) (w : ℂ) :
    (H', similarityCoord s u q, s • w + similarityOffset s u) ∈ badScaleSet E n ↔
      (H, q, w) ∈ badScaleSet E n := by
  have hH' : H'.1 = H.1.similarity s u hs := hHH'
  have key : ∀ j : ℤ,
      ((n : ℝ≥0∞) ≤ cellMass volume (complexCells H'.1)
          (squareAt (similarityCoord s u q).1 (similarityCoord s u q).2.1
            (similarityCoord s u q).2.2 (j + ⌊q.1 + Real.logb 2 s⌋)
            (s • w + similarityOffset s u)) ∧
        ¬ E (squareAt (similarityCoord s u q).1 (similarityCoord s u q).2.1
            (similarityCoord s u q).2.2 (j + ⌊q.1 + Real.logb 2 s⌋)
            (s • w + similarityOffset s u)) H' (s • w + similarityOffset s u)) ↔
      ((n : ℝ≥0∞) ≤ cellMass volume (complexCells H.1) (squareAt q.1 q.2.1 q.2.2 j w) ∧
        ¬ E (squareAt q.1 q.2.1 q.2.2 j w) H w) := by
    intro j
    rw [squareAt_similarityCoord s u hs q h₁ h₂ j w, hH', cellMass_complexCells_similarity_image,
      hcov s u hs H H' hHH']
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i - ⌊q.1 + Real.logb 2 s⌋, (key _).1 ?_⟩
    rw [sub_add_cancel]
    exact hi
  · rintro ⟨j, hj⟩
    exact ⟨j + ⌊q.1 + Real.logb 2 s⌋, (key j).2 hj⟩

theorem indicator_one_eq_of_iff {α : Type*} {S : Set α} {x y : α} (h : x ∈ S ↔ y ∈ S) :
    S.indicator (fun _ => (1 : ℝ≥0∞)) x = S.indicator (fun _ => (1 : ℝ≥0∞)) y := by
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy, indicator_of_mem (h.2 hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem fun hx => hy (h.1 hx)]

/-- The expectation of `Y_n` is the probability that `F_n` fails at the origin. -/
theorem integral_badScaleLimit {μ : Measure GMSSpace} [IsFiniteMeasure μ]
    {E : Set ℂ → GMSSpace → ℂ → Prop}
    (hE : MeasurableSet {x : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      E (cornerSquare x.1.1 x.1.2.1 x.1.2.2) x.2.1 x.2.2}) (n : ℕ) :
    ∫ p, badScaleLimit μ E n p ∂(μ.prod dyadicLaw) =
      (μ.prod dyadicLaw).real (originBadSet E n) := by
  have : IsProbabilityMeasure (unifIco 1) := isProbabilityMeasure_unifIco one_pos
  have : IsFiniteMeasure ((μ.prod dyadicLaw).trim cappedSquareTailSigma_le) :=
    isFiniteMeasure_trim _
  unfold badScaleLimit
  rw [integral_condExp cappedSquareTailSigma_le,
    ← integral_indicator_one (measurableSet_originBadSet hE n)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : (p.1, p.2, (0 : ℂ)) ∈ badScaleSet E n
  · have hp' : p ∈ originBadSet E n := hp
    simp only [badScaleIndicator, indicator_of_mem hp, indicator_of_mem hp', ENNReal.toReal_one,
      Pi.one_apply]
  · have hp' : p ∉ originBadSet E n := hp
    simp only [badScaleIndicator, indicator_of_notMem hp, indicator_of_notMem hp',
      ENNReal.toReal_zero]

/-- **Few bad starts in the squares around the origin** (the almost sure form of the re-sampling
step in the proof of Lemma 3.14 of arXiv:1807.07515; written proof: "Uniform starting points for
the GMS invariance principle", section "The good-start event and the almost-sure fraction"). Under
the mass-transport principle, for every finite law `μ` of the configuration, every jointly
measurable similarity-covariant test `E(S, H, z)` which almost surely holds at the origin for all
large squares `S_k` around the origin fails at a Lebesgue fraction of the points of `S_k` tending
to `0`, almost surely. -/
theorem badStartFractionTendsToZero {μ : Measure GMSSpace} [IsFiniteMeasure μ]
    (hMT : MassTransport μ) : BadStartFractionTendsToZero μ := by
  intro E hE hcov horigin
  have : IsProbabilityMeasure (unifIco 1) := isProbabilityMeasure_unifIco one_pos
  have hGm : ∀ n, Measurable (badScaleIndicator E n) := measurable_badScaleIndicator hE
  have hGinv : ∀ n : ℕ, ∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ q : DyadicCoord, IsCompatible q.2.1 → IsCompatible q.2.2 →
        ∀ w : ℂ, badScaleIndicator E n (H', similarityCoord s u q, s • w + similarityOffset s u) =
          badScaleIndicator E n (H, q, w) := fun n s u hs H H' hHH' q h₁ h₂ w =>
    indicator_one_eq_of_iff (mem_badScaleSet_similarity hcov n hHH' q h₁ h₂ w)
  have hGfin : ∀ n, ∫⁻ p, badScaleIndicator E n (p.1, p.2, 0) ∂μ.prod dyadicLaw ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top (measure_ne_top (μ.prod dyadicLaw) univ) ?_
    calc ∫⁻ p, badScaleIndicator E n (p.1, p.2, 0) ∂μ.prod dyadicLaw
        ≤ ∫⁻ _, 1 ∂μ.prod dyadicLaw :=
          lintegral_mono fun p => badScaleIndicator_le_one E n _
      _ = (μ.prod dyadicLaw) univ := lintegral_one
  -- the ergodic lemma (arXiv:1807.07515, Lemma 2.7) for every `F_n`
  have hlim : ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ n : ℕ,
      Tendsto (fun j : ℤ => (∫⁻ z, (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
          (squareAt q.1 q.2.1 q.2.2 j 0).indicator (fun _ => (1 : ℝ≥0∞)) z *
            badScaleIndicator E n (H, q, z)).toReal) atTop
        (𝓝 (badScaleLimit μ E n (H, q))) := by
    have h := fun n => ae_ae_tendsto_squareAt_average_condExp hMT (hGm n) (hGinv n) (hGfin n)
    filter_upwards [ae_all_iff.2 h] with H hH
    exact ae_all_iff.2 hH
  -- `F_n` fails at the origin with probability tending to `0`
  have hAm : ∀ n, MeasurableSet (originBadSet E n) := measurableSet_originBadSet hE
  have hnull : (μ.prod dyadicLaw) (⋂ n, originBadSet E n) = 0 := by
    rw [Measure.measure_prod_null (MeasurableSet.iInter hAm)]
    filter_upwards [horigin] with H hH
    show dyadicLaw (Prod.mk H ⁻¹' ⋂ n, originBadSet E n) = 0
    have h0 := ae_iff.1 (hH.and (ae_strictMono_cellMass_squareAt_origin H))
    refine measure_mono_null ?_ h0
    intro q hq
    rintro ⟨hev, hmono⟩
    obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (cellMass_squareAt_ne_top H q i₀)
    have hq' : (H, q) ∈ ⋂ n, originBadSet E n := hq
    have hqn : (H, q) ∈ originBadSet E n := mem_iInter.1 hq' n
    obtain ⟨i, hi, hiE⟩ := hqn
    have hi' : (n : ℝ≥0∞) ≤ cellMass volume (complexCells H.1) (squareAt q.1 q.2.1 q.2.2 i 0) :=
      hi
    rcases le_or_gt i₀ i with h | h
    · exact hiE (hi₀ i h)
    · exact (lt_irrefl _ (hi'.trans_lt ((hmono h).trans hn))).elim
  have htend0 : Tendsto (fun n => (μ.prod dyadicLaw).real (originBadSet E n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ.prod dyadicLaw)
      (fun n => (hAm n).nullMeasurableSet) (antitone_originBadSet E) ⟨0, measure_ne_top _ _⟩
    rw [hnull] at h
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h2
    exact h2
  -- Markov's inequality: almost surely `inf_n Y_n = 0`
  have hsmall : ∀ᵐ p ∂(μ.prod dyadicLaw), ∀ k : ℕ, ∃ n : ℕ,
      badScaleLimit μ E n p < ((k : ℝ) + 1)⁻¹ := by
    rw [ae_all_iff]
    intro k
    have hc : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
    rw [ae_iff]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).1
    have hT : ∀ n : ℕ, ((k : ℝ) + 1)⁻¹ * (μ.prod dyadicLaw).real
        {p | ¬ ∃ n : ℕ, badScaleLimit μ E n p < ((k : ℝ) + 1)⁻¹} ≤
          (μ.prod dyadicLaw).real (originBadSet E n) := by
      intro n
      have hsub : {p | ¬ ∃ n : ℕ, badScaleLimit μ E n p < ((k : ℝ) + 1)⁻¹} ⊆
          {p | ((k : ℝ) + 1)⁻¹ ≤ badScaleLimit μ E n p} :=
        fun p hp => not_lt.1 fun h => hp ⟨n, h⟩
      have hnn : 0 ≤ᵐ[μ.prod dyadicLaw] badScaleLimit μ E n :=
        condExp_nonneg (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      have hmk := mul_meas_ge_le_integral_of_nonneg hnn integrable_condExp ((k : ℝ) + 1)⁻¹
      rw [integral_badScaleLimit hE n] at hmk
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc.le).trans hmk
    have hle := ge_of_tendsto' htend0 hT
    have hx : 0 ≤ (μ.prod dyadicLaw).real
        {p | ¬ ∃ n : ℕ, badScaleLimit μ E n p < ((k : ℝ) + 1)⁻¹} := measureReal_nonneg
    rcases hx.lt_or_eq with hpos | h0
    · exact absurd hle (not_le.2 (mul_pos hc hpos))
    · exact h0.symm
  filter_upwards [hlim, Measure.ae_ae_of_ae_prod hsmall] with H hH hHs
  filter_upwards [hH, hHs, ae_tendsto_cellMass_squareAt_origin_atTop H] with q hq hqs hmass
  have hoff := ae_isOffGrid_volume q.1 q.2.1 q.2.2
  have hSm : ∀ j : ℤ, MeasurableSet (squareAt q.1 q.2.1 q.2.2 j 0) := fun j =>
    measurableSet_squareAt j 0
  have hf : ∀ n : ℕ, Measurable fun z : ℂ => badScaleIndicator E n (H, q, z) := fun n =>
    (hGm n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hane : ∀ (n : ℕ) (j : ℤ), ∫⁻ z, (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
      (squareAt q.1 q.2.1 q.2.2 j 0).indicator (fun _ => (1 : ℝ≥0∞)) z *
        badScaleIndicator E n (H, q, z) ≠ ∞ := by
    intro n j
    rw [lintegral_mul_indicator_one_mul (hSm j) _ (hf n)]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (volume_squareAt_ne_zero q j)) ?_
    refine ne_top_of_le_ne_top (volume_squareAt_ne_top q j) ?_
    calc ∫⁻ z in squareAt q.1 q.2.1 q.2.2 j 0, badScaleIndicator E n (H, q, z)
        ≤ ∫⁻ _ in squareAt q.1 q.2.1 q.2.2 j 0, 1 :=
          lintegral_mono fun z => badScaleIndicator_le_one E n _
      _ = volume (squareAt q.1 q.2.1 q.2.2 j 0) := by
        rw [lintegral_one, Measure.restrict_apply_univ]
  have hbne : ∀ j : ℤ, (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
      volume {z | z ∈ squareAt q.1 q.2.1 q.2.2 j 0 ∧
        ¬ E (squareAt q.1 q.2.1 q.2.2 j 0) H z} ≠ ∞ := by
    intro j
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
          volume {z | z ∈ squareAt q.1 q.2.1 q.2.2 j 0 ∧
            ¬ E (squareAt q.1 q.2.1 q.2.2 j 0) H z}
        ≤ (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ * volume (squareAt q.1 q.2.1 q.2.2 j 0) :=
          mul_le_mul' le_rfl (measure_mono fun z hz => hz.1)
      _ = 1 := ENNReal.inv_mul_cancel (volume_squareAt_ne_zero q j) (volume_squareAt_ne_top q j)
  -- every bad point of `S_j` is a failure point of `F_n` once `S_j` has cell mass at least `n`
  have hbound : ∀ (n : ℕ) (j : ℤ),
      (n : ℝ≥0∞) ≤ cellMass volume (complexCells H.1) (squareAt q.1 q.2.1 q.2.2 j 0) →
      (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
          volume {z | z ∈ squareAt q.1 q.2.1 q.2.2 j 0 ∧
            ¬ E (squareAt q.1 q.2.1 q.2.2 j 0) H z} ≤
        ∫⁻ z, (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
          (squareAt q.1 q.2.1 q.2.2 j 0).indicator (fun _ => (1 : ℝ≥0∞)) z *
            badScaleIndicator E n (H, q, z) := by
    intro n j hn
    rw [lintegral_mul_indicator_one_mul (hSm j) _ (hf n)]
    refine mul_le_mul' le_rfl ?_
    have hB : MeasurableSet {z : ℂ | (H, q, z) ∈ badScaleSet E n} :=
      (measurableSet_badScaleSet hE n).preimage
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hfun : (fun z => badScaleIndicator E n (H, q, z)) =
        {z : ℂ | (H, q, z) ∈ badScaleSet E n}.indicator 1 := by
      funext z
      by_cases hz : (H, q, z) ∈ badScaleSet E n
      · have hz' : z ∈ {z : ℂ | (H, q, z) ∈ badScaleSet E n} := hz
        simp only [badScaleIndicator, indicator_of_mem hz, indicator_of_mem hz', Pi.one_apply]
      · have hz' : z ∉ {z : ℂ | (H, q, z) ∈ badScaleSet E n} := hz
        simp only [badScaleIndicator, indicator_of_notMem hz, indicator_of_notMem hz']
    calc volume {z | z ∈ squareAt q.1 q.2.1 q.2.2 j 0 ∧ ¬ E (squareAt q.1 q.2.1 q.2.2 j 0) H z}
        ≤ volume ({z : ℂ | (H, q, z) ∈ badScaleSet E n} ∩ squareAt q.1 q.2.1 q.2.2 j 0) := by
          apply measure_mono_ae
          filter_upwards [hoff] with z hz hzbad
          obtain ⟨hzS, hzE⟩ := hzbad
          have heq := squareAt_eq_of_mem hz hzS
          have hmem : (H, q, z) ∈ badScaleSet E n := by
            refine ⟨j, ?_, ?_⟩
            · show (n : ℝ≥0∞) ≤ cellMass volume (complexCells H.1)
                (squareAt q.1 q.2.1 q.2.2 j z)
              rw [← heq]
              exact hn
            · show ¬ E (squareAt q.1 q.2.1 q.2.2 j z) H z
              rw [← heq]
              exact hzE
          exact ⟨hmem, hzS⟩
      _ = ∫⁻ z in squareAt q.1 q.2.1 q.2.2 j 0, badScaleIndicator E n (H, q, z) := by
          rw [hfun, lintegral_indicator_one hB, Measure.restrict_apply hB]
  refine (ENNReal.tendsto_toReal_iff hbne ENNReal.zero_ne_top).1 ?_
  rw [ENNReal.toReal_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le ENNReal.toReal_nonneg, fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha
  obtain ⟨n, hn⟩ := hqs k
  have hev1 := (hq n).eventually (gt_mem_nhds hn)
  have hev2 := (tendsto_order.1 hmass).1 (n : ℝ≥0∞) (lt_top_iff_ne_top.2 (ENNReal.natCast_ne_top n))
  filter_upwards [hev1, hev2] with j hj1 hj2
  rw [one_div] at hk
  exact ((ENNReal.toReal_mono (hane n j) (hbound n j hj2.le)).trans_lt hj1).trans hk

end

end LatticeProb.CellConfigCappedSquare
