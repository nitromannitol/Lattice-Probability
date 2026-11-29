import LatticeProb.Walk.ReflectedGMS.GMS.CenteredLabelPath
import LatticeProb.Prob.MarkovAndConditionalLaws.PathSpaceDUnif
import LatticeProb.Topology.PolishContinuousMap

/-!
# Good starting cells for the path law of the GMS walk

For a cell `H` of a configuration and a scale `R > 0`, let `D_R(H)` be the Lévy–Prokhorov distance,
on the space of continuous paths with the local uniform metric `dUnif`, between the quenched law of
the centred rescaled walk `t ↦ (X^H_{R² t} - p(H)) / R` of Gwynne–Miller–Sheffield
(arXiv:1807.07515, Theorem 1.16), started from `H` and interpolated through the lexicographic
minima `p` of the cells, and the law of Brownian motion from `0` with the covariance of the target.
A cell is good at tolerance `η` if `D_R(H) < η`. This module follows the written proof of the
uniform-start step of GMS Theorem 3.10 ("Uniform starting points for the GMS invariance
principle", section "The good-start event and the almost-sure fraction"): "Thus `D_R(H_z)` is
jointly Borel and invariant under simultaneous translation and positive dilation, with `R` dilated
as well."

* `GoodPathStartAt target η ℓ H w`: some cell containing `w` is good at tolerance `η` and scale `ℓ`;
* `GoodPathStartAt.relabel`: good starts are carried by conductance-preserving relabellings of the
  cells by positive similarities, the scale being dilated as well;
* `goodPathStartEvent`: the event `E(S, H, w)` on squares `S = [a, a + ℓ] × [b, b + ℓ]`,
  configurations and points of `ℂ`, at the scale `ℓ = |S|`;
* `goodPathStartEvent_similarity`: its covariance, in the form of the hypothesis of
  `LatticeProb.CellConfigCappedSquare.BadStartFractionTendsToZero`;
* `measurableSet_goodPathStartEvent`: it is Borel in the corner coordinates, the configuration and
  the point (the labelled form `GoodPathLabel` reads the walk off the labels of the cells).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset
open LatticeProb.CellConfigLabelTransition (pathKernel cellLabel)

attribute [local instance] LatticeProb.dUnifMetricSpace

noncomputable section

/-! ### Measurability of the centred path of the labelled walk -/

theorem measurable_centeredLabelPath_apply (ε : ℝ≥0) (H : GMSSpace) :
    Measurable (centeredLabelPath ε H) := by
  have hf : Measurable fun ω : ℕ → ℕ => ((ε, H, ω) : ℝ≥0 × (GMSSpace × (ℕ → ℕ))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h := measurable_centeredLabelPath.comp hf
  simp only [Function.comp_def] at h
  exact h

theorem measurable_centeredLabelPath_cellLabel (H : GMSSpace) (ε : ℝ≥0) :
    Measurable fun ω : ℕ → H.1.cells => centeredLabelPath ε H (fun j => cellLabel H (ω j)) := by
  have : Countable H.1.cells :=
    LatticeProb.CellConfigWalk.countable_cells_of_locallyFinite H.2.locallyFinite
  have hf : Measurable fun ω : ℕ → H.1.cells =>
      ((ε, H, fun j => cellLabel H (ω j)) : ℝ≥0 × (GMSSpace × (ℕ → ℕ))) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_cellLabel_path H))
  have h := measurable_centeredLabelPath.comp hf
  simp only [Function.comp_def] at h
  exact h

/-- The law of the centred path of the walk from a cell is the image of the labelled path kernel at
the label of the cell. -/
theorem walkLaw_map_centeredLabelPath (H : GMSSpace) [Countable H.1.cells] (K : H.1.cells)
    (ε : ℝ≥0) :
    (LatticeProb.CellConfigSRW.walkLaw H.1 H.2 K).map
        (fun ω => centeredLabelPath ε H (fun j => cellLabel H (ω j))) =
      (pathKernel (H, CellConfig.label H.2 K)).map (centeredLabelPath ε H) := by
  have hmm := Measure.map_map (μ := LatticeProb.CellConfigSRW.walkLaw H.1 H.2 K)
    (measurable_centeredLabelPath_apply ε H) (measurable_cellLabel_path H)
  rw [walkLaw_map_cellLabel H K] at hmm
  exact hmm.symm

/-! ### Good starting cells and their covariance -/

/-- **Good start for the path law** at tolerance `η` and scale `ℓ`: the point `w` lies in a cell `K`
such that, for the simple random walk started from `K` (law `Q`), the law of the centred rescaled
walk `t ↦ ℓ⁻¹ (X_{ℓ² t} - p(K))`, interpolated through the lexicographic minima of the cells, is
within `η` of the Brownian law of `target` in the Lévy–Prokhorov distance for `dUnif`. -/
def GoodPathStartAt (target : AnisotropicBrownianTarget) (η ℓ : ℝ) (H : GMSSpace) (w : Plane) :
    Prop :=
  ∃ K : H.1.cells, w ∈ ((K : Cell) : Set Plane) ∧ ∃ Q : Measure (ℕ → H.1.cells),
    H.1.IsSRWLaw K Q ∧
    levyProkhorovEDist (Q.map fun ω => centeredLabelPath (ℓ⁻¹).toNNReal H
        (fun j => cellLabel H (ω j)))
      (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) < ENNReal.ofReal η

/-- **Good starts are carried by relabellings by positive similarities**: if every cell of `H` is
mapped by `T z = s (z - u)` to its label in `H'` and the conductances are unchanged, then `T w` is a
good start of `H'` at scale `s ℓ` whenever `w` is a good start of `H` at scale `ℓ`. -/
theorem GoodPathStartAt.relabel {H H' : GMSSpace} {s : ℝ} (hs : 0 < s) {u : Plane}
    (e : H.1.cells ≃ H'.1.cells)
    (he : ∀ K : H.1.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.1.cells, H'.1.c (e K) (e K') = H.1.c K K')
    {target : AnisotropicBrownianTarget} {η ℓ : ℝ} (hℓ : 0 < ℓ) {w : Plane}
    (h : GoodPathStartAt target η ℓ H w) :
    GoodPathStartAt target η (s * ℓ) H' (positiveSimilarity s u w) := by
  obtain ⟨K, hwK, Q, hQ, hLP⟩ := h
  have : Countable H.1.cells :=
    LatticeProb.CellConfigWalk.countable_cells_of_locallyFinite H.2.locallyFinite
  have hE : Measurable (fun ω : ℕ → H.1.cells => fun n => e (ω n)) :=
    Measurable.of_eval fun n => (measurable_of_countable e).comp (measurable_pi_apply n)
  have hε : ((((s * ℓ)⁻¹).toNNReal : ℝ≥0) : ℝ) * s = (((ℓ⁻¹).toNNReal : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ (inv_pos.2 (mul_pos hs hℓ)).le, Real.coe_toNNReal _ (inv_pos.2 hℓ).le,
      mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  have hmap : (Q.map fun ω n => e (ω n)).map
        (fun ω => centeredLabelPath ((s * ℓ)⁻¹).toNNReal H' (fun j => cellLabel H' (ω j))) =
      Q.map (fun ω => centeredLabelPath (ℓ⁻¹).toNNReal H (fun j => cellLabel H (ω j))) := by
    rw [Measure.map_map (measurable_centeredLabelPath_cellLabel H' _) hE]
    congr 1
    funext ω
    exact centeredLabelPath_relabel hs e he hc hε ω
  refine ⟨e K, ?_, Q.map fun ω n => e (ω n), CellConfig.isSRWLaw_relabel e hc hQ, ?_⟩
  · rw [he K]
    exact mem_image_of_mem _ hwK
  · exact (congrArg (fun m => levyProkhorovEDist m
      (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2))) hmap).trans_lt hLP

/-- **The good-start event for the path law** `E(S, H, w)`: `S` is a square
`[a, a + ℓ] × [b, b + ℓ]` with `ℓ > 0` and `w` is a good start at tolerance `η` and scale `ℓ`. -/
def goodPathStartEvent (target : AnisotropicBrownianTarget) (η : ℝ) (S : Set ℂ) (H : GMSSpace)
    (w : ℂ) : Prop :=
  ∃ (c : ℂ) (ℓ : ℝ), 0 < ℓ ∧ S = cornerSquare c.re c.im ℓ ∧
    GoodPathStartAt target η ℓ H (planeCoord w)

/-- **Covariance of the good-start event for the path law under the similarities of the plane**:
the covariance hypothesis of `LatticeProb.CellConfigCappedSquare.BadStartFractionTendsToZero` holds
for `goodPathStartEvent target η`. -/
theorem goodPathStartEvent_similarity (target : AnisotropicBrownianTarget) (η : ℝ) :
    ∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ (S : Set ℂ) (w : ℂ),
        (goodPathStartEvent target η ((fun z : ℂ => s • z + similarityOffset s u) '' S) H'
          (s • w + similarityOffset s u) ↔ goodPathStartEvent target η S H w) := by
  intro s u hs H H' hsim S w
  obtain ⟨H'1, hH'1⟩ := H'
  have h1 : H'1 = H.1.similarity s u hs := hsim
  subst h1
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
    · have hG' := GoodPathStartAt.relabel (H := ⟨H.1.similarity s u hs, hH'1⟩) (H' := H) hinv
        (CellConfig.similarityCellEquiv s u hs).symm
        (CellConfig.coe_symm_relabel hs (CellConfig.similarityCellEquiv s u hs) he)
        (CellConfig.c_symm_relabel (CellConfig.similarityCellEquiv s u hs) hc) hℓ hG
      rw [planeCoord_smul_add_similarityOffset, positiveSimilarity_inverse_left s u _ hs] at hG'
      exact hG'
  · rintro ⟨c, ℓ, hℓ, hS, hG⟩
    refine ⟨s • c + similarityOffset s u, s * ℓ, mul_pos hs hℓ, ?_, ?_⟩
    · rw [hS, image_smul_add_cornerSquare hs]
    · rw [planeCoord_smul_add_similarityOffset]
      exact GoodPathStartAt.relabel (H' := ⟨H.1.similarity s u hs, hH'1⟩) hs
        (CellConfig.similarityCellEquiv s u hs) he hc hℓ hG

/-! ### The labelled form and its measurability -/

/-- **The label form of a good start for the path law**: some cell containing `W` has a label `n`
with positive total conductance, such that the image of the labelled path kernel at `n` under the
centred path at mesh `ℓ⁻¹` is within `η` of the Brownian law of `target`. -/
def GoodPathLabel (target : AnisotropicBrownianTarget) (η ℓ : ℝ) (H : GMSSpace) (W : Plane) :
    Prop :=
  ∃ n : ℕ, (∃ K : Cell, H.1.slot n = some K ∧ W ∈ (K : Set Plane)) ∧
    (∃ m, 0 < H.1.codeCond n m) ∧
    levyProkhorovEDist ((pathKernel (H, n)).map (centeredLabelPath (ℓ⁻¹).toNNReal H))
      (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) < ENNReal.ofReal η

/-- **A good start for the path law is a good start of the labelled walk.** -/
theorem goodPathStartAt_iff_goodPathLabel (target : AnisotropicBrownianTarget) (η ℓ : ℝ)
    (H : GMSSpace) (W : Plane) :
    GoodPathStartAt target η ℓ H W ↔ GoodPathLabel target η ℓ H W := by
  have : Countable H.1.cells :=
    LatticeProb.CellConfigWalk.countable_cells_of_locallyFinite H.2.locallyFinite
  constructor
  · rintro ⟨K, hWK, Q, hQ, hLP⟩
    have hpi : 0 < H.1.pi K := LatticeProb.CellConfigSRW.pi_pos_of_isSRWLaw H.1 H.2 hQ
    have hQeq : Q = LatticeProb.CellConfigSRW.walkLaw H.1 H.2 K :=
      LatticeProb.CellConfigSRW.eq_walkLaw_of_isSRWLaw H.1 H.2 hQ
    subst hQeq
    refine ⟨CellConfig.label H.2 K, ⟨K, CellConfig.slot_label H.2 K, hWK⟩,
      (exists_codeCond_pos_iff H K).2 hpi, ?_⟩
    rw [← walkLaw_map_centeredLabelPath H K]
    exact hLP
  · rintro ⟨n, ⟨K, hn, hWK⟩, hpos, hLP⟩
    obtain ⟨K', rfl, rfl⟩ := exists_label_eq_of_slot_eq_some H hn
    have hpi : 0 < H.1.pi K' := (exists_codeCond_pos_iff H K').1 hpos
    refine ⟨K', hWK, LatticeProb.CellConfigSRW.walkLaw H.1 H.2 K',
      LatticeProb.CellConfigSRW.isSRWLaw_walkLaw H.1 H.2 hpi, ?_⟩
    rw [walkLaw_map_centeredLabelPath H K']
    exact hLP

/-- The set where two measurable families of probability laws on paths are within `δ` in the
Lévy–Prokhorov distance for `dUnif` is measurable. -/
theorem measurableSet_levyProkhorovEDist_path_lt {Y : Type*} [MeasurableSpace Y]
    {μ ν : Y → Measure (BouRabeeGwynne.BrownianPath 2)} (hμ : Measurable μ) (hν : Measurable ν)
    (hμP : ∀ y, IsProbabilityMeasure (μ y)) (hνP : ∀ y, IsProbabilityMeasure (ν y)) (δ : ℝ) :
    MeasurableSet {y | levyProkhorovEDist (μ y) (ν y) < ENNReal.ofReal δ} := by
  have : PolishSpace (BouRabeeGwynne.BrownianPath 2) :=
    LatticeProb.polishSpace_continuousMap ℝ≥0 (EuclideanSpace ℝ (Fin 2))
  have hd := LatticeProb.measurable_levyProkhorovDist
    (μ := fun y => (⟨μ y, hμP y⟩ : ProbabilityMeasure (BouRabeeGwynne.BrownianPath 2)))
    (ν := fun y => (⟨ν y, hνP y⟩ : ProbabilityMeasure (BouRabeeGwynne.BrownianPath 2)))
    hμ.subtype_mk hν.subtype_mk
  have heq : {y | levyProkhorovEDist (μ y) (ν y) < ENNReal.ofReal δ} =
      {y | levyProkhorovDist (μ y) (ν y) < δ} := by
    ext y
    have := hμP y
    have := hνP y
    simp only [mem_ofPred_eq, levyProkhorovDist]
    exact ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)
  rw [heq]
  exact measurableSet_lt hd measurable_const

/-- **The label form of a good start for the path law is Borel** in the scale, the configuration
and the starting point. -/
theorem measurableSet_goodPathLabel (target : AnisotropicBrownianTarget) (η : ℝ) :
    MeasurableSet {y : ℝ × GMSSpace × Plane | GoodPathLabel target η y.1 y.2.1 y.2.2} := by
  have hH : Measurable fun y : ℝ × GMSSpace × Plane => y.2.1 := measurable_fst.comp measurable_snd
  have hW : Measurable fun y : ℝ × GMSSpace × Plane => y.2.2 := measurable_snd.comp measurable_snd
  have hPmem : MeasurableSet {p : (ℝ × GMSSpace × Plane) × Cell |
      p.1.2.2 ∈ (p.2 : Set Plane)} := by
    have heq : {p : (ℝ × GMSSpace × Plane) × Cell | p.1.2.2 ∈ (p.2 : Set Plane)} =
        (fun p : (ℝ × GMSSpace × Plane) × Cell => infDist p.1.2.2 (p.2 : Set Plane)) ⁻¹' {0} := by
      ext p
      exact p.2.isCompact.isClosed.mem_iff_infDist_zero p.2.nonempty
    rw [heq]
    exact (measurable_infDist_cell_comp (hW.comp measurable_fst) measurable_snd)
      (measurableSet_singleton 0)
  have hmem : ∀ n : ℕ, Measurable fun y : ℝ × GMSSpace × Plane =>
      ∃ K : Cell, y.2.1.1.slot n = some K ∧ y.2.2 ∈ (K : Set Plane) := fun n =>
    measurable_exists_slot hPmem ((ReflectedGMS.GMS.measurable_slot n).comp hH)
  have hpos : ∀ n : ℕ, Measurable fun y : ℝ × GMSSpace × Plane =>
      ∃ m, 0 < y.2.1.1.codeCond n m := fun n => Measurable.exists fun m =>
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const
      ((ReflectedGMS.GMS.measurable_codeCond n m).comp hH))
  have hg : Measurable fun z : (ℝ × GMSSpace × Plane) × (ℕ → ℕ) =>
      centeredLabelPath (z.1.1⁻¹).toNNReal z.1.2.1 z.2 := by
    have h1 : Measurable fun z : (ℝ × GMSSpace × Plane) × (ℕ → ℕ) => (z.1.1⁻¹).toNNReal :=
      Measurable.real_toNNReal (Measurable.inv (measurable_fst.comp measurable_fst))
    have hf : Measurable fun z : (ℝ × GMSSpace × Plane) × (ℕ → ℕ) =>
        (((z.1.1⁻¹).toNNReal, z.1.2.1, z.2) : ℝ≥0 × (GMSSpace × (ℕ → ℕ))) :=
      h1.prodMk ((hH.comp measurable_fst).prodMk measurable_snd)
    have h := measurable_centeredLabelPath.comp hf
    simp only [Function.comp_def] at h
    exact h
  have hLP : ∀ n : ℕ, Measurable fun y : ℝ × GMSSpace × Plane =>
      levyProkhorovEDist ((pathKernel (y.2.1, n)).map (centeredLabelPath (y.1⁻¹).toNNReal y.2.1))
        (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) < ENNReal.ofReal η := by
    intro n
    have hμ := measurable_map_pathKernel (a := fun y : ℝ × GMSSpace × Plane => (y.2.1, n))
      (g := fun z : (ℝ × GMSSpace × Plane) × (ℕ → ℕ) =>
        centeredLabelPath (z.1.1⁻¹).toNNReal z.1.2.1 z.2) (hH.prodMk measurable_const) hg
    have hμP : ∀ y : ℝ × GMSSpace × Plane, IsProbabilityMeasure
        ((pathKernel (y.2.1, n)).map (centeredLabelPath (y.1⁻¹).toNNReal y.2.1)) :=
      fun y => (Measure.isProbabilityMeasure_map_iff
        (measurable_centeredLabelPath_apply _ _).aemeasurable).2 inferInstance
    exact measurableSet_setOfPred.1 (measurableSet_levyProkhorovEDist_path_lt hμ
      measurable_const hμP (fun _ => inferInstance) η)
  unfold GoodPathLabel
  exact measurableSet_setOfPred.2 (Measurable.exists fun n => (hmem n).and ((hpos n).and (hLP n)))

/-- A good-start event for the path law of a square `[a, a + ℓ] × [b, b + ℓ]` is a good start at
scale `ℓ`, with `ℓ > 0`. -/
theorem goodPathStartEvent_cornerSquare_iff (target : AnisotropicBrownianTarget) (η a b ℓ : ℝ)
    (H : GMSSpace) (w : ℂ) :
    goodPathStartEvent target η (cornerSquare a b ℓ) H w ↔
      0 < ℓ ∧ GoodPathStartAt target η ℓ H (planeCoord w) := by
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

/-- **The good-start events for the path law are Borel**: the set of corner coordinates,
configurations and starting points `(a, b, ℓ, H, w)` such that `w` is a good start for the square
`[a, a + ℓ] × [b, b + ℓ]` is measurable. -/
theorem measurableSet_goodPathStartEvent (target : AnisotropicBrownianTarget) (η : ℝ) :
    MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      goodPathStartEvent target η (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2} := by
  have hg : Measurable fun p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ =>
      ((p.1.2.2, p.2.1, planeCoord p.2.2) : ℝ × GMSSpace × Plane) :=
    (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (planeCoord.continuous.measurable.comp (measurable_snd.comp measurable_snd)))
  have heq : {p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      goodPathStartEvent target η (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2} =
      (fun p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ =>
        ((p.1.2.2, p.2.1, planeCoord p.2.2) : ℝ × GMSSpace × Plane)) ⁻¹'
        ({y | 0 < y.1} ∩ {y | GoodPathLabel target η y.1 y.2.1 y.2.2}) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff]
    rw [goodPathStartEvent_cornerSquare_iff]
    exact and_congr_right fun _ => goodPathStartAt_iff_goodPathLabel target η _ _ _
  rw [heq]
  exact hg ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_goodPathLabel target η))

end

end ReflectedGMS.GMS
