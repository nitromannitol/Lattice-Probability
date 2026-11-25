import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# From path laws to curve laws in the Lévy–Prokhorov distance

Let `F : S → Y` be a continuous map on a measurable subset `S` of a metric space `X` (in the
application `S` is the set of continuous paths with unbounded range, `F` the projection to curves
modulo time parametrization, (1.8) of GMS, arXiv:1807.07515). If two laws `μ, ν` on `X` charge
only `S`, `ν` puts mass at least `1 - θ` on a compact subset `K` of `S`, and `μ` is close to `ν` in
the Lévy–Prokhorov distance, then their images under `F` are close. This is the step "Tightness of
the tails and continuity of the Brownian limit give locally uniform convergence in law of the
reparametrized paths ... then gives the curve convergence modulo time" of the written proof of the
uniform-start step of GMS Theorem 3.10 ("Uniform starting points for the GMS invariance
principle"), in quantitative form.

## Main results

* `exists_pos_edist_lt_of_isCompact`: a continuous map is uniformly continuous at the points of
  a compact set.
* `levyProkhorovEDist_map_comap_le_of_isCompact`: the Lévy–Prokhorov distance of the images is at
  most `θ + δ`.
-/

set_option autoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal Uniformity

namespace ReflectedGMS.GMS

/-- A continuous map on a subset is uniformly continuous at the points of a compact set: for
every `θ > 0` there is `δ > 0` such that points within `δ` of a point of `K` are mapped within
`θ` of its image. -/
theorem exists_pos_edist_lt_of_isCompact {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {S : Set X} {F : S → Y} (hF : Continuous F) {K : Set S}
    (hK : IsCompact K) {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x ∈ K, ∀ y : S, edist (x : X) (y : X) < δ →
      edist (F x) (F y) < θ := by
  have h := hK.uniformContinuousAt_of_continuousAt F (fun a _ => hF.continuousAt)
    (edist_mem_uniformity (ENNReal.coe_pos.2 hθ))
  obtain ⟨ε, hε, hεU⟩ := mem_uniformity_edist.1 h
  obtain ⟨δ, hδ0, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  refine ⟨δ, ENNReal.coe_pos.1 hδ0, fun x hx y hxy => ?_⟩
  have hxy' : edist x y < ε := lt_trans hxy hδε
  have h1 := hεU hxy'
  simp only [mem_ofPred_eq] at h1
  exact h1 hx

/-- **Lévy–Prokhorov distance of images under a map continuous on a full-measure set.** Let
`S ⊆ X` be measurable, `F : S → Y` continuous, `K ⊆ S` compact and `δ` a modulus of uniform
continuity of `F` at the points of `K` for the tolerance `θ`. If `μ` and `ν` charge only `S`,
`ν` puts mass at most `θ` outside `K` and `μ`, `ν` are within `δ` in the Lévy–Prokhorov distance,
then the images of their restrictions to `S` under `F` are within `θ + δ`. -/
theorem levyProkhorovEDist_map_comap_le_of_isCompact {X Y : Type*} [EMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {S : Set X} (hS : MeasurableSet S) {F : S → Y} (hF : Continuous F)
    {K : Set S} (hK : IsCompact K) {θ δ : ℝ≥0}
    (hδ : ∀ x ∈ K, ∀ y : S, edist (x : X) (y : X) < δ → edist (F x) (F y) < θ)
    {μ ν : Measure X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0)
    (hνK : ν (Subtype.val '' K)ᶜ ≤ θ) (hμν : levyProkhorovEDist μ ν < δ) :
    levyProkhorovEDist ((μ.comap Subtype.val).map F) ((ν.comap Subtype.val).map F) ≤
      ((θ + δ : ℝ≥0) : ℝ≥0∞) := by
  have e : MeasurableEmbedding (Subtype.val : S → X) := MeasurableEmbedding.subtype_coe hS
  have hFm : Measurable F := hF.measurable
  have hKm : MeasurableSet (Subtype.val '' K : Set X) :=
    (hK.image continuous_subtype_val).isClosed.measurableSet
  have hμν' : levyProkhorovEDist μ ν < ENNReal.ofReal (δ : ℝ) := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hθδ : (θ : ℝ) ≤ ((θ + δ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add]
    linarith [NNReal.coe_nonneg δ]
  have hthick : ∀ B : Set Y, Subtype.val '' (F ⁻¹' thickening (θ : ℝ) B) ⊆
      Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B) :=
    fun B => image_mono (preimage_mono (thickening_mono hθδ B))
  apply sInf_le
  intro B hB
  rw [ENNReal.coe_toReal]
  have hBm : MeasurableSet (Subtype.val '' (F ⁻¹' B) : Set X) := e.measurableSet_image' (hFm hB)
  rw [Measure.map_apply hFm hB, Measure.map_apply hFm hB,
    Measure.map_apply hFm isOpen_thickening.measurableSet,
    Measure.map_apply hFm isOpen_thickening.measurableSet,
    e.comap_apply, e.comap_apply, e.comap_apply, e.comap_apply]
  constructor
  · have h1 := left_measure_le_of_levyProkhorovEDist_lt hμν' hBm
    rw [ENNReal.ofReal_coe_nnreal] at h1
    have hsub : thickening (δ : ℝ) (Subtype.val '' (F ⁻¹' B)) ⊆
        (Subtype.val '' K)ᶜ ∪ Sᶜ ∪ Subtype.val '' (F ⁻¹' thickening (θ : ℝ) B) := by
      intro x hx
      by_cases hxS : x ∈ S
      · by_cases hxK : x ∈ Subtype.val '' K
        · obtain ⟨k, hk, rfl⟩ := hxK
          obtain ⟨a, ⟨y, hy, rfl⟩, hxa⟩ := (mem_thickening_iff_exists_edist_lt _ _).1 hx
          rw [ENNReal.ofReal_coe_nnreal] at hxa
          refine Or.inr ⟨k, ?_, rfl⟩
          refine (mem_thickening_iff_exists_edist_lt _ _).2 ⟨F y, hy, ?_⟩
          rw [ENNReal.ofReal_coe_nnreal]
          exact hδ k hk y hxa
        · exact Or.inl (Or.inl hxK)
      · exact Or.inl (Or.inr hxS)
    have h2 : ν (thickening (δ : ℝ) (Subtype.val '' (F ⁻¹' B))) ≤
        θ + ν (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) := by
      calc ν (thickening (δ : ℝ) (Subtype.val '' (F ⁻¹' B)))
          ≤ ν ((Subtype.val '' K)ᶜ ∪ Sᶜ ∪ Subtype.val '' (F ⁻¹' thickening (θ : ℝ) B)) :=
            measure_mono hsub
        _ ≤ ν ((Subtype.val '' K)ᶜ) + ν Sᶜ +
              ν (Subtype.val '' (F ⁻¹' thickening (θ : ℝ) B)) :=
            (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ ≤ θ + 0 + ν (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) :=
            add_le_add (add_le_add hνK hνS.le) (measure_mono (hthick B))
        _ = θ + ν (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) := by
            rw [add_zero]
    calc μ (Subtype.val '' (F ⁻¹' B))
        ≤ ν (thickening (δ : ℝ) (Subtype.val '' (F ⁻¹' B))) + δ := h1
      _ ≤ θ + ν (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) + δ :=
          add_le_add h2 le_rfl
      _ = ν (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) +
            ((θ + δ : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_add]
          ring
  · have hKB : MeasurableSet (Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K) := hBm.inter hKm
    have h1 := right_measure_le_of_levyProkhorovEDist_lt hμν' hKB
    rw [ENNReal.ofReal_coe_nnreal] at h1
    have hsplit : ν (Subtype.val '' (F ⁻¹' B)) ≤
        ν (Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K) + θ := by
      calc ν (Subtype.val '' (F ⁻¹' B))
          ≤ ν ((Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K) ∪ (Subtype.val '' K)ᶜ) := by
            apply measure_mono
            intro x hx
            by_cases hxK : x ∈ Subtype.val '' K
            · exact Or.inl ⟨hx, hxK⟩
            · exact Or.inr hxK
        _ ≤ ν (Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K) + ν (Subtype.val '' K)ᶜ :=
            measure_union_le _ _
        _ ≤ ν (Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K) + θ := add_le_add le_rfl hνK
    have hsub : thickening (δ : ℝ) (Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K) ⊆
        Sᶜ ∪ Subtype.val '' (F ⁻¹' thickening (θ : ℝ) B) := by
      intro x hx
      by_cases hxS : x ∈ S
      · obtain ⟨a, ⟨⟨k, hkB, rfl⟩, hkK⟩, hxa⟩ := (mem_thickening_iff_exists_edist_lt _ _).1 hx
        obtain ⟨k', hk', hkk'⟩ := hkK
        have hk : k ∈ K := (Subtype.val_injective hkk') ▸ hk'
        rw [ENNReal.ofReal_coe_nnreal] at hxa
        refine Or.inr ⟨⟨x, hxS⟩, ?_, rfl⟩
        refine (mem_thickening_iff_exists_edist_lt _ _).2 ⟨F k, hkB, ?_⟩
        rw [ENNReal.ofReal_coe_nnreal, edist_comm]
        refine hδ k hk ⟨x, hxS⟩ ?_
        rw [edist_comm]
        exact hxa
      · exact Or.inl hxS
    have h3 : μ (thickening (δ : ℝ) (Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K)) ≤
        μ (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) := by
      calc μ (thickening (δ : ℝ) (Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K))
          ≤ μ (Sᶜ ∪ Subtype.val '' (F ⁻¹' thickening (θ : ℝ) B)) := measure_mono hsub
        _ ≤ μ Sᶜ + μ (Subtype.val '' (F ⁻¹' thickening (θ : ℝ) B)) := measure_union_le _ _
        _ ≤ 0 + μ (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) :=
            add_le_add hμS.le (measure_mono (hthick B))
        _ = μ (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) := zero_add _
    calc ν (Subtype.val '' (F ⁻¹' B))
        ≤ ν (Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K) + θ := hsplit
      _ ≤ μ (thickening (δ : ℝ) (Subtype.val '' (F ⁻¹' B) ∩ Subtype.val '' K)) + δ + θ :=
          add_le_add h1 le_rfl
      _ ≤ μ (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) + δ + θ :=
          add_le_add (add_le_add h3 le_rfl) le_rfl
      _ = μ (Subtype.val '' (F ⁻¹' thickening ((θ + δ : ℝ≥0) : ℝ) B)) +
            ((θ + δ : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_add]
          ring

end ReflectedGMS.GMS
