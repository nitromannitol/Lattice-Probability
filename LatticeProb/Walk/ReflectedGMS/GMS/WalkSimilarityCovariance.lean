import LatticeProb.Walk.ReflectedGMS.GMS.WalkExitLawSeparation
import LatticeProb.Walk.ReflectedGMS.GMS.OriginExitLaw
import LatticeProb.Walk.ReflectedGMS.GMS.CodingValid
import LatticeProb.Walk.CellWalks.CellConfigLawRelabel

/-!
# Covariance of the walk, of its exit law and of separation events under similarities

The good starting points in the proof of Lemma 3.14 of Gwynne, Miller and Sheffield
(arXiv:1807.07515, p. 45) are defined by an event about a square, a cell configuration and a
point, and the dyadic re-sampling argument (Lemma 2.3) applies to events which are covariant
under the similarities `z ↦ s (z - u)` of the plane. This module proves the covariance of the
ingredients of that event, for a relabelling `e` of the cells of `H` as the cells of `H'` under
which every cell is mapped by the similarity and the conductances are unchanged (for instance
`CellConfig.similarityCellEquiv` from `H` to `C(H - u)`):

* `CellConfig.isSRWLaw_relabel`: the law of the simple random walk is carried to the law of the
  simple random walk;
* `CellConfig.walkExitLaw_relabel`: the law of the point where `Ŷ` leaves `U` is carried to the
  law of the point where `Ŷ` leaves the image of `U`, for points `p` carried by the similarity;
* `euclideanHarmonicMeasure_positiveSimilarity`: the Euclidean harmonic measure is covariant;
* `CellConfig.measure_separation_le_relabel`: the probability that the trace of the walk before
  it hits the cells meeting `F` separates the cells meeting `D` from them can only increase
  under the relabelling (hence is invariant, by the inverse relabelling).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients

noncomputable section

/-- Positive similarities commute with constant-step interpolation. -/
theorem constantStepPath_positiveSimilarity (s : ℝ) (u : Plane) (m : ℝ) (q : ℕ → Plane)
    (t : ℝ≥0) :
    LatticeProb.ConstantStepInterpolation.path m (fun n => positiveSimilarity s u (q n)) t =
      positiveSimilarity s u (LatticeProb.ConstantStepInterpolation.path m q t) := by
  simp only [LatticeProb.ConstantStepInterpolation.path, AffineMap.lineMap_apply_module,
    positiveSimilarity_apply]
  module

/-- **The exit point is covariant under positive similarities.** If `g = T ∘ f` for the
similarity `T`, then `g` leaves `T U` at the image under `T` of the point where `f` leaves `U`. -/
theorem exitPointFrom_positiveSimilarity {s : ℝ} (hs : 0 < s) (u : Plane) (U : Set Plane)
    (f g : BouRabeeGwynne.BrownianPath 2) (hfg : ∀ t, g t = positiveSimilarity s u (f t)) :
    exitPointFrom (positiveSimilarity s u '' U) 0 g =
      positiveSimilarity s u (exitPointFrom U 0 f) := by
  have hinj : Function.Injective (positiveSimilarity s u) :=
    (positiveSimilarityHomeomorph s u hs).injective
  have hτ : BouRabeeGwynne.continuousExitTime (positiveSimilarity s u '' U) 0 g =
      BouRabeeGwynne.continuousExitTime U 0 f :=
    continuousExitTime_congr fun t => by
      rw [zero_add, zero_add, hfg, hinj.mem_set_image]
  unfold exitPointFrom
  rw [hτ, zero_add, zero_add, hfg]

/-- **The Euclidean harmonic measure is covariant under positive similarities.** -/
theorem euclideanHarmonicMeasure_positiveSimilarity (target : AnisotropicBrownianTarget)
    {U : Set Plane} (hU : IsOpen U) {s : ℝ} (hs : 0 < s) (u z : Plane) :
    euclideanHarmonicMeasure target (positiveSimilarity s u '' U) (positiveSimilarity s u z) =
      (euclideanHarmonicMeasure target U z).map (positiveSimilarity s u) := by
  obtain ⟨c, rfl⟩ : ∃ c : ℝ≥0, (c : ℝ) = s := ⟨⟨s, hs.le⟩, rfl⟩
  have hc : 0 < c := NNReal.coe_pos.mp hs
  have hW : IsOpen ((fun x : Plane => (c : ℝ)⁻¹ • x) ⁻¹' U) :=
    hU.preimage (continuous_const_smul _)
  have himg : positiveSimilarity (c : ℝ) u '' U =
      (fun x : Plane => x - -((c : ℝ) • u)) ⁻¹' ((fun x : Plane => (c : ℝ)⁻¹ • x) ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show (c : ℝ)⁻¹ • (positiveSimilarity (c : ℝ) u x - -((c : ℝ) • u)) ∈ U
      rwa [positiveSimilarity_apply, sub_neg_eq_add, ← smul_add, sub_add_cancel,
        inv_smul_smul₀ hs.ne']
    · intro hy
      refine ⟨_, hy, ?_⟩
      show positiveSimilarity (c : ℝ) u ((c : ℝ)⁻¹ • (y - -((c : ℝ) • u))) = y
      rw [positiveSimilarity_apply, sub_neg_eq_add, smul_sub, smul_inv_smul₀ hs.ne',
        add_sub_cancel_right]
  have hz : positiveSimilarity (c : ℝ) u z - -((c : ℝ) • u) = (c : ℝ) • z := by
    rw [positiveSimilarity_apply, sub_neg_eq_add, ← smul_add, sub_add_cancel]
  rw [himg, euclideanHarmonicMeasure_sub_preimage target hW, hz,
    ← euclideanHarmonicMeasure_map_smul target hU z hc,
    Measure.map_map (continuous_const_add _).measurable (continuous_const_smul _).measurable]
  congr 1
  funext x
  simp only [Function.comp_apply, positiveSimilarity_apply, smul_sub]
  abel

/-- **Separation in graphs is carried by graph maps.** If `e` is a bijection of vertex sets whose
inverse maps edges of `G'` to edges of `G`, and the preimage of `U` separates the preimage of `A`
from the preimage of `B` in `G`, then `U` separates `A` from `B` in `G'`. -/
theorem graphSeparates_of_equiv {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : V ≃ V') (hadj : ∀ a b, G'.Adj (e a) (e b) → G.Adj a b) {U A B : Set V'}
    (h : GraphSeparates G (e ⁻¹' U) (e ⁻¹' A) (e ⁻¹' B)) : GraphSeparates G' U A B := by
  intro a ha b hb w
  let f : G' →g G := ⟨e.symm, fun {x y} hxy => hadj _ _ (by simpa using hxy)⟩
  obtain ⟨y, hy, hyU⟩ := h (e.symm a) (by simpa using ha) (e.symm b) (by simpa using hb)
    (w.map f)
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  refine ⟨y', hy', ?_⟩
  change e (e.symm y') ∈ U at hyU
  simpa using hyU

namespace CellConfig

variable {H H' : CellConfig}

/-- The total conductance is invariant under a conductance-preserving relabelling. -/
theorem pi_relabel (e : H.cells ≃ H'.cells)
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') (K : H.cells) :
    H'.pi (e K) = H.pi K := by
  show ∑' K'' : H'.cells, H'.c (e K) K'' = ∑' K' : H.cells, H.c K K'
  rw [← e.tsum_eq (fun K'' : H'.cells => H'.c (e K) K'')]
  exact tsum_congr fun K' => hc K K'

/-- The transition probabilities are invariant under a conductance-preserving relabelling. -/
theorem transition_relabel (e : H.cells ≃ H'.cells)
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') (K K' : H.cells) :
    H'.transition (e K) (e K') = H.transition K K' := by
  unfold CellConfig.transition
  rw [hc, pi_relabel e hc]

/-- **The simple random walk is carried by a conductance-preserving relabelling.** -/
theorem isSRWLaw_relabel [Countable H.cells] (e : H.cells ≃ H'.cells)
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') {K₀ : H.cells}
    {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K₀ Q) :
    H'.IsSRWLaw (e K₀) (Q.map fun ω n => e (ω n)) := by
  have := hQ.1
  have : Countable H'.cells := e.symm.injective.countable
  exact LatticeProb.CellConfigSRW.isSRWLaw_map_of_cylinder H' e K₀ Q
    (fun x y => ENNReal.ofReal (H.transition x y)) (fun n x => by convert hQ.2 n x)
    (fun v w => by rw [transition_relabel e hc])

/-- For countably many cells, the exit point of `Ŷ` from an open set is a measurable function of
the jump chain. -/
theorem measurable_exitPointFrom_scaledStepPath (G : CellConfig) [Countable G.cells]
    (q : G.cells → Plane) {U : Set Plane} (hU : IsOpen U) :
    Measurable (fun ω : ℕ → G.cells => exitPointFrom U 0 (G.scaledStepPath q 1 ω)) := by
  have hq : Measurable (fun ω : ℕ → G.cells => fun n => (1 : ℝ) • q (ω n)) :=
    Measurable.of_eval fun n =>
      (measurable_of_countable fun K => (1 : ℝ) • q K).comp (measurable_pi_apply n)
  exact (measurable_exitPointFrom_path hU 0).comp
    (LatticeProb.CellConfigWalk.measurable_constantStepPath _ hq 1)

/-- `Ŷ` of the relabelled walk is the image of `Ŷ` under the similarity, for points carried by
the similarity. -/
theorem scaledStepPath_relabel {s : ℝ} {u : Plane} (e : H.cells ≃ H'.cells)
    (p : H.cells → Plane) (p' : H'.cells → Plane)
    (hp : ∀ K, p' (e K) = positiveSimilarity s u (p K)) (ω : ℕ → H.cells) (t : ℝ≥0) :
    H'.scaledStepPath p' 1 (fun n => e (ω n)) t =
      positiveSimilarity s u (H.scaledStepPath p 1 ω t) := by
  change LatticeProb.ConstantStepInterpolation.path 1 (fun n => (1 : ℝ) • p' (e (ω n))) t =
    positiveSimilarity s u
      (LatticeProb.ConstantStepInterpolation.path 1 (fun n => (1 : ℝ) • p (ω n)) t)
  simp only [one_smul, hp]
  exact constantStepPath_positiveSimilarity s u 1 (fun n => p (ω n)) t

/-- **The exit law of `Ŷ` is covariant under a relabelling by a similarity.** -/
theorem walkExitLaw_relabel [Countable H.cells] {s : ℝ} (hs : 0 < s) (u : Plane)
    (e : H.cells ≃ H'.cells) (p : H.cells → Plane) (p' : H'.cells → Plane)
    (hp : ∀ K, p' (e K) = positiveSimilarity s u (p K)) {U : Set Plane} (hU : IsOpen U)
    (Q : Measure (ℕ → H.cells)) :
    H'.walkExitLaw p' (positiveSimilarity s u '' U) (Q.map fun ω n => e (ω n)) =
      (H.walkExitLaw p U Q).map (positiveSimilarity s u) := by
  have : Countable H'.cells := e.symm.injective.countable
  have hE : Measurable (fun ω : ℕ → H.cells => fun n => e (ω n)) :=
    Measurable.of_eval fun n => (measurable_of_countable e).comp (measurable_pi_apply n)
  have hU': IsOpen (positiveSimilarity s u '' U) :=
    (positiveSimilarityHomeomorph s u hs).isOpenMap U hU
  have hT : Measurable (positiveSimilarity s u) :=
    (positiveSimilarityHomeomorph s u hs).continuous.measurable
  unfold CellConfig.walkExitLaw
  rw [Measure.map_map (measurable_exitPointFrom_scaledStepPath H' p' hU') hE,
    Measure.map_map hT (measurable_exitPointFrom_scaledStepPath H p hU)]
  congr 1
  funext ω
  simp only [Function.comp_apply]
  exact exitPointFrom_positiveSimilarity hs u U _ _ (scaledStepPath_relabel e p p' hp ω)

/-- A cell meets the image of `F` under the similarity iff the original cell meets `F`. -/
theorem nonempty_inter_relabel_iff {s : ℝ} (hs : 0 < s) {u : Plane} (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (F : Set Plane) (K : H.cells) :
    (((e K : Cell) : Set Plane) ∩ positiveSimilarity s u '' F).Nonempty ↔
      (((K : Cell) : Set Plane) ∩ F).Nonempty := by
  have hinj : Function.Injective (positiveSimilarity s u) :=
    (positiveSimilarityHomeomorph s u hs).injective
  rw [he, ← Set.image_inter hinj, Set.image_nonempty]

/-- **Separation events under a relabelling by a similarity.** The probability that the trace
of the walk before it hits the cells meeting `F` separates the cells meeting `D` from the cells
meeting `F` is at most the same probability for the relabelled walk, the images of `F` and `D`. -/
theorem measure_separation_le_relabel [Countable H.cells] {s : ℝ} (hs : 0 < s) {u : Plane}
    (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') (F D : Set Plane)
    (Q : Measure (ℕ → H.cells)) :
    Q {ω | GraphSeparates H.graph
        (traceBefore id {K : H.cells | (((K : Cell) : Set Plane) ∩ F).Nonempty} ω)
        {K : H.cells | (((K : Cell) : Set Plane) ∩ D).Nonempty}
        {K : H.cells | (((K : Cell) : Set Plane) ∩ F).Nonempty}} ≤
      (Q.map fun ω n => e (ω n)) {ω' | GraphSeparates H'.graph
        (traceBefore id
          {K' : H'.cells | (((K' : Cell) : Set Plane) ∩ positiveSimilarity s u '' F).Nonempty} ω')
        {K' : H'.cells | (((K' : Cell) : Set Plane) ∩ positiveSimilarity s u '' D).Nonempty}
        {K' : H'.cells | (((K' : Cell) : Set Plane) ∩ positiveSimilarity s u '' F).Nonempty}} := by
  have : Countable H'.cells := e.symm.injective.countable
  have hE : Measurable (fun ω : ℕ → H.cells => fun n => e (ω n)) :=
    Measurable.of_eval fun n => (measurable_of_countable e).comp (measurable_pi_apply n)
  refine le_trans (measure_mono ?_) (Measure.le_map_apply hE.aemeasurable _)
  intro ω hω
  have hadj : ∀ a b : H.cells, H'.graph.Adj (e a) (e b) → H.graph.Adj a b := by
    rintro a b ⟨hne, h1, h2⟩
    refine ⟨fun hab => hne (by rw [hab]), ?_, ?_⟩
    · change 0 < H.c a b
      rw [← hc]
      exact h1
    · change 0 < H.c b a
      rw [← hc]
      exact h2
  have hA : e ⁻¹' {K' : H'.cells |
      (((K' : Cell) : Set Plane) ∩ positiveSimilarity s u '' F).Nonempty} =
      {K : H.cells | (((K : Cell) : Set Plane) ∩ F).Nonempty} :=
    Set.ext fun K => nonempty_inter_relabel_iff hs e he F K
  have hB : e ⁻¹' {K' : H'.cells |
      (((K' : Cell) : Set Plane) ∩ positiveSimilarity s u '' D).Nonempty} =
      {K : H.cells | (((K : Cell) : Set Plane) ∩ D).Nonempty} :=
    Set.ext fun K => nonempty_inter_relabel_iff hs e he D K
  have hh : hitTime (id ⁻¹' {K' : H'.cells |
      (((K' : Cell) : Set Plane) ∩ positiveSimilarity s u '' F).Nonempty}) (fun n => e (ω n)) =
      hitTime (id ⁻¹' {K : H.cells | (((K : Cell) : Set Plane) ∩ F).Nonempty}) ω := by
    rw [← hA]
    rfl
  have hT : e ⁻¹' traceBefore id {K' : H'.cells |
      (((K' : Cell) : Set Plane) ∩ positiveSimilarity s u '' F).Nonempty} (fun n => e (ω n)) =
      traceBefore id {K : H.cells | (((K : Cell) : Set Plane) ∩ F).Nonempty} ω := by
    ext K
    constructor
    · rintro ⟨m, hm, hmK⟩
      exact ⟨m, lt_of_lt_of_eq hm hh, e.injective hmK⟩
    · rintro ⟨m, hm, hmK⟩
      refine ⟨m, lt_of_lt_of_eq hm hh.symm, ?_⟩
      change e (ω m) = e K
      rw [← hmK]
      rfl
  show GraphSeparates H'.graph _ _ _
  apply graphSeparates_of_equiv e hadj
  rw [hT, hB, hA]
  exact hω

/-- The inverse of a relabelling by the similarity `T` is a relabelling by `T⁻¹`. -/
theorem coe_symm_relabel {s : ℝ} (hs : 0 < s) {u : Plane} (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (K' : H'.cells) :
    ((e.symm K' : Cell) : Set Plane) =
      positiveSimilarity s⁻¹ (-s • u) '' ((K' : Cell) : Set Plane) := by
  conv_rhs => rw [← e.apply_symm_apply K', he]
  exact ((positiveSimilarityHomeomorph s u hs).toEquiv.symm_image_image _).symm

/-- The inverse of a conductance-preserving relabelling preserves conductances. -/
theorem c_symm_relabel (e : H.cells ≃ H'.cells)
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') (K K' : H'.cells) :
    H.c (e.symm K) (e.symm K') = H'.c K K' := by
  rw [← hc, e.apply_symm_apply, e.apply_symm_apply]

/-- The cells of `C(H - u)` are the images of the cells of `H` under the similarity. -/
theorem coe_similarityCellEquiv_eq_image {s : ℝ} {u : Plane} (hs : 0 < s) (K : H.cells) :
    ((similarityCellEquiv s u hs K : Cell) : Set Plane) =
      positiveSimilarity s u '' ((K : Cell) : Set Plane) :=
  rfl

end CellConfig

end

end ReflectedGMS.GMS
