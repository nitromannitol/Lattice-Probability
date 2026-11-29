import LatticeProb.Walk.ReflectedGMS.GMS.Lemma314LexMin
import LatticeProb.Walk.ReflectedGMS.GMS.HarmonicMeasureContinuity
import LatticeProb.Walk.ReflectedGMS.GMS.CodeMeasurable
import LatticeProb.Walk.ReflectedGMS.GMS.LineConnectedMeasurable
import LatticeProb.Walk.ReflectedGMS.Spatial.CellSlotMeasurable
import LatticeProb.Prob.CellConfigurations.CellConfigLabelCellPathLaw
import LatticeProb.Prob.TotalVariationAndPhaseConvergence.ProbabilityMeasureDistance
import LatticeProb.Walk.RelabelledSeparation.RelabelledHittingTrace
import LatticeProb.Walk.RelabelledSeparation.RelabelledGraphSeparation

/-!
# The good-start events are Borel

The proof of Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515, p. 45) applies the
almost sure re-sampling step (`BadStartFractionTendsToZero`) to the good-start event `E(S, H, w)`
(`goodStartEvent`); this requires the event to be jointly measurable in the corner coordinates of
the square, the configuration and the starting point, which the printed proof does not address. We
follow the written proof supplied for this step ("Uniform starting points for the GMS invariance
principle", section "The good-start event and the almost-sure fraction": Borel lists of the cells,
finite walk cylinders given by Borel transition probabilities, Borel first exits, the Brownian exit
law as a Borel kernel, and graph separation through finite avoiding paths).

* Cells are read through their canonical labels (`CellConfig.slot`, `codeMap`). The walk from the
  cell with label `n` is the labelled walk `pathKernel (H, n)`, a Markov kernel jointly measurable
  in the configuration and the label; `cellWalk_map_label` identifies it with the cell walk.
* The exit point of the interpolated walk from the parent block, in the chart of the square, is a
  jointly measurable function of the chart, the configuration and the label path
  (`labelExitPoint`). The Euclidean harmonic measure in the chart is the harmonic measure of
  `(-1, 2)²` seen from the image of the start, a Borel kernel in the start. The Lévy–Prokhorov
  distance of two measurable families of probability measures is measurable.
* Separation in the cell graph is separation in the code graph along the label embedding, whose
  image is closed under adjacency (`graphSeparates_preimage_iff_of_embedding`); in the code graph
  it is the absence of avoiding paths of each finite length (`avoidIter`), a countable condition.

## Main results

* `goodStartAt_iff_goodStartLabel`: the label form of a good start.
* `measurableSet_goodStartEvent`: the hypothesis `hmeas` of `lemma3_14_lexMin`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset
open LatticeProb.CellConfigLabelTransition (pathKernel)

noncomputable section

/-! ### Separation along graph embeddings -/

/-- A walk starting in the image of a graph embedding whose image is closed under adjacency is the
image of a walk. -/
theorem exists_walk_map_support_eq {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hadj : ∀ a b, G'.Adj (f a) (f b) → G.Adj a b)
    (hclosed : ∀ a m, G'.Adj (f a) m → m ∈ range f) {u v : W} (w' : G'.Walk u v) :
    ∀ a : V, f a = u → ∃ (b : V) (w : G.Walk a b), f b = v ∧ w.support.map f = w'.support := by
  induction w' with
  | nil =>
    intro a ha
    exact ⟨a, SimpleGraph.Walk.nil, ha, by simp [ha]⟩
  | cons h p ih =>
    intro a ha
    subst ha
    obtain ⟨a₁, rfl⟩ := hclosed a _ h
    obtain ⟨b, w, hb, hw⟩ := ih a₁ rfl
    exact ⟨b, SimpleGraph.Walk.cons (hadj a a₁ h) w, hb, by simp [hw]⟩

/-- **Separation is carried by a graph embedding whose image is closed under adjacency**, for sets
of starting vertices inside the image. -/
theorem graphSeparates_preimage_iff_of_embedding {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G →g G') (hadj : ∀ a b, G'.Adj (f a) (f b) → G.Adj a b)
    (hclosed : ∀ a m, G'.Adj (f a) m → m ∈ range f) {U A B : Set W} (hA : A ⊆ range f) :
    GraphSeparates G (f ⁻¹' U) (f ⁻¹' A) (f ⁻¹' B) ↔ GraphSeparates G' U A B := by
  refine ⟨fun h => ?_, LatticeProb.graphSeparates_preimage_of_hom f⟩
  intro a' ha' b' hb' w'
  obtain ⟨a, rfl⟩ := hA ha'
  obtain ⟨b, w, rfl, hw⟩ := exists_walk_map_support_eq f hadj hclosed w' a rfl
  obtain ⟨y, hy, hyU⟩ := h a ha' b hb' w
  refine ⟨f y, ?_, hyU⟩
  rw [← hw]
  exact List.mem_map.2 ⟨y, hy, rfl⟩

/-! ### Avoiding paths of a given length -/

/-- `avoidIter G U n a b`: there is a path `a = x₀, x₁, …, xₙ = b` of `G` with `x₁, …, xₙ ∉ U`. -/
def avoidIter {V : Type*} (G : SimpleGraph V) (U : Set V) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ m, G.Adj a m ∧ m ∉ U ∧ avoidIter G U n m b

theorem exists_walk_of_avoidIter {V : Type*} {G : SimpleGraph V} {U : Set V} :
    ∀ (n : ℕ) {a b : V}, avoidIter G U n a b → a ∉ U →
      ∃ w : G.Walk a b, ∀ y ∈ w.support, y ∉ U
  | 0, a, b, h, ha => by
    have hab : a = b := h
    subst hab
    exact ⟨SimpleGraph.Walk.nil, by simpa using ha⟩
  | n + 1, a, b, h, ha => by
    obtain ⟨m, hadj, hm, h'⟩ := h
    obtain ⟨w, hw⟩ := exists_walk_of_avoidIter n h' hm
    refine ⟨SimpleGraph.Walk.cons hadj w, fun y hy => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ha
    · exact hw y hy

theorem avoidIter_length {V : Type*} {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : V} (w : G.Walk a b), (∀ y ∈ w.support, y ∉ U) → avoidIter G U w.length a b
  | _, _, .nil, _ => by simp [avoidIter]
  | _, _, .cons hadj p, hw => by
    rw [SimpleGraph.Walk.length_cons]
    exact ⟨_, hadj, hw _ (by simp), avoidIter_length p fun y hy => hw y (by simp [hy])⟩

/-- Separation is the absence of avoiding paths of every finite length. -/
theorem graphSeparates_iff_forall_not_avoidIter {V : Type*} (G : SimpleGraph V)
    (U A B : Set V) :
    GraphSeparates G U A B ↔ ∀ a ∈ A, ∀ b ∈ B, a ∉ U → ∀ n, ¬ avoidIter G U n a b := by
  constructor
  · intro h a ha b hb haU n hn
    obtain ⟨w, hw⟩ := exists_walk_of_avoidIter n hn haU
    obtain ⟨y, hy, hyU⟩ := h a ha b hb w
    exact hw y hy hyU
  · intro h a ha b hb w
    refine by_contra fun hcon => ?_
    have hw : ∀ y ∈ w.support, y ∉ U := fun y hy hyU => hcon ⟨y, hy, hyU⟩
    exact h a ha b hb (hw a w.start_mem_support) w.length (avoidIter_length w hw)

theorem measurable_avoidIter {Z : Type*} [MeasurableSpace Z] {G : Z → SimpleGraph ℕ}
    {U : Z → Set ℕ} (hG : ∀ k k', Measurable fun z => (G z).Adj k k')
    (hU : ∀ k, Measurable fun z => k ∈ U z) :
    ∀ n a b : ℕ, Measurable fun z => avoidIter (G z) (U z) n a b
  | 0, a, b => by
    simp only [avoidIter]
    exact measurable_const
  | n + 1, a, b => by
    simp only [avoidIter]
    exact Measurable.exists fun m =>
      (hG a m).and ((hU m).not.and (measurable_avoidIter hG hU n m b))

/-- Separation in a measurable family of graphs on `ℕ` by measurable families of sets is
measurable. -/
theorem measurable_graphSeparates {Z : Type*} [MeasurableSpace Z] {G : Z → SimpleGraph ℕ}
    {U A B : Z → Set ℕ} (hG : ∀ k k', Measurable fun z => (G z).Adj k k')
    (hU : ∀ k, Measurable fun z => k ∈ U z) (hA : ∀ k, Measurable fun z => k ∈ A z)
    (hB : ∀ k, Measurable fun z => k ∈ B z) :
    Measurable fun z => GraphSeparates (G z) (U z) (A z) (B z) := by
  have heq : (fun z => GraphSeparates (G z) (U z) (A z) (B z)) = fun z =>
      ∀ a ∈ A z, ∀ b ∈ B z, a ∉ U z → ∀ n, ¬ avoidIter (G z) (U z) n a b :=
    funext fun z => propext (graphSeparates_iff_forall_not_avoidIter _ _ _ _)
  rw [heq]
  exact Measurable.forall fun a => (hA a).imp <| Measurable.forall fun b => (hB b).imp <|
    (hU a).not.imp <| Measurable.forall fun n => (measurable_avoidIter hG hU n a b).not

/-! ### Traces before a hitting time -/

theorem coe_lt_hitTime_iff {T : Type*} (A : Set T) (ω : ℕ → T) (m : ℕ) :
    (m : ℕ∞) < hitTime A ω ↔ ∀ i ≤ m, ω i ∉ A := by
  constructor
  · intro h i hi hA
    have h1 : hitTime A ω ≤ i := iInf₂_le i hA
    exact absurd (h.trans_le h1) (not_lt.2 (Nat.cast_le.2 hi))
  · intro h
    have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ hitTime A ω := le_iInf₂ fun i hi =>
      Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun hi' => h i hi' hi))
    exact (Nat.cast_lt.2 (Nat.lt_succ_self m)).trans_le h2

theorem measurable_mem_traceBefore {X : Type*} [MeasurableSpace X] {I : X → Set ℕ}
    (hI : ∀ k, Measurable fun x => k ∈ I x) (k : ℕ) :
    Measurable fun z : X × (ℕ → ℕ) => k ∈ traceBefore id (I z.1) z.2 := by
  have hev : ∀ i j : ℕ, Measurable fun z : X × (ℕ → ℕ) => z.2 i = j := by
    intro i j
    have hm : Measurable fun z : X × (ℕ → ℕ) => z.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    exact measurableSet_setOfPred.1 (hm (measurableSet_singleton j))
  have hin : ∀ i, Measurable fun z : X × (ℕ → ℕ) => z.2 i ∈ I z.1 := by
    intro i
    have heq : (fun z : X × (ℕ → ℕ) => z.2 i ∈ I z.1) =
        fun z => ∃ j, z.2 i = j ∧ j ∈ I z.1 :=
      funext fun z => propext ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hj, h⟩ => hj ▸ h⟩
    rw [heq]
    exact Measurable.exists fun j => (hev i j).and ((hI j).comp measurable_fst)
  have heq : (fun z : X × (ℕ → ℕ) => k ∈ traceBefore id (I z.1) z.2) =
      fun z => ∃ m : ℕ, (∀ i ≤ m, z.2 i ∉ I z.1) ∧ z.2 m = k := by
    funext z
    simp only [traceBefore, preimage_id, mem_ofPred_eq, id_eq, coe_lt_hitTime_iff]
  rw [heq]
  exact Measurable.exists fun m =>
    (Measurable.forall fun i => measurable_const.imp (hin i).not).and (hev m k)

/-! ### Cells meeting sets that depend on parameters -/

theorem measurable_infDist_cell_comp {Z : Type*} [MeasurableSpace Z] {q : Z → Plane}
    {K : Z → Cell} (hq : Measurable q) (hK : Measurable K) :
    Measurable fun z => infDist (q z) (K z : Set Plane) := by
  have hlip : Continuous fun z : Plane × Cell => infDist z.1 (z.2 : Set Plane) :=
    (TopologicalSpace.NonemptyCompacts.lipschitz_infDist (α := Plane)).continuous
  have hcomp := hlip.measurable.comp (hq.prodMk hK)
  simpa only [Function.comp_def] using hcomp

/-- For a closed nonempty `F` and continuous maps `g x` depending measurably on `x`, the pairs of a
parameter `x` and a cell `K` meeting `(g x)⁻¹' F` form a measurable set. -/
theorem measurableSet_cell_inter_preimage_nonempty {X : Type*} [MeasurableSpace X]
    (g : X → Plane → Plane) (hg : ∀ q, Measurable fun x => g x q) (hgc : ∀ x, Continuous (g x))
    {F : Set Plane} (hF : IsClosed F) (hFne : F.Nonempty) :
    MeasurableSet {p : X × Cell | ((p.2 : Set Plane) ∩ g p.1 ⁻¹' F).Nonempty} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Plane
  have hcrit : ∀ p : X × Cell, ((p.2 : Set Plane) ∩ g p.1 ⁻¹' F).Nonempty ↔
      ∀ n : ℕ, ∃ q ∈ D, infDist q (p.2 : Set Plane) < 1 / ((n : ℝ) + 1) ∧
        infDist (g p.1 q) F < 1 / ((n : ℝ) + 1) := by
    intro p
    constructor
    · rintro ⟨y, hyK, hyF⟩ n
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      obtain ⟨δ, hδ, hδg⟩ := Metric.continuous_iff.1 (hgc p.1) y _ hε
      obtain ⟨q, hqD, hq⟩ := hDd.exists_dist_lt y (lt_min hδ hε)
      have hqy : dist q y < min δ (1 / ((n : ℝ) + 1)) := by rwa [dist_comm]
      refine ⟨q, hqD, ?_, ?_⟩
      · exact (infDist_le_dist_of_mem hyK).trans_lt (hqy.trans_le (min_le_right _ _))
      · have hyF' : g p.1 y ∈ F := Set.mem_preimage.1 hyF
        have hd : dist (g p.1 q) (g p.1 y) < 1 / ((n : ℝ) + 1) :=
          hδg q (hqy.trans_le (min_le_left _ _))
        exact (infDist_le_dist_of_mem hyF').trans_lt hd
    · intro h
      refine by_contra fun hne => ?_
      have hK : IsCompact (p.2 : Set Plane) := p.2.isCompact
      have hcont : Continuous fun y => infDist (g p.1 y) F :=
        (continuous_infDist_pt F).comp (hgc p.1)
      obtain ⟨y₀, hy₀K, hy₀⟩ := hK.exists_isMinOn p.2.nonempty hcont.continuousOn
      have hpos : 0 < infDist (g p.1 y₀) F := by
        refine lt_of_le_of_ne infDist_nonneg fun h0 => ?_
        have hy₀F : g p.1 y₀ ∈ F := (hF.mem_iff_infDist_zero hFne).2 h0.symm
        exact hne ⟨y₀, hy₀K, Set.mem_preimage.2 hy₀F⟩
      have hopen : IsOpen {y | infDist (g p.1 y₀) F / 2 < infDist (g p.1 y) F} :=
        isOpen_lt continuous_const hcont
      have hsub : (p.2 : Set Plane) ⊆ {y | infDist (g p.1 y₀) F / 2 < infDist (g p.1 y) F} :=
        fun y hy => (half_lt_self hpos).trans_le (isMinOn_iff.1 hy₀ y hy)
      obtain ⟨r, hr, hrsub⟩ := hK.exists_thickening_subset_open hopen hsub
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hr (half_pos hpos))
      obtain ⟨q, -, hq1, hq2⟩ := h n
      have hqT : q ∈ thickening r (p.2 : Set Plane) :=
        (mem_thickening_iff_infDist_lt p.2.nonempty).2 (hq1.trans (hn.trans_le (min_le_left _ _)))
      have h3 : infDist (g p.1 y₀) F / 2 < infDist (g p.1 q) F := hrsub hqT
      have h4 := min_le_right r (infDist (g p.1 y₀) F / 2)
      linarith
  have heq : {p : X × Cell | ((p.2 : Set Plane) ∩ g p.1 ⁻¹' F).Nonempty} =
      ⋂ n : ℕ, ⋃ q ∈ D, {p : X × Cell | infDist q (p.2 : Set Plane) < 1 / ((n : ℝ) + 1) ∧
        infDist (g p.1 q) F < 1 / ((n : ℝ) + 1)} := by
    ext p
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact hcrit p
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc fun q _ => ?_
  exact (measurableSet_lt (measurable_infDist_cell_comp measurable_const measurable_snd)
    measurable_const).inter (measurableSet_lt
      ((continuous_infDist_pt F).measurable.comp ((hg q).comp measurable_fst)) measurable_const)

/-- A slot predicate `∃ K, o x = some K ∧ P x K` is measurable for a measurable slot `o` and a
jointly measurable `P`. -/
theorem measurable_exists_slot {X : Type*} [MeasurableSpace X] {P : X → Cell → Prop}
    (hP : MeasurableSet {p : X × Cell | P p.1 p.2}) {o : X → Option Cell} (ho : Measurable o) :
    Measurable fun x => ∃ K : Cell, o x = some K ∧ P x K := by
  have heq : (fun x => ∃ K : Cell, o x = some K ∧ P x K) =
      fun x => (o x).isSome = true ∧ P x ((o x).getD Spatial.referenceCell) := by
    funext x
    cases o x <;> simp
  rw [heq]
  exact (measurableSet_setOfPred.1 (ho Spatial.measurableSet_slotIsSome)).and
    (measurableSet_setOfPred.1 ((measurable_id.prodMk (Spatial.measurable_slotCell.comp ho)) hP))

theorem measurable_slot_comp {Z : Type*} [MeasurableSpace Z] {H : Z → GMSSpace}
    (hH : Measurable H) {k : Z → ℕ} (hk : Measurable k) :
    Measurable fun z => (H z).1.slot (k z) := by
  have h2 : Measurable fun q : GMSSpace × ℕ => q.1.1.slot q.2 :=
    measurable_from_prod_countable_left fun n => ReflectedGMS.GMS.measurable_slot n
  exact h2.comp (hH.prodMk hk)

theorem measurable_unitChart {Z : Type*} [MeasurableSpace Z] {ℓ : Z → ℝ} {c q : Z → Plane}
    (hℓ : Measurable ℓ) (hc : Measurable c) (hq : Measurable q) :
    Measurable fun z => unitChart (ℓ z) (c z) (q z) := by
  simp only [unitChart, positiveSimilarity_apply]
  exact hℓ.inv.smul (hq.sub hc)

theorem frontier_preimage_unitChart {ℓ : ℝ} (hℓ : 0 < ℓ) (c : Plane) (S : Set Plane) :
    frontier (unitChart ℓ c ⁻¹' S) = unitChart ℓ c ⁻¹' frontier S :=
  ((positiveSimilarityHomeomorph ℓ⁻¹ c (inv_pos.2 hℓ)).preimage_frontier S).symm

theorem frontier_unitInnerBlock_nonempty : (frontier unitInnerBlock).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨⟨planeCoord (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I), ?_⟩, fun h => ?_⟩
  · rw [unitInnerBlock, openParentBlock, mem_planeCoord_image_iff,
      LinearIsometryEquiv.symm_apply_apply, mem_ofPred_eq]
    norm_num
  · have h10 : planeCoord (((10 : ℝ) : ℂ) + ((10 : ℝ) : ℂ) * Complex.I) ∈ unitInnerBlock := by
      rw [h]
      exact mem_univ _
    rw [unitInnerBlock, openParentBlock, mem_planeCoord_image_iff,
      LinearIsometryEquiv.symm_apply_apply, mem_ofPred_eq] at h10
    norm_num at h10

theorem inter_preimage_ball_nonempty_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (c W : Plane) (η : ℝ) (K : Cell) :
    ((K : Set Plane) ∩ unitChart ℓ c ⁻¹' ball (unitChart ℓ c W) η).Nonempty ↔
      infDist W (K : Set Plane) < ℓ * η := by
  rw [infDist_lt_iff K.nonempty]
  constructor
  · rintro ⟨y, hyK, hy⟩
    refine ⟨y, hyK, ?_⟩
    rw [mem_preimage, mem_ball, dist_unitChart hℓ, inv_mul_lt_iff₀ hℓ, dist_comm] at hy
    exact hy
  · rintro ⟨y, hyK, hy⟩
    refine ⟨y, hyK, ?_⟩
    rw [mem_preimage, mem_ball, dist_unitChart hℓ, inv_mul_lt_iff₀ hℓ, dist_comm]
    exact hy

/-! ### Labelled sets, the labelled separation event and the labelled exit point -/

/-- The labels of the cells meeting the preimage of the boundary of the block `(-1/2, 3/2)²` under
the chart `unitChart ℓ c`. -/
def labelInnerFrontier (ℓ : ℝ) (c : Plane) (H : GMSSpace) : Set ℕ :=
  {k | ∃ K : Cell, H.1.slot k = some K ∧
    ((K : Set Plane) ∩ unitChart ℓ c ⁻¹' frontier unitInnerBlock).Nonempty}

/-- The labels of the cells at distance less than `ℓ η` from `W` (for `ℓ > 0`, the cells meeting
the preimage of the ball of radius `η` around the image of `W` under the chart of side `ℓ`). -/
def labelNearStart (η ℓ : ℝ) (H : GMSSpace) (W : Plane) : Set ℕ :=
  {k | ∃ K : Cell, H.1.slot k = some K ∧ infDist W (K : Set Plane) < ℓ * η}

/-- The separation event of a good start (condition 3 of the proof of Lemma 3.14), for the label
path of the walk: the labels visited before the first visit to the labels of the cells meeting the
boundary of the inner block separate, in the code graph, the labels near the start from those
labels. -/
def labelSeparationEvent (η ℓ : ℝ) (c : Plane) (H : GMSSpace) (W : Plane) : Set (ℕ → ℕ) :=
  {ω | GraphSeparates (codeGraph H.1.code) (traceBefore id (labelInnerFrontier ℓ c H) ω)
    (labelNearStart η ℓ H W) (labelInnerFrontier ℓ c H)}

/-- The point, in the chart `unitChart ℓ c`, where the walk through the lexicographic minima of
the cells with the labels `ω j`, linearly interpolated, leaves the parent block. -/
def labelExitPoint (ℓ : ℝ) (c : Plane) (H : GMSSpace) (ω : ℕ → ℕ) : Plane :=
  exitPointFrom unitOpenParentBlock 0
    (LatticeProb.ConstantStepInterpolation.continuousPlanePath 1
      (fun j => unitChart ℓ c (InvarianceAssembly.slotLexMin (H.1.slot (ω j)))))

theorem measurable_mem_labelInnerFrontier (k : ℕ) :
    Measurable fun y : ℝ × Plane × GMSSpace × Plane =>
      k ∈ labelInnerFrontier y.1 y.2.1 y.2.2.1 := by
  have hP := measurableSet_cell_inter_preimage_nonempty
    (fun y : ℝ × Plane × GMSSpace × Plane => unitChart y.1 y.2.1)
    (fun q => measurable_unitChart measurable_fst (measurable_fst.comp measurable_snd)
      measurable_const)
    (fun y => continuous_unitChart _ _) isClosed_frontier frontier_unitInnerBlock_nonempty
  exact measurable_exists_slot hP
    ((ReflectedGMS.GMS.measurable_slot k).comp (measurable_fst.comp (measurable_snd.comp
      measurable_snd)))

theorem measurable_mem_labelNearStart (η : ℝ) (k : ℕ) :
    Measurable fun y : ℝ × Plane × GMSSpace × Plane =>
      k ∈ labelNearStart η y.1 y.2.2.1 y.2.2.2 := by
  have hP : MeasurableSet {p : (ℝ × Plane × GMSSpace × Plane) × Cell |
      infDist p.1.2.2.2 (p.2 : Set Plane) < p.1.1 * η} :=
    measurableSet_lt (measurable_infDist_cell_comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      measurable_snd) ((measurable_fst.comp measurable_fst).mul_const η)
  exact measurable_exists_slot hP
    ((ReflectedGMS.GMS.measurable_slot k).comp (measurable_fst.comp (measurable_snd.comp
      measurable_snd)))

theorem measurableSet_labelSeparationEvent (η : ℝ) :
    MeasurableSet {z : (ℝ × Plane × GMSSpace × Plane) × (ℕ → ℕ) |
      z.2 ∈ labelSeparationEvent η z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2} := by
  refine measurableSet_setOfPred.2 (measurable_graphSeparates
    (G := fun z : (ℝ × Plane × GMSSpace × Plane) × (ℕ → ℕ) => codeGraph z.1.2.2.1.1.code)
    (U := fun z => traceBefore id (labelInnerFrontier z.1.1 z.1.2.1 z.1.2.2.1) z.2)
    (A := fun z => labelNearStart η z.1.1 z.1.2.2.1 z.1.2.2.2)
    (B := fun z => labelInnerFrontier z.1.1 z.1.2.1 z.1.2.2.1) ?_ ?_ ?_ ?_)
  · intro k k'
    exact (measurable_codeGraph_adj k k').comp (measurable_codeMap.comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  · intro k
    exact measurable_mem_traceBefore (fun k => measurable_mem_labelInnerFrontier k) k
  · intro k
    exact (measurable_mem_labelNearStart η k).comp measurable_fst
  · intro k
    exact (measurable_mem_labelInnerFrontier k).comp measurable_fst

theorem measurable_labelExitPoint :
    Measurable fun z : (ℝ × Plane × GMSSpace) × (ℕ → ℕ) =>
      labelExitPoint z.1.1 z.1.2.1 z.1.2.2 z.2 := by
  have hpts : Measurable fun z : (ℝ × Plane × GMSSpace) × (ℕ → ℕ) => fun j =>
      unitChart z.1.1 z.1.2.1 (InvarianceAssembly.slotLexMin (z.1.2.2.1.slot (z.2 j))) := by
    refine Measurable.of_eval fun j => ?_
    exact measurable_unitChart (measurable_fst.comp measurable_fst)
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
      (InvarianceAssembly.measurable_slotLexMin.comp (measurable_slot_comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
        ((measurable_pi_apply j).comp measurable_snd)))
  exact (measurable_exitPointFrom_path isOpen_unitOpenParentBlock 0).comp
    (LatticeProb.CellConfigWalk.measurable_constantStepPath _ hpts 1)

theorem measurable_labelExitPoint_apply (ℓ : ℝ) (c : Plane) (H : GMSSpace) :
    Measurable (labelExitPoint ℓ c H) := by
  have h := measurable_labelExitPoint.comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : ℕ → ℕ => ((ℓ, c, H), ω))
  exact h

/-- The exit law of the labelled walk from the label `n`, in the chart, is measurable in the chart
and the configuration. -/
theorem measurable_labelExitLaw (n : ℕ) :
    Measurable fun y : ℝ × Plane × GMSSpace =>
      (pathKernel (y.2.2, n)).map (labelExitPoint y.1 y.2.1 y.2.2) := by
  let κ : Kernel (ℝ × Plane × GMSSpace) (ℕ → ℕ) :=
    pathKernel.comap (fun y => (y.2.2, n)) ((measurable_snd.comp measurable_snd).prodMk
      measurable_const)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hT : MeasurableSet {z : (ℝ × Plane × GMSSpace) × (ℕ → ℕ) |
      labelExitPoint z.1.1 z.1.2.1 z.1.2.2 z.2 ∈ s} := measurable_labelExitPoint hs
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) hT
  convert h using 1
  funext y
  rw [Measure.map_apply (measurable_labelExitPoint_apply y.1 y.2.1 y.2.2) hs]
  rfl

/-- The Euclidean harmonic measure is a Borel kernel in the starting point. -/
theorem measurable_euclideanHarmonicMeasure (target : AnisotropicBrownianTarget) {U : Set Plane}
    (hU : IsOpen U) : Measurable fun z : Plane => euclideanHarmonicMeasure target U z := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hT : MeasurableSet {q : Plane × BouRabeeGwynne.BrownianPath 2 |
      exitPointFrom U q.1 q.2 ∈ s} := measurable_exitPointFrom hU hs
  have h := measurable_measure_prodMk_left
    (ν := (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2))) hT
  convert h using 1
  funext z
  rw [euclideanHarmonicMeasure, Measure.map_apply (measurable_exitPointFrom_path hU z) hs]
  rfl

theorem measurableSet_levyProkhorovEDist_lt {Y : Type*} [MeasurableSpace Y]
    {μ ν : Y → Measure Plane} (hμ : Measurable μ) (hν : Measurable ν)
    (hμP : ∀ y, IsProbabilityMeasure (μ y)) (hνP : ∀ y, IsProbabilityMeasure (ν y)) (δ : ℝ) :
    MeasurableSet {y | levyProkhorovEDist (μ y) (ν y) < ENNReal.ofReal δ} := by
  have hd := LatticeProb.measurable_levyProkhorovDist
    (μ := fun y => (⟨μ y, hμP y⟩ : ProbabilityMeasure Plane))
    (ν := fun y => (⟨ν y, hνP y⟩ : ProbabilityMeasure Plane)) hμ.subtype_mk hν.subtype_mk
  have heq : {y | levyProkhorovEDist (μ y) (ν y) < ENNReal.ofReal δ} =
      {y | levyProkhorovDist (μ y) (ν y) < δ} := by
    ext y
    have := hμP y
    have := hνP y
    simp only [mem_ofPred_eq, levyProkhorovDist]
    exact ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)
  rw [heq]
  exact measurableSet_lt hd measurable_const

/-! ### The label form of a good start -/

theorem slotLexMin_some (K : Cell) :
    InvarianceAssembly.slotLexMin (some K) = InvarianceAssembly.lexMin K := by
  simp [InvarianceAssembly.slotLexMin]

section Transfer

variable (H : GMSSpace)

theorem slot_cellLabel (K : H.1.cells) :
    H.1.slot (LatticeProb.CellConfigLabelTransition.cellLabel H K) = some (K : Cell) :=
  CellConfig.slot_label H.2 K

theorem exists_label_eq_of_slot_eq_some {k : ℕ} {K : Cell} (h : H.1.slot k = some K) :
    ∃ K' : H.1.cells, CellConfig.label H.2 K' = k ∧ (K' : Cell) = K := by
  obtain ⟨hK, hl⟩ := (CellConfig.slot_eq_some_iff H.2).1 h
  exact ⟨⟨K, hK⟩, Code.LeastInteriorLabel.unique
    (CellConfig.leastInteriorLabel_label H.2 ⟨K, hK⟩) hl, rfl⟩

theorem setOf_slot_subset_range (P : Cell → Prop) :
    {k | ∃ K : Cell, H.1.slot k = some K ∧ P K} ⊆ range (CellConfig.label H.2) := by
  rintro k ⟨K, hK, -⟩
  obtain ⟨K', hK', -⟩ := exists_label_eq_of_slot_eq_some H hK
  exact ⟨K', hK'⟩

theorem preimage_label_setOf_slot (P : Cell → Prop) :
    CellConfig.label H.2 ⁻¹' {k | ∃ K : Cell, H.1.slot k = some K ∧ P K} =
      {K : H.1.cells | P K} := by
  ext K
  simp only [mem_preimage, mem_ofPred_eq, CellConfig.slot_label H.2 K, Option.some.injEq,
    exists_eq_left']

theorem codeGraph_adj_label_iff (K K' : H.1.cells) :
    (codeGraph H.1.code).Adj (CellConfig.label H.2 K) (CellConfig.label H.2 K') ↔
      H.1.graph.Adj K K' := by
  change (CellConfig.label H.2 K ≠ CellConfig.label H.2 K' ∧
      0 < H.1.codeCond (CellConfig.label H.2 K) (CellConfig.label H.2 K') ∧
      0 < H.1.codeCond (CellConfig.label H.2 K') (CellConfig.label H.2 K)) ↔
    (K ≠ K' ∧ 0 < H.1.c K K' ∧ 0 < H.1.c K' K)
  rw [CellConfig.codeCond_of_some (CellConfig.slot_label H.2 K) (CellConfig.slot_label H.2 K'),
    CellConfig.codeCond_of_some (CellConfig.slot_label H.2 K') (CellConfig.slot_label H.2 K),
    (CellConfig.label_injective H.2).ne_iff]

/-- The labelling of the cells as a graph homomorphism into the code graph. -/
def labelHom : H.1.graph →g codeGraph H.1.code where
  toFun := CellConfig.label H.2
  map_rel' h := (codeGraph_adj_label_iff H _ _).2 h

theorem mem_range_label_of_codeGraph_adj (K : H.1.cells) (m : ℕ)
    (h : (codeGraph H.1.code).Adj (CellConfig.label H.2 K) m) :
    m ∈ range (CellConfig.label H.2) := by
  have hpos : 0 < H.1.codeCond (CellConfig.label H.2 K) m := h.2.1
  cases hm : H.1.slot m with
  | none =>
    rw [CellConfig.codeCond_of_none_right hm] at hpos
    exact absurd hpos (lt_irrefl 0)
  | some K' =>
    obtain ⟨K'', hK'', -⟩ := exists_label_eq_of_slot_eq_some H hm
    exact ⟨K'', hK''⟩

/-- **Separation by the pre-hit trace is the same for the cell walk and its label path.** -/
theorem graphSeparates_label_iff (ω : ℕ → H.1.cells) (I A : Set ℕ)
    (hA : A ⊆ range (CellConfig.label H.2)) :
    GraphSeparates H.1.graph (traceBefore id (CellConfig.label H.2 ⁻¹' I) ω)
        (CellConfig.label H.2 ⁻¹' A) (CellConfig.label H.2 ⁻¹' I) ↔
      GraphSeparates (codeGraph H.1.code)
        (traceBefore id I fun j => CellConfig.label H.2 (ω j)) A I := by
  rw [LatticeProb.traceBefore_map (CellConfig.label H.2) I ω]
  have h := graphSeparates_preimage_iff_of_embedding (labelHom H)
    (fun a b hab => (codeGraph_adj_label_iff H a b).1 hab)
    (fun a m ham => mem_range_label_of_codeGraph_adj H a m ham)
    (U := CellConfig.label H.2 '' traceBefore id (CellConfig.label H.2 ⁻¹' I) ω) (B := I) hA
  have h' : GraphSeparates H.1.graph (CellConfig.label H.2 ⁻¹'
        (CellConfig.label H.2 '' traceBefore id (CellConfig.label H.2 ⁻¹' I) ω))
        (CellConfig.label H.2 ⁻¹' A) (CellConfig.label H.2 ⁻¹' I) ↔
      GraphSeparates (codeGraph H.1.code)
        (CellConfig.label H.2 '' traceBefore id (CellConfig.label H.2 ⁻¹' I) ω) A I := h
  rw [preimage_image_eq _ (CellConfig.label_injective H.2)] at h'
  exact h'

theorem unitChart_exitPointFrom_scaledStepPath {ℓ : ℝ} (hℓ : 0 < ℓ) (c : Plane)
    (ω : ℕ → H.1.cells) :
    unitChart ℓ c (exitPointFrom (unitChart ℓ c ⁻¹' unitOpenParentBlock) 0
        (H.1.scaledStepPath (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) 1 ω)) =
      labelExitPoint ℓ c H (fun j => LatticeProb.CellConfigLabelTransition.cellLabel H (ω j)) := by
  have hfg : ∀ t, (LatticeProb.ConstantStepInterpolation.continuousPlanePath 1
      (fun j => unitChart ℓ c (InvarianceAssembly.lexMin (ω j : Cell)))) t =
      positiveSimilarity ℓ⁻¹ c
        (H.1.scaledStepPath (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) 1 ω t) := by
    intro t
    change LatticeProb.ConstantStepInterpolation.path 1
        (fun j => positiveSimilarity ℓ⁻¹ c (InvarianceAssembly.lexMin (ω j : Cell))) t =
      positiveSimilarity ℓ⁻¹ c (LatticeProb.ConstantStepInterpolation.path 1
        (fun n => (1 : ℝ) • InvarianceAssembly.lexMin (ω n : Cell)) t)
    simp only [one_smul]
    exact constantStepPath_positiveSimilarity ℓ⁻¹ c 1 _ t
  have h := exitPointFrom_positiveSimilarity (inv_pos.2 hℓ) c
    (unitChart ℓ c ⁻¹' unitOpenParentBlock) _ _ hfg
  have himg : positiveSimilarity ℓ⁻¹ c '' (unitChart ℓ c ⁻¹' unitOpenParentBlock) =
      unitOpenParentBlock := image_preimage_eq _ (surjective_unitChart hℓ c)
  rw [himg] at h
  simp only [labelExitPoint, slot_cellLabel, slotLexMin_some]
  exact h.symm

variable [Countable H.1.cells]

theorem walkLaw_map_cellLabel (K : H.1.cells) :
    (LatticeProb.CellConfigSRW.walkLaw H.1 H.2 K).map
      (fun p j => LatticeProb.CellConfigLabelTransition.cellLabel H (p j)) =
      pathKernel (H, CellConfig.label H.2 K) := by
  have hmap := LatticeProb.CellConfigLabelTransition.cellWalk_map_label H
    ((H.1.cellEquiv H.2).symm K)
  rw [Equiv.apply_symm_apply, CellConfig.cellEquiv_symm_val] at hmap
  exact hmap

theorem measurable_cellLabel_path :
    Measurable fun (p : ℕ → H.1.cells) j =>
      LatticeProb.CellConfigLabelTransition.cellLabel H (p j) :=
  Measurable.of_eval fun j =>
    (measurable_of_countable (LatticeProb.CellConfigLabelTransition.cellLabel H)).comp
      (measurable_pi_apply j)

/-- The exit law of the walk from `K`, in the chart, is the exit law of the labelled walk. -/
theorem map_unitChart_walkExitLaw_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (c : Plane) (K : H.1.cells) :
    (H.1.walkExitLaw (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell))
        (unitChart ℓ c ⁻¹' unitOpenParentBlock)
        (LatticeProb.CellConfigSRW.walkLaw H.1 H.2 K)).map (unitChart ℓ c) =
      (pathKernel (H, CellConfig.label H.2 K)).map (labelExitPoint ℓ c H) := by
  have hE : Measurable (labelExitPoint ℓ c H) := measurable_labelExitPoint_apply ℓ c H
  have hU : IsOpen (unitChart ℓ c ⁻¹' unitOpenParentBlock) :=
    isOpen_unitOpenParentBlock.preimage (continuous_unitChart ℓ c)
  have hX := CellConfig.measurable_exitPointFrom_scaledStepPath H.1
    (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) hU
  rw [CellConfig.walkExitLaw, Measure.map_map (continuous_unitChart ℓ c).measurable hX,
    ← walkLaw_map_cellLabel H K, Measure.map_map hE (measurable_cellLabel_path H)]
  congr 1
  funext ω
  exact unitChart_exitPointFrom_scaledStepPath H hℓ c ω

/-- The separation probability of the walk from `K` is that of the labelled walk. -/
theorem walkLaw_separation_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (c W : Plane) (η : ℝ) (K : H.1.cells) :
    LatticeProb.CellConfigSRW.walkLaw H.1 H.2 K {ω | GraphSeparates H.1.graph
        (traceBefore id {K : H.1.cells | (((K : Cell) : Set Plane) ∩
          frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty} ω)
        {K : H.1.cells | (((K : Cell) : Set Plane) ∩
          unitChart ℓ c ⁻¹' Metric.ball (unitChart ℓ c W) η).Nonempty}
        {K : H.1.cells | (((K : Cell) : Set Plane) ∩
          frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty}} =
      pathKernel (H, CellConfig.label H.2 K) (labelSeparationEvent η ℓ c H W) := by
  have hI : CellConfig.label H.2 ⁻¹' labelInnerFrontier ℓ c H =
      {K : H.1.cells | (((K : Cell) : Set Plane) ∩
        frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty} := by
    rw [frontier_preimage_unitChart hℓ c]
    exact preimage_label_setOf_slot H
      (fun K : Cell => ((K : Set Plane) ∩ unitChart ℓ c ⁻¹' frontier unitInnerBlock).Nonempty)
  have hA : CellConfig.label H.2 ⁻¹' labelNearStart η ℓ H W =
      {K : H.1.cells | (((K : Cell) : Set Plane) ∩
        unitChart ℓ c ⁻¹' Metric.ball (unitChart ℓ c W) η).Nonempty} := by
    have h := preimage_label_setOf_slot H (fun K : Cell => infDist W (K : Set Plane) < ℓ * η)
    refine h.trans ?_
    ext K
    exact (inter_preimage_ball_nonempty_iff hℓ c W η K).symm
  have hAsub : labelNearStart η ℓ H W ⊆ range (CellConfig.label H.2) :=
    setOf_slot_subset_range H (fun K : Cell => infDist W (K : Set Plane) < ℓ * η)
  have hset : {ω : ℕ → H.1.cells | GraphSeparates H.1.graph
        (traceBefore id {K : H.1.cells | (((K : Cell) : Set Plane) ∩
          frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty} ω)
        {K : H.1.cells | (((K : Cell) : Set Plane) ∩
          unitChart ℓ c ⁻¹' Metric.ball (unitChart ℓ c W) η).Nonempty}
        {K : H.1.cells | (((K : Cell) : Set Plane) ∩
          frontier (unitChart ℓ c ⁻¹' unitInnerBlock)).Nonempty}} =
      (fun (p : ℕ → H.1.cells) j => LatticeProb.CellConfigLabelTransition.cellLabel H (p j)) ⁻¹'
        labelSeparationEvent η ℓ c H W := by
    ext ω
    rw [← hI, ← hA]
    exact graphSeparates_label_iff H ω _ _ hAsub
  have hmeasS : MeasurableSet (labelSeparationEvent η ℓ c H W) := by
    have hpm : Measurable fun ω : ℕ → ℕ =>
        (((ℓ, c, H, W) : ℝ × Plane × GMSSpace × Plane), ω) :=
      measurable_const.prodMk measurable_id
    exact hpm (measurableSet_labelSeparationEvent η)
  rw [hset, ← Measure.map_apply (measurable_cellLabel_path H) hmeasS, walkLaw_map_cellLabel]

omit [Countable H.1.cells] in
theorem exists_codeCond_pos_iff (K : H.1.cells) :
    (∃ m, 0 < H.1.codeCond (CellConfig.label H.2 K) m) ↔ 0 < H.1.pi K := by
  constructor
  · rintro ⟨m, hm⟩
    cases hs : H.1.slot m with
    | none =>
      rw [CellConfig.codeCond_of_none_right hs] at hm
      exact absurd hm (lt_irrefl 0)
    | some K'' =>
      obtain ⟨K', -, rfl⟩ := exists_label_eq_of_slot_eq_some H hs
      rw [CellConfig.codeCond_of_some (CellConfig.slot_label H.2 K) hs] at hm
      exact LatticeProb.CellConfigWalk.pi_pos_of_adj H.2 (K' := K') hm
  · intro h
    refine by_contra fun hne => ?_
    have hle : ∀ K' : H.1.cells, H.1.c K K' ≤ 0 := fun K' => by
      rw [← CellConfig.codeCond_of_some (CellConfig.slot_label H.2 K)
        (CellConfig.slot_label H.2 K')]
      exact not_lt.1 fun hlt => hne ⟨_, hlt⟩
    exact absurd h (not_lt.2 (tsum_nonpos hle))

end Transfer

/-- **The label form of a good start**: some cell containing `W` has a label `n` with positive
total conductance, such that the exit law of the labelled walk from `n` in the chart is within `δ`
of the harmonic measure of `(-1, 2)²` seen from the image of `W`, and the labelled separation
event has probability at least `1 - δ`. -/
def GoodStartLabel (target : AnisotropicBrownianTarget) (δ η ℓ : ℝ) (c : Plane) (H : GMSSpace)
    (W : Plane) : Prop :=
  ∃ n : ℕ, (∃ K : Cell, H.1.slot n = some K ∧ W ∈ (K : Set Plane)) ∧
    (∃ m, 0 < H.1.codeCond n m) ∧
    levyProkhorovEDist ((pathKernel (H, n)).map (labelExitPoint ℓ c H))
        (euclideanHarmonicMeasure target unitOpenParentBlock (unitChart ℓ c W)) <
      ENNReal.ofReal δ ∧
    1 - δ ≤ (pathKernel (H, n) (labelSeparationEvent η ℓ c H W)).toReal

/-- **A good start in the chart of a square of positive side is a good start of the labelled
walk.** -/
theorem goodStartAt_iff_goodStartLabel (H : GMSSpace) (target : AnisotropicBrownianTarget)
    {δ η ℓ : ℝ} (hℓ : 0 < ℓ) (c W : Plane) :
    H.1.GoodStartAt target δ η ℓ c W ↔ GoodStartLabel target δ η ℓ c H W := by
  have : Countable H.1.cells :=
    LatticeProb.CellConfigWalk.countable_cells_of_locallyFinite H.2.locallyFinite
  constructor
  · rintro ⟨K, hWK, Q, hQ, hexit, hsep⟩
    have hpi : 0 < H.1.pi K := LatticeProb.CellConfigSRW.pi_pos_of_isSRWLaw H.1 H.2 hQ
    have hQeq : Q = LatticeProb.CellConfigSRW.walkLaw H.1 H.2 K :=
      LatticeProb.CellConfigSRW.eq_walkLaw_of_isSRWLaw H.1 H.2 hQ
    subst hQeq
    refine ⟨CellConfig.label H.2 K, ⟨K, CellConfig.slot_label H.2 K, hWK⟩,
      (exists_codeCond_pos_iff H K).2 hpi, ?_, ?_⟩
    · rw [← map_unitChart_walkExitLaw_eq H hℓ c K,
        ← map_unitChart_euclideanHarmonicMeasure target hℓ c W]
      exact hexit
    · rw [← walkLaw_separation_eq H hℓ c W η K]
      exact hsep
  · rintro ⟨n, ⟨K, hn, hWK⟩, hpos, hexit, hsep⟩
    obtain ⟨K', rfl, rfl⟩ := exists_label_eq_of_slot_eq_some H hn
    have hpi : 0 < H.1.pi K' := (exists_codeCond_pos_iff H K').1 hpos
    refine ⟨K', hWK, LatticeProb.CellConfigSRW.walkLaw H.1 H.2 K',
      LatticeProb.CellConfigSRW.isSRWLaw_walkLaw H.1 H.2 hpi, ?_, ?_⟩
    · rw [map_unitChart_walkExitLaw_eq H hℓ c K', map_unitChart_euclideanHarmonicMeasure target hℓ c W]
      exact hexit
    · rw [walkLaw_separation_eq H hℓ c W η K']
      exact hsep

/-- **The label form of a good start is Borel** in the side, the corner, the configuration and the
starting point. -/
theorem measurableSet_goodStartLabel (target : AnisotropicBrownianTarget) (δ η : ℝ) :
    MeasurableSet {y : ℝ × Plane × GMSSpace × Plane |
      GoodStartLabel target δ η y.1 y.2.1 y.2.2.1 y.2.2.2} := by
  have hl : Measurable fun y : ℝ × Plane × GMSSpace × Plane => y.1 := measurable_fst
  have hc : Measurable fun y : ℝ × Plane × GMSSpace × Plane => y.2.1 :=
    measurable_fst.comp measurable_snd
  have hH : Measurable fun y : ℝ × Plane × GMSSpace × Plane => y.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hW : Measurable fun y : ℝ × Plane × GMSSpace × Plane => y.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hPmem : MeasurableSet {p : (ℝ × Plane × GMSSpace × Plane) × Cell |
      p.1.2.2.2 ∈ (p.2 : Set Plane)} := by
    have heq : {p : (ℝ × Plane × GMSSpace × Plane) × Cell | p.1.2.2.2 ∈ (p.2 : Set Plane)} =
        (fun p : (ℝ × Plane × GMSSpace × Plane) × Cell => infDist p.1.2.2.2 (p.2 : Set Plane)) ⁻¹'
          {0} := by
      ext p
      exact p.2.isCompact.isClosed.mem_iff_infDist_zero p.2.nonempty
    rw [heq]
    exact (measurable_infDist_cell_comp (hW.comp measurable_fst) measurable_snd)
      (measurableSet_singleton 0)
  have hmem : ∀ n : ℕ, Measurable fun y : ℝ × Plane × GMSSpace × Plane =>
      ∃ K : Cell, y.2.2.1.1.slot n = some K ∧ y.2.2.2 ∈ (K : Set Plane) := fun n =>
    measurable_exists_slot hPmem ((ReflectedGMS.GMS.measurable_slot n).comp hH)
  have hpos : ∀ n : ℕ, Measurable fun y : ℝ × Plane × GMSSpace × Plane =>
      ∃ m, 0 < y.2.2.1.1.codeCond n m := fun n => Measurable.exists fun m =>
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const
      ((ReflectedGMS.GMS.measurable_codeCond n m).comp hH))
  have hexit : ∀ n : ℕ, Measurable fun y : ℝ × Plane × GMSSpace × Plane =>
      levyProkhorovEDist ((pathKernel (y.2.2.1, n)).map (labelExitPoint y.1 y.2.1 y.2.2.1))
        (euclideanHarmonicMeasure target unitOpenParentBlock (unitChart y.1 y.2.1 y.2.2.2)) <
      ENNReal.ofReal δ := by
    intro n
    have hμ : Measurable fun y : ℝ × Plane × GMSSpace × Plane =>
        (pathKernel (y.2.2.1, n)).map (labelExitPoint y.1 y.2.1 y.2.2.1) := by
      have h := (measurable_labelExitLaw n).comp (hl.prodMk (hc.prodMk hH))
      exact h
    have hν : Measurable fun y : ℝ × Plane × GMSSpace × Plane =>
        euclideanHarmonicMeasure target unitOpenParentBlock (unitChart y.1 y.2.1 y.2.2.2) := by
      have h := (measurable_euclideanHarmonicMeasure target isOpen_unitOpenParentBlock).comp
        (measurable_unitChart hl hc hW)
      exact h
    have hμP : ∀ y : ℝ × Plane × GMSSpace × Plane,
        IsProbabilityMeasure ((pathKernel (y.2.2.1, n)).map (labelExitPoint y.1 y.2.1 y.2.2.1)) :=
      fun y => (Measure.isProbabilityMeasure_map_iff
        (measurable_labelExitPoint_apply y.1 y.2.1 y.2.2.1).aemeasurable).2 inferInstance
    have hνP : ∀ y : ℝ × Plane × GMSSpace × Plane, IsProbabilityMeasure
        (euclideanHarmonicMeasure target unitOpenParentBlock (unitChart y.1 y.2.1 y.2.2.2)) :=
      fun y => isProbabilityMeasure_euclideanHarmonicMeasure target isOpen_unitOpenParentBlock _
    exact measurableSet_setOfPred.1 (measurableSet_levyProkhorovEDist_lt hμ hν hμP hνP δ)
  have hsep : ∀ n : ℕ, Measurable fun y : ℝ × Plane × GMSSpace × Plane =>
      1 - δ ≤ (pathKernel (y.2.2.1, n)
        (labelSeparationEvent η y.1 y.2.1 y.2.2.1 y.2.2.2)).toReal := by
    intro n
    have hk : Measurable fun y : ℝ × Plane × GMSSpace × Plane =>
        pathKernel (y.2.2.1, n) (labelSeparationEvent η y.1 y.2.1 y.2.2.1 y.2.2.2) := by
      have h := Kernel.measurable_kernel_prodMk_left
        (κ := pathKernel.comap (fun y : ℝ × Plane × GMSSpace × Plane => (y.2.2.1, n))
          (hH.prodMk measurable_const)) (measurableSet_labelSeparationEvent η)
      exact h
    exact measurableSet_setOfPred.1 (measurableSet_le measurable_const hk.ennreal_toReal)
  unfold GoodStartLabel
  exact measurableSet_setOfPred.2 (Measurable.exists fun n =>
    (hmem n).and ((hpos n).and ((hexit n).and (hsep n))))

/-- A good-start event of a square `[a, a + ℓ] × [b, b + ℓ]` is a good start in its chart, with
`ℓ > 0`. -/
theorem goodStartEvent_cornerSquare_iff (target : AnisotropicBrownianTarget) (δ η a b ℓ : ℝ)
    (H : GMSSpace) (w : ℂ) :
    goodStartEvent target δ η (cornerSquare a b ℓ) H w ↔
      0 < ℓ ∧ H.1.GoodStartAt target δ η ℓ (planeCoord ((a : ℂ) + b * Complex.I))
        (planeCoord w) := by
  constructor
  · rintro ⟨c, ℓ', hℓ', hS, hG⟩
    have hc : c ∈ cornerSquare a b ℓ := by
      rw [hS]
      exact mem_cornerSquare.2 ⟨le_rfl, by linarith, le_rfl, by linarith⟩
    have hℓ0 : 0 ≤ ℓ := by
      obtain ⟨h1, h2, -, -⟩ := mem_cornerSquare.1 hc
      linarith
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_cornerSquare_eq hℓ0 hℓ'.le hS
    refine ⟨hℓ', ?_⟩
    rw [Complex.re_add_im c]
    exact hG
  · rintro ⟨hℓ, hG⟩
    refine ⟨(a : ℂ) + b * Complex.I, ℓ, hℓ, ?_, hG⟩
    simp

/-- **The good-start events are Borel** (the hypothesis `hmeas` of `lemma3_14_lexMin`): for every
accuracy `δ` and disconnection radius `η`, the set of corner coordinates, configurations and
starting points `(a, b, ℓ, H, w)` such that `w` is a good start for the square
`[a, a + ℓ] × [b, b + ℓ]` is measurable. Written proof: "Uniform starting points for the GMS
invariance principle", section "The good-start event and the almost-sure fraction". -/
theorem measurableSet_goodStartEvent (target : AnisotropicBrownianTarget) (δ η : ℝ) :
    MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      goodStartEvent target δ η (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2} := by
  have hg : Measurable fun p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ =>
      ((p.1.2.2, planeCoord ((p.1.1 : ℂ) + p.1.2.1 * Complex.I), p.2.1, planeCoord p.2.2) :
        ℝ × Plane × GMSSpace × Plane) := by
    refine (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      (Measurable.prodMk ?_ ((measurable_fst.comp measurable_snd).prodMk ?_))
    · exact planeCoord.continuous.measurable.comp
        ((Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).add
          ((Complex.measurable_ofReal.comp
            (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul_const _))
    · exact planeCoord.continuous.measurable.comp (measurable_snd.comp measurable_snd)
  have heq : {p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      goodStartEvent target δ η (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2} =
      (fun p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ =>
        ((p.1.2.2, planeCoord ((p.1.1 : ℂ) + p.1.2.1 * Complex.I), p.2.1, planeCoord p.2.2) :
          ℝ × Plane × GMSSpace × Plane)) ⁻¹'
        ({y | 0 < y.1} ∩ {y | GoodStartLabel target δ η y.1 y.2.1 y.2.2.1 y.2.2.2}) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff]
    rw [goodStartEvent_cornerSquare_iff]
    exact and_congr_right fun hℓ => goodStartAt_iff_goodStartLabel p.2.1 target hℓ _ _
  rw [heq]
  exact hg ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_goodStartLabel target δ η))

end

end ReflectedGMS.GMS
