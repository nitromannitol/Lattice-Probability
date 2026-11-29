import LatticeProb.Walk.ReflectedGMS.GMS.GoodStartMeasurable
import LatticeProb.Walk.ReflectedGMS.GMS.ValidCodeSet
import LatticeProb.Walk.ReflectedGMS.GMS.WalkSRWLaw
import LatticeProb.Prob.CellConfigurations.CellConfigLabelComparison
import LatticeProb.Prob.CellConfigurations.CellConfigWalkMeasurable

/-!
# The timed walk of GMS read off the labels of the cells

The continuous-time walk of Gwynne–Miller–Sheffield (arXiv:1807.07515, Theorem 1.16) spends the
time `Area(H)/π(H)` in each cell `H` it visits. Interpolated linearly through the lexicographic
minima `p(H)` of the cells and rescaled, `t ↦ ε X_{t/ε²}`, it is a random continuous path. This
module reads it off the labelled code of the configuration: the holding time and the point of the
cell with label `k` are Borel functions of the configuration, so the rescaled timed path of a label
sequence is jointly Borel in the configuration and the label sequence, and its law under the
labelled path kernel is a Borel function of the configuration, the starting label and any Borel
parameters. Under the walk law from a cell it is the law of `interpolatedWalk` for the lexicographic
minima (`pathKernel_map_labelTimedPath`).

This is the measurability of the good-start test of the written proof of the uniform-start step of
GMS Theorem 3.10 ("Uniform starting points for the GMS invariance principle", section "The
good-start event and the almost-sure fraction": "Integration against the resulting infinite path
kernel, the holding-time sums, interpolation, and translation and rescaling are Borel").
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.CellConfigLabelTransition

/-! ### Holding times and points of the labels -/

/-- The holding time `Area(H)/π(H)` of the cell with label `k`. -/
noncomputable def labelHolding (H : GMSSpace) (k : ℕ) : ℝ :=
  (volume (ValidCodeSet.slotCell (codeMap H) k : Set Plane)).toReal / rowTotal H k

/-- The point of the cell with label `k`: its lexicographic minimum. -/
noncomputable def labelPoint (H : GMSSpace) (k : ℕ) : Plane :=
  InvarianceAssembly.slotLexMin (H.1.slot k)

/-- The time of the `n`-th jump of the walk with label sequence `ω`. -/
noncomputable def labelJumpTime (H : GMSSpace) (ω : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, labelHolding H (ω k)

/-- The number of jumps completed by time `t`. -/
noncomputable def labelJumpCount (H : GMSSpace) (ω : ℕ → ℕ) (t : ℝ) : ℕ :=
  sSup {n | labelJumpTime H ω n ≤ t}

/-- The linear interpolation of the walk with label sequence `ω` through the points of the labels. -/
noncomputable def labelInterpolatedPath (H : GMSSpace) (ω : ℕ → ℕ) (s : ℝ) : Plane :=
  labelPoint H (ω (labelJumpCount H ω s)) +
    ((s - labelJumpTime H ω (labelJumpCount H ω s)) / labelHolding H (ω (labelJumpCount H ω s))) •
      (labelPoint H (ω (labelJumpCount H ω s + 1)) - labelPoint H (ω (labelJumpCount H ω s)))

theorem labelHolding_cellLabel (H : GMSSpace) (K : H.1.cells) :
    labelHolding H (cellLabel H K) = H.1.holding K := by
  have hv : rowTotal H (cellLabel H K) = H.1.pi K := by
    have h := rowTotal_eq_pi H ((H.1.cellEquiv H.2).symm K)
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hs : ValidCodeSet.slotCell (codeMap H) (cellLabel H K) = (K : Cell) :=
    ValidCodeSet.slotCell_of_eq_some (slot_cellLabel H K)
  rw [labelHolding, hs, hv]
  rfl

theorem labelPoint_cellLabel (H : GMSSpace) (K : H.1.cells) :
    labelPoint H (cellLabel H K) = InvarianceAssembly.lexMin (K : Cell) := by
  rw [labelPoint, slot_cellLabel, slotLexMin_some]

theorem labelJumpTime_cellLabel (H : GMSSpace) (ω : ℕ → H.1.cells) (n : ℕ) :
    labelJumpTime H (fun j => cellLabel H (ω j)) n = H.1.jumpTime ω n := by
  simp only [labelJumpTime, CellConfig.jumpTime, labelHolding_cellLabel]

theorem labelJumpCount_cellLabel (H : GMSSpace) (ω : ℕ → H.1.cells) (t : ℝ) :
    labelJumpCount H (fun j => cellLabel H (ω j)) t = H.1.jumpCount ω t := by
  simp only [labelJumpCount, CellConfig.jumpCount, labelJumpTime_cellLabel]

theorem labelInterpolatedPath_cellLabel (H : GMSSpace) (ω : ℕ → H.1.cells) (s : ℝ) :
    labelInterpolatedPath H (fun j => cellLabel H (ω j)) s =
      H.1.interpolatedPath (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ω s := by
  simp only [labelInterpolatedPath, CellConfig.interpolatedPath, labelJumpCount_cellLabel,
    labelJumpTime_cellLabel, labelHolding_cellLabel, labelPoint_cellLabel]

theorem exists_cellLabel_eq {H : GMSSpace} {k : ℕ} (h : (H.1.slot k).isSome = true) :
    ∃ K : H.1.cells, cellLabel H K = k := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨K', hK', -⟩ := exists_label_eq_of_slot_eq_some H hK
  exact ⟨K', hK'⟩

/-! ### Regular label sequences and the rescaled timed path -/

/-- A label sequence is regular for `H` if the holding times of all cells of `H` are positive, all
its labels are labels of cells, and its jump times are unbounded. -/
def LabelRegular (H : GMSSpace) (ω : ℕ → ℕ) : Prop :=
  (∀ k, (H.1.slot k).isSome = true → 0 < labelHolding H k) ∧
    (∀ n, (H.1.slot (ω n)).isSome = true) ∧ ∀ N : ℕ, ∃ n, (N : ℝ) < labelJumpTime H ω n

theorem labelRegular_cellLabel {H : GMSSpace} (hpos : ∀ K : H.1.cells, 0 < H.1.holding K)
    {ω : ℕ → H.1.cells} (hω : H.1.JumpTimesUnbounded ω) :
    LabelRegular H (fun j => cellLabel H (ω j)) := by
  refine ⟨fun k hk => ?_, fun n => ?_, fun N => ?_⟩
  · obtain ⟨K, rfl⟩ := exists_cellLabel_eq hk
    rw [labelHolding_cellLabel]
    exact hpos K
  · rw [slot_cellLabel]
    rfl
  · obtain ⟨n, hn⟩ := hω N
    refine ⟨n, ?_⟩
    rw [labelJumpTime_cellLabel]
    exact hn

theorem continuous_labelInterpolatedPath {H : GMSSpace} {ω : ℕ → ℕ} (h : LabelRegular H ω) :
    Continuous (labelInterpolatedPath H ω) := by
  choose ω' hω' using fun n => exists_cellLabel_eq (h.2.1 n)
  have hω : ω = fun j => cellLabel H (ω' j) := funext fun j => (hω' j).symm
  have hpos : ∀ K : H.1.cells, 0 < H.1.holding K := fun K => by
    rw [← labelHolding_cellLabel]
    refine h.1 _ ?_
    rw [slot_cellLabel]
    rfl
  have hunb : H.1.JumpTimesUnbounded ω' := fun N => by
    obtain ⟨n, hn⟩ := h.2.2 N
    refine ⟨n, ?_⟩
    rw [← labelJumpTime_cellLabel, ← hω]
    exact hn
  have hc := CellConfig.continuous_interpolatedPath (H := H.1)
    (p := fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) hpos hunb
  have heq : labelInterpolatedPath H ω =
      H.1.interpolatedPath (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ω' := by
    rw [hω]
    exact funext (labelInterpolatedPath_cellLabel H ω')
  rw [heq]
  exact hc

/-- **The rescaled timed walk** `t ↦ ε X_{t/ε²}` of the label sequence `ω`, interpolated through
the points of the labels (the constant path `0` if `ω` is not regular). -/
noncomputable def labelTimedPath (ε : ℝ≥0) (H : GMSSpace) (ω : ℕ → ℕ) :
    BouRabeeGwynne.BrownianPath 2 :=
  open Classical in
  if h : LabelRegular H ω then
    ⟨fun t : ℝ≥0 => (ε : ℝ) • labelInterpolatedPath H ω ((t : ℝ) / (ε : ℝ) ^ 2),
      ((continuous_labelInterpolatedPath h).comp
        (NNReal.continuous_coe.div_const ((ε : ℝ) ^ 2))).const_smul (ε : ℝ)⟩
  else 0

theorem coe_labelTimedPath {ε : ℝ≥0} {H : GMSSpace} {ω : ℕ → ℕ} (h : LabelRegular H ω) :
    (labelTimedPath ε H ω : ℝ≥0 → Plane) =
      fun t : ℝ≥0 => (ε : ℝ) • labelInterpolatedPath H ω ((t : ℝ) / (ε : ℝ) ^ 2) := by
  unfold labelTimedPath
  split_ifs
  rfl

theorem labelTimedPath_of_not {ε : ℝ≥0} {H : GMSSpace} {ω : ℕ → ℕ} (h : ¬ LabelRegular H ω) :
    labelTimedPath ε H ω = 0 := by
  unfold labelTimedPath
  split_ifs
  rfl

/-- On a configuration with positive holding times, the rescaled timed path of the labels of an
unexploded cell path is the rescaled interpolated walk through the lexicographic minima. -/
theorem labelTimedPath_cellLabel {H : GMSSpace} (hpos : ∀ K : H.1.cells, 0 < H.1.holding K)
    {ω : ℕ → H.1.cells} (hω : H.1.JumpTimesUnbounded ω) (ε : ℝ≥0) :
    labelTimedPath ε H (fun j => cellLabel H (ω j)) =
      H.1.interpolatedWalk (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε ω := by
  apply ContinuousMap.coe_injective
  rw [coe_labelTimedPath (labelRegular_cellLabel hpos hω), CellConfig.coe_interpolatedWalk hpos hω]
  funext t
  rw [labelInterpolatedPath_cellLabel]

/-! ### Measurability -/

theorem measurable_labelHolding (k : ℕ) : Measurable fun H : GMSSpace => labelHolding H k := by
  have hv : Measurable fun H : GMSSpace =>
      volume (ValidCodeSet.slotCell (codeMap H) k : Set Plane) := by
    have h := (ValidCodeSet.measurable_volume_slotCell_inter k k).comp measurable_codeMap
    simp only [Function.comp_def, Set.inter_self] at h
    exact h
  exact hv.ennreal_toReal.div (measurable_rowTotal k)

theorem measurable_labelHolding_apply (n : ℕ) :
    Measurable fun z : GMSSpace × (ℕ → ℕ) => labelHolding z.1 (z.2 n) :=
  measurable_comp_nat ((measurable_pi_apply n).comp measurable_snd)
    (F := fun k (z : GMSSpace × (ℕ → ℕ)) => labelHolding z.1 k) fun k => (measurable_labelHolding k).comp measurable_fst

theorem measurable_labelPoint (k : ℕ) : Measurable fun H : GMSSpace => labelPoint H k :=
  InvarianceAssembly.measurable_slotLexMin.comp (ReflectedGMS.GMS.measurable_slot k)

theorem measurable_labelPoint_apply (n : ℕ) :
    Measurable fun z : GMSSpace × (ℕ → ℕ) => labelPoint z.1 (z.2 n) :=
  measurable_comp_nat ((measurable_pi_apply n).comp measurable_snd)
    (F := fun k (z : GMSSpace × (ℕ → ℕ)) => labelPoint z.1 k) fun k => (measurable_labelPoint k).comp measurable_fst

theorem measurable_labelJumpTime (n : ℕ) :
    Measurable fun z : GMSSpace × (ℕ → ℕ) => labelJumpTime z.1 z.2 n := by
  unfold labelJumpTime
  exact Finset.measurable_fun_sum _ fun k _ => measurable_labelHolding_apply k

theorem measurable_labelJumpCount (t : ℝ) :
    Measurable fun z : GMSSpace × (ℕ → ℕ) => labelJumpCount z.1 z.2 t := by
  have hB : ∀ n, Measurable fun z : GMSSpace × (ℕ → ℕ) => labelJumpTime z.1 z.2 n ≤ t := fun n =>
    measurableSet_setOfPred.1 (measurableSet_le (measurable_labelJumpTime n) measurable_const)
  refine measurable_to_countable' fun m => ?_
  have hset : (fun z : GMSSpace × (ℕ → ℕ) => labelJumpCount z.1 z.2 t) ⁻¹' {m} =
      {z | (labelJumpTime z.1 z.2 m ≤ t ∧ ∀ n, m < n → ¬ labelJumpTime z.1 z.2 n ≤ t) ∨
        (m = 0 ∧ ((∀ N, ∃ n, N < n ∧ labelJumpTime z.1 z.2 n ≤ t) ∨
          ∀ n, ¬ labelJumpTime z.1 z.2 n ≤ t))} := by
    ext z
    exact nat_sSup_eq_iff {n | labelJumpTime z.1 z.2 n ≤ t} m
  rw [hset]
  refine measurableSet_setOfPred.2 ?_
  exact ((hB m).and (Measurable.forall fun n => measurable_const.imp (hB n).not)).or
    (measurable_const.and ((Measurable.forall fun N => Measurable.exists fun n =>
      measurable_const.and (hB n)).or (Measurable.forall fun n => (hB n).not)))

theorem measurable_labelInterpolatedPath (s : ℝ) :
    Measurable fun z : GMSSpace × (ℕ → ℕ) => labelInterpolatedPath z.1 z.2 s :=
  measurable_comp_nat (measurable_labelJumpCount s)
    (F := fun m z => labelPoint z.1 (z.2 m) +
      ((s - labelJumpTime z.1 z.2 m) / labelHolding z.1 (z.2 m)) •
        (labelPoint z.1 (z.2 (m + 1)) - labelPoint z.1 (z.2 m)))
    fun m => (measurable_labelPoint_apply m).add
      (((measurable_const.sub (measurable_labelJumpTime m)).div
        (measurable_labelHolding_apply m)).smul
          ((measurable_labelPoint_apply (m + 1)).sub (measurable_labelPoint_apply m)))

theorem measurableSet_labelRegular :
    MeasurableSet {z : GMSSpace × (ℕ → ℕ) | LabelRegular z.1 z.2} := by
  have hsome : ∀ k, Measurable fun H : GMSSpace => (H.1.slot k).isSome = true := fun k =>
    measurableSet_setOfPred.1 ((ReflectedGMS.GMS.measurable_slot k) Spatial.measurableSet_slotIsSome)
  refine measurableSet_setOfPred.2 ?_
  refine (Measurable.forall fun k => ((hsome k).comp measurable_fst).imp
    (measurableSet_setOfPred.1 (measurableSet_lt measurable_const
      ((measurable_labelHolding k).comp measurable_fst)))).and
    ((Measurable.forall fun n => ?_).and (Measurable.forall fun N => Measurable.exists fun n =>
      measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_labelJumpTime n))))
  exact measurable_comp_nat ((measurable_pi_apply n).comp measurable_snd)
    (F := fun k (z : GMSSpace × (ℕ → ℕ)) => (z.1.1.slot k).isSome = true) fun k => (hsome k).comp measurable_fst

/-- **The rescaled timed path is jointly Borel** in the configuration and the label sequence. -/
theorem measurable_labelTimedPath (ε : ℝ≥0) :
    Measurable fun z : GMSSpace × (ℕ → ℕ) => labelTimedPath ε z.1 z.2 := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hfun : (fun z : GMSSpace × (ℕ → ℕ) => labelTimedPath ε z.1 z.2 t) =
      {z : GMSSpace × (ℕ → ℕ) | LabelRegular z.1 z.2}.piecewise
        (fun z => (ε : ℝ) • labelInterpolatedPath z.1 z.2 ((t : ℝ) / (ε : ℝ) ^ 2))
        (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ {z : GMSSpace × (ℕ → ℕ) | LabelRegular z.1 z.2}
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]
      exact congrFun (coe_labelTimedPath hz) t
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, labelTimedPath_of_not hz]
      rfl
  have hm : Measurable fun z : GMSSpace × (ℕ → ℕ) =>
      (ε : ℝ) • labelInterpolatedPath z.1 z.2 ((t : ℝ) / (ε : ℝ) ^ 2) :=
    (measurable_labelInterpolatedPath ((t : ℝ) / (ε : ℝ) ^ 2)).const_smul (ε : ℝ)
  rw [hfun]
  exact Measurable.piecewise measurableSet_labelRegular hm measurable_const

/-- **Laws under the labelled path kernel depend measurably on the parameters**: for a Borel map
`g` of the parameters and the label sequence, the image of the labelled path kernel at a Borel
function of the parameters is a Borel function of the parameters. -/
theorem measurable_map_pathKernel {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {a : Y → GMSSpace × ℕ} (ha : Measurable a) {g : Y × (ℕ → ℕ) → X} (hg : Measurable g) :
    Measurable fun y => (pathKernel (a y)).map (fun ω => g (y, ω)) := by
  let κ : Kernel Y (ℕ → ℕ) := pathKernel.comap a ha
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hT : MeasurableSet {z : Y × (ℕ → ℕ) | g z ∈ s} := hg hs
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) hT
  convert h using 1
  funext y
  have hgy : Measurable fun ω => g (y, ω) := hg.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hgy hs]
  rfl

/-! ### The law of the timed path -/

/-- **The law of the rescaled timed walk from a cell, read off the labels**: on a recurrent
configuration with positive holding times, the image of the labelled path kernel at the label of
`K` under `labelTimedPath ε H` is the law of the rescaled interpolated walk through the
lexicographic minima, started from `K`. -/
theorem pathKernel_map_labelTimedPath (H : GMSSpace) [Countable H.1.cells]
    (hpos : ∀ K : H.1.cells, 0 < H.1.holding K) (hrec : H.1.Recurrent) (K : H.1.cells)
    (ε : ℝ≥0) :
    (pathKernel (H, CellConfig.label H.2 K)).map (labelTimedPath ε H) =
      (CellConfigSRW.walkLaw H.1 H.2 K).map
        (H.1.interpolatedWalk (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell)) ε) := by
  have hpi : 0 < H.1.pi K := by
    have h := hpos K
    rw [CellConfig.holding] at h
    rcases div_pos_iff.1 h with h' | h'
    · exact h'.2
    · exact absurd h'.1 (not_lt.2 ENNReal.toReal_nonneg)
  have hQ := CellConfigSRW.isSRWLaw_walkLaw H.1 H.2 hpi
  have hT : Measurable (labelTimedPath ε H) :=
    (measurable_labelTimedPath ε).comp (measurable_const.prodMk measurable_id)
  rw [← walkLaw_map_cellLabel H K, Measure.map_map hT (measurable_cellLabel_path H)]
  refine Measure.map_congr ?_
  filter_upwards [CellConfigWalk.ae_jumpTimesUnbounded_of_recurrent hrec hpos hQ] with ω hω
  exact labelTimedPath_cellLabel hpos hω ε

end ReflectedGMS.GMS
