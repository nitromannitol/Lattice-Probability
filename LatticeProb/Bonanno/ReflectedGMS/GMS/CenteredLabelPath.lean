import LatticeProb.Bonanno.ReflectedGMS.GMS.LabelTimedPath
import LatticeProb.Bonanno.ReflectedGMS.Spatial.NullBoundaryRoots

/-!
# The centred timed walk of GMS: joint measurability and covariance under similarities

For the continuous-time walk `X` of Gwynne–Miller–Sheffield (arXiv:1807.07515, Theorem 1.16),
interpolated linearly through the lexicographic minima `p(H)` of the cells, this module studies the
centred rescaled path `t ↦ ε (X_{t/ε²} - p(X_0))`, read off the labels of the cells
(`centeredLabelPath`). It is jointly Borel in the mesh `ε`, the configuration and the label
sequence (`measurable_centeredLabelPath`), and it is unchanged when the configuration is mapped by a
positive similarity `z ↦ s (z - u)` and the mesh is divided by `s` (`centeredLabelPath_relabel`):
the holding times `Area(H)/π(H)` are multiplied by `s²` (`CellConfig.holding_relabel`), so the
interpolated walk of the image is the image of the interpolated walk at time `t / s²`
(`CellConfig.interpolatedPath_relabel`).

This is the step "Thus `D_R(H_z)` is jointly Borel and invariant under simultaneous translation and
positive dilation, with `R` dilated as well" of the written proof of the uniform-start step of GMS
Theorem 3.10 ("Uniform starting points for the GMS invariance principle", section "The good-start
event and the almost-sure fraction").
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.CellConfigLabelTransition

/-! ### Joint measurability in the time -/

theorem measurable_labelJumpCount_joint :
    Measurable fun y : (GMSSpace × (ℕ → ℕ)) × ℝ => labelJumpCount y.1.1 y.1.2 y.2 := by
  have hB : ∀ n, Measurable fun y : (GMSSpace × (ℕ → ℕ)) × ℝ =>
      labelJumpTime y.1.1 y.1.2 n ≤ y.2 := fun n =>
    measurableSet_setOfPred.1
      (measurableSet_le ((measurable_labelJumpTime n).comp measurable_fst) measurable_snd)
  refine measurable_to_countable' fun m => ?_
  have hset : (fun y : (GMSSpace × (ℕ → ℕ)) × ℝ => labelJumpCount y.1.1 y.1.2 y.2) ⁻¹' {m} =
      {y | (labelJumpTime y.1.1 y.1.2 m ≤ y.2 ∧
          ∀ n, m < n → ¬ labelJumpTime y.1.1 y.1.2 n ≤ y.2) ∨
        (m = 0 ∧ ((∀ N, ∃ n, N < n ∧ labelJumpTime y.1.1 y.1.2 n ≤ y.2) ∨
          ∀ n, ¬ labelJumpTime y.1.1 y.1.2 n ≤ y.2))} := by
    ext y
    exact nat_sSup_eq_iff {n | labelJumpTime y.1.1 y.1.2 n ≤ y.2} m
  rw [hset]
  refine measurableSet_setOfPred.2 ?_
  exact ((hB m).and (Measurable.forall fun n => measurable_const.imp (hB n).not)).or
    (measurable_const.and ((Measurable.forall fun N => Measurable.exists fun n =>
      measurable_const.and (hB n)).or (Measurable.forall fun n => (hB n).not)))

theorem measurable_labelInterpolatedPath_joint :
    Measurable fun y : (GMSSpace × (ℕ → ℕ)) × ℝ => labelInterpolatedPath y.1.1 y.1.2 y.2 := by
  have hP : ∀ m, Measurable fun y : (GMSSpace × (ℕ → ℕ)) × ℝ => labelPoint y.1.1 (y.1.2 m) :=
    fun m => (measurable_labelPoint_apply m).comp measurable_fst
  have hT : ∀ m, Measurable fun y : (GMSSpace × (ℕ → ℕ)) × ℝ => labelJumpTime y.1.1 y.1.2 m :=
    fun m => (measurable_labelJumpTime m).comp measurable_fst
  have hh : ∀ m, Measurable fun y : (GMSSpace × (ℕ → ℕ)) × ℝ => labelHolding y.1.1 (y.1.2 m) :=
    fun m => (measurable_labelHolding_apply m).comp measurable_fst
  exact measurable_comp_nat measurable_labelJumpCount_joint
    (F := fun m (y : (GMSSpace × (ℕ → ℕ)) × ℝ) => labelPoint y.1.1 (y.1.2 m) +
      ((y.2 - labelJumpTime y.1.1 y.1.2 m) / labelHolding y.1.1 (y.1.2 m)) •
        (labelPoint y.1.1 (y.1.2 (m + 1)) - labelPoint y.1.1 (y.1.2 m)))
    fun m => (hP m).add (((measurable_snd.sub (hT m)).div (hh m)).smul ((hP (m + 1)).sub (hP m)))

/-! ### The centred rescaled timed path -/

/-- **The centred rescaled timed walk** `t ↦ ε (X_{t/ε²} - p(X_0))` of the label sequence `ω`,
interpolated through the points of the labels (the constant path `0` if `ω` is not regular). -/
noncomputable def centeredLabelPath (ε : ℝ≥0) (H : GMSSpace) (ω : ℕ → ℕ) :
    BouRabeeGwynne.BrownianPath 2 :=
  open Classical in
  if h : LabelRegular H ω then
    ⟨fun t : ℝ≥0 => (ε : ℝ) •
        (labelInterpolatedPath H ω ((t : ℝ) / (ε : ℝ) ^ 2) - labelPoint H (ω 0)),
      (((continuous_labelInterpolatedPath h).comp
        (NNReal.continuous_coe.div_const ((ε : ℝ) ^ 2))).sub continuous_const).const_smul (ε : ℝ)⟩
  else 0

theorem coe_centeredLabelPath {ε : ℝ≥0} {H : GMSSpace} {ω : ℕ → ℕ} (h : LabelRegular H ω) :
    (centeredLabelPath ε H ω : ℝ≥0 → Plane) =
      fun t : ℝ≥0 => (ε : ℝ) •
        (labelInterpolatedPath H ω ((t : ℝ) / (ε : ℝ) ^ 2) - labelPoint H (ω 0)) := by
  unfold centeredLabelPath
  split_ifs
  rfl

theorem centeredLabelPath_of_not {ε : ℝ≥0} {H : GMSSpace} {ω : ℕ → ℕ} (h : ¬ LabelRegular H ω) :
    centeredLabelPath ε H ω = 0 := by
  unfold centeredLabelPath
  split_ifs
  rfl

/-- The value at a fixed time of the centred rescaled timed path of a regular label sequence is
jointly Borel in the mesh, the configuration and the label sequence. -/
theorem measurable_centeredLabelPath_regular (t : ℝ≥0) :
    Measurable fun y : ℝ≥0 × (GMSSpace × (ℕ → ℕ)) => (y.1 : ℝ) •
      (labelInterpolatedPath y.2.1 y.2.2 ((t : ℝ) / (y.1 : ℝ) ^ 2) -
        labelPoint y.2.1 (y.2.2 0)) := by
  have hε : Measurable fun y : ℝ≥0 × (GMSSpace × (ℕ → ℕ)) => (y.1 : ℝ) :=
    NNReal.continuous_coe.measurable.comp measurable_fst
  have hf : Measurable fun y : ℝ≥0 × (GMSSpace × (ℕ → ℕ)) =>
      ((y.2, (t : ℝ) / (y.1 : ℝ) ^ 2) : (GMSSpace × (ℕ → ℕ)) × ℝ) :=
    measurable_snd.prodMk (measurable_const.div (hε.pow_const 2))
  have hX := measurable_labelInterpolatedPath_joint.comp hf
  have hp : Measurable ((fun z : GMSSpace × (ℕ → ℕ) => labelPoint z.1 (z.2 0)) ∘
      (Prod.snd : ℝ≥0 × (GMSSpace × (ℕ → ℕ)) → GMSSpace × (ℕ → ℕ))) :=
    (measurable_labelPoint_apply 0).comp measurable_snd
  simp only [Function.comp_def] at hX hp
  exact hε.smul (hX.sub hp)

/-- **The centred rescaled timed path is jointly Borel** in the mesh, the configuration and the
label sequence. -/
theorem measurable_centeredLabelPath :
    Measurable fun y : ℝ≥0 × (GMSSpace × (ℕ → ℕ)) => centeredLabelPath y.1 y.2.1 y.2.2 := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hfun : (fun y : ℝ≥0 × (GMSSpace × (ℕ → ℕ)) => centeredLabelPath y.1 y.2.1 y.2.2 t) =
      {y : ℝ≥0 × (GMSSpace × (ℕ → ℕ)) | LabelRegular y.2.1 y.2.2}.piecewise
        (fun y => (y.1 : ℝ) • (labelInterpolatedPath y.2.1 y.2.2 ((t : ℝ) / (y.1 : ℝ) ^ 2) -
          labelPoint y.2.1 (y.2.2 0)))
        (fun _ => 0) := by
    funext y
    by_cases hy : y ∈ {y : ℝ≥0 × (GMSSpace × (ℕ → ℕ)) | LabelRegular y.2.1 y.2.2}
    · rw [Set.piecewise_eq_of_mem _ _ _ hy]
      exact congrFun (coe_centeredLabelPath hy) t
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy, centeredLabelPath_of_not hy]
      rfl
  have hR : MeasurableSet {y : ℝ≥0 × (GMSSpace × (ℕ → ℕ)) | LabelRegular y.2.1 y.2.2} :=
    measurable_snd measurableSet_labelRegular
  rw [hfun]
  exact Measurable.piecewise hR (measurable_centeredLabelPath_regular t) measurable_const

/-! ### Covariance under positive similarities -/

theorem forall_exists_lt_mul_iff {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ) :
    (∀ N : ℕ, ∃ n, (N : ℝ) < s * f n) ↔ ∀ N : ℕ, ∃ n, (N : ℝ) < f n := by
  constructor
  · intro h N
    obtain ⟨n, hn⟩ := h ⌈s * N⌉₊
    exact ⟨n, lt_of_mul_lt_mul_left ((Nat.le_ceil _).trans_lt hn) hs.le⟩
  · intro h N
    obtain ⟨n, hn⟩ := h ⌈N / s⌉₊
    refine ⟨n, ?_⟩
    have h1 : (N : ℝ) / s < f n := (Nat.le_ceil _).trans_lt hn
    rwa [div_lt_iff₀ hs, mul_comm] at h1

namespace CellConfig

variable {H H' : CellConfig}

/-- The holding times `Area(H)/π(H)` are multiplied by `s²` under a conductance-preserving
relabelling by a positive similarity of ratio `s`. -/
theorem holding_relabel {s : ℝ} {u : Plane} (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') (K : H.cells) :
    H'.holding (e K) = s ^ 2 * H.holding K := by
  have harea : area (e K : Cell) = s ^ 2 * area (K : Cell) := by
    unfold area
    rw [he K, Spatial.volume_image_positiveSimilarity, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg s)]
  unfold CellConfig.holding
  rw [harea, pi_relabel e hc, mul_div_assoc]

theorem jumpTime_relabel {s : ℝ} {u : Plane} (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') (ω : ℕ → H.cells) (n : ℕ) :
    H'.jumpTime (fun j => e (ω j)) n = s ^ 2 * H.jumpTime ω n := by
  unfold CellConfig.jumpTime
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => holding_relabel e he hc (ω k)

theorem jumpCount_relabel {s : ℝ} (hs : 0 < s) {u : Plane} (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') (ω : ℕ → H.cells) (r : ℝ) :
    H'.jumpCount (fun j => e (ω j)) r = H.jumpCount ω (r / s ^ 2) := by
  unfold CellConfig.jumpCount
  congr 1
  ext n
  show H'.jumpTime (fun j => e (ω j)) n ≤ r ↔ H.jumpTime ω n ≤ r / s ^ 2
  rw [jumpTime_relabel e he hc, le_div_iff₀ (pow_pos hs 2), mul_comm (s ^ 2)]

/-- **The interpolated walk of a configuration mapped by a positive similarity** `T` of ratio `s`
is the image under `T` of the interpolated walk at time `t / s²`. -/
theorem interpolatedPath_relabel {s : ℝ} (hs : 0 < s) {u : Plane} (e : H.cells ≃ H'.cells)
    (he : ∀ K : H.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.cells, H'.c (e K) (e K') = H.c K K') (ω : ℕ → H.cells) (r : ℝ) :
    H'.interpolatedPath (fun K' : H'.cells => InvarianceAssembly.lexMin (K' : Cell))
        (fun j => e (ω j)) r =
      positiveSimilarity s u (H.interpolatedPath
        (fun K : H.cells => InvarianceAssembly.lexMin (K : Cell)) ω (r / s ^ 2)) := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  have hq : ∀ J h : ℝ, (r - s ^ 2 * J) / (s ^ 2 * h) = (r / s ^ 2 - J) / h := fun J h => by
    have h1 : r / s ^ 2 - J = (r - s ^ 2 * J) / s ^ 2 := by
      rw [sub_div, mul_div_cancel_left₀ _ hs2]
    rw [h1, div_div]
  simp only [CellConfig.interpolatedPath]
  rw [jumpCount_relabel hs e he hc, jumpTime_relabel e he hc, holding_relabel e he hc,
    lexMin_relabel hs e he, lexMin_relabel hs e he, hq]
  simp only [positiveSimilarity_apply]
  module

end CellConfig

theorem labelRegular_cellLabel_iff {H : GMSSpace} (ω : ℕ → H.1.cells) :
    LabelRegular H (fun j => cellLabel H (ω j)) ↔
      (∀ K : H.1.cells, 0 < H.1.holding K) ∧ H.1.JumpTimesUnbounded ω := by
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨fun K => ?_, fun N => ?_⟩
    · rw [← labelHolding_cellLabel]
      refine h1 _ ?_
      rw [slot_cellLabel]
      rfl
    · obtain ⟨n, hn⟩ := h3 N
      refine ⟨n, ?_⟩
      rwa [labelJumpTime_cellLabel] at hn
  · rintro ⟨hpos, hunb⟩
    exact labelRegular_cellLabel hpos hunb

theorem labelRegular_relabel_iff {H H' : GMSSpace} {s : ℝ} (hs : 0 < s) {u : Plane}
    (e : H.1.cells ≃ H'.1.cells)
    (he : ∀ K : H.1.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.1.cells, H'.1.c (e K) (e K') = H.1.c K K') (ω : ℕ → H.1.cells) :
    LabelRegular H' (fun j => cellLabel H' (e (ω j))) ↔
      LabelRegular H (fun j => cellLabel H (ω j)) := by
  rw [labelRegular_cellLabel_iff, labelRegular_cellLabel_iff]
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  apply and_congr
  · constructor
    · intro h K
      have hK := h (e K)
      rw [CellConfig.holding_relabel e he hc] at hK
      exact lt_of_mul_lt_mul_left (by rwa [mul_zero]) hs2.le
    · intro h K'
      obtain ⟨K, rfl⟩ := e.surjective K'
      rw [CellConfig.holding_relabel e he hc]
      exact mul_pos hs2 (h K)
  · show (∀ N : ℕ, ∃ n, (N : ℝ) < H'.1.jumpTime (fun j => e (ω j)) n) ↔
      ∀ N : ℕ, ∃ n, (N : ℝ) < H.1.jumpTime ω n
    simp only [CellConfig.jumpTime_relabel e he hc]
    exact forall_exists_lt_mul_iff hs2 _

/-- **The centred rescaled timed path is invariant under positive similarities**: if the cells of
`H'` are the images of those of `H` under `z ↦ s (z - u)` with the same conductances, then the
centred path of the image walk at mesh `ε'` with `ε' s = ε` is the centred path of the walk at mesh
`ε`. -/
theorem centeredLabelPath_relabel {H H' : GMSSpace} {s : ℝ} (hs : 0 < s) {u : Plane}
    (e : H.1.cells ≃ H'.1.cells)
    (he : ∀ K : H.1.cells,
      ((e K : Cell) : Set Plane) = positiveSimilarity s u '' ((K : Cell) : Set Plane))
    (hc : ∀ K K' : H.1.cells, H'.1.c (e K) (e K') = H.1.c K K') {ε ε' : ℝ≥0}
    (hε : (ε' : ℝ) * s = ε) (ω : ℕ → H.1.cells) :
    centeredLabelPath ε' H' (fun j => cellLabel H' (e (ω j))) =
      centeredLabelPath ε H (fun j => cellLabel H (ω j)) := by
  by_cases hreg : LabelRegular H (fun j => cellLabel H (ω j))
  · have hreg' := (labelRegular_relabel_iff hs e he hc ω).2 hreg
    apply ContinuousMap.coe_injective
    rw [coe_centeredLabelPath hreg', coe_centeredLabelPath hreg]
    funext t
    have ht : (t : ℝ) / (ε' : ℝ) ^ 2 / s ^ 2 = (t : ℝ) / (ε : ℝ) ^ 2 := by
      rw [div_div, ← mul_pow, hε]
    rw [labelInterpolatedPath_cellLabel, labelInterpolatedPath_cellLabel, labelPoint_cellLabel,
      labelPoint_cellLabel, CellConfig.interpolatedPath_relabel hs e he hc,
      CellConfig.lexMin_relabel hs e he, ht, positiveSimilarity_apply, positiveSimilarity_apply,
      ← smul_sub, sub_sub_sub_cancel_right, smul_smul, hε]
  · have hreg' : ¬ LabelRegular H' (fun j => cellLabel H' (e (ω j))) :=
      fun h => hreg ((labelRegular_relabel_iff hs e he hc ω).1 h)
    rw [centeredLabelPath_of_not hreg, centeredLabelPath_of_not hreg']

end ReflectedGMS.GMS
