import LatticeProb.Walk.ReflectedGMS.GMS.Lemma314Statement
import LatticeProb.Walk.CellWalks.CellConfigConstantStepComparison
import LatticeProb.Prob.CellConfigurations.CellConfigWalkExitMeasurable
import LatticeProb.Prob.BrownianBalls.BrownianNextExit

/-!
# Exit points of paths: changes of clock, scaling, and the exit law of the walk

Facts about the exit point `exitPointFrom U z ω` (the value of `z + ω` at its first exit time
from `U`; GMS, arXiv:1807.07515, Lemma 3.14) used to pass between the interpolated walk of
Theorem 1.16 (holding-time clock, `CellConfig.interpolatedWalk`) and the walk `Ŷ` of Lemma 3.14
(unit-step clock, `CellConfig.scaledStepPath`):

* `continuousExitTime_congr`: paths with the same exit events have the same exit time;
* `exitPointFrom_eq_of_orderIso`: the exit point is unchanged by an increasing change of clock
  (also when the path never exits);
* `exitPointFrom_smul`: the exit point is equivariant under the dilations `x ↦ c x`;
* `measurable_exitPointFrom`: for open `U` the exit point is jointly measurable in the start and
  the path;
* `CellConfig.smul_exitPointFrom_scaledStepPath`: `ε` times the exit point of `Ŷ` from `U` is the
  exit point of the interpolated walk at scale `ε` from `ε U`;
* `CellConfig.map_walkExitLaw_smul`: the same for the laws, on a recurrent configuration.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

noncomputable section

/-- Two paths with the same exit events have the same exit time. -/
theorem continuousExitTime_congr {U V : Set Plane} {z w : Plane}
    {f g : BouRabeeGwynne.BrownianPath 2} (h : ∀ t, z + f t ∈ U ↔ w + g t ∈ V) :
    BouRabeeGwynne.continuousExitTime U z f = BouRabeeGwynne.continuousExitTime V w g := by
  unfold BouRabeeGwynne.continuousExitTime
  apply le_antisymm <;> apply le_iInf <;> intro t
  · exact iInf_le_of_le ⟨t.val, fun hz => t.property ((h t.val).mp hz)⟩ le_rfl
  · exact iInf_le_of_le ⟨t.val, fun hz => t.property ((h t.val).mpr hz)⟩ le_rfl

/-- **The exit point does not depend on the clock**: if `f = g ∘ φ` for an increasing bijection
`φ` of `[0, ∞)`, then `z + f` and `z + g` leave `U` at the same point (and if one of them never
leaves `U`, neither does the other, and both values are the starting point). -/
theorem exitPointFrom_eq_of_orderIso {U : Set Plane} {z : Plane}
    {f g : BouRabeeGwynne.BrownianPath 2} (φ : ℝ≥0 ≃o ℝ≥0) (h : ∀ t, f t = g (φ t)) :
    exitPointFrom U z f = exitPointFrom U z g := by
  have hA : ∀ t, z + f t ∉ U ↔ z + g (φ t) ∉ U := fun t => by rw [h]
  have hτf : BouRabeeGwynne.continuousExitTime U z f =
      ⨅ t : {t : ℝ≥0 // z + f t ∉ U}, ((t.val : ℝ≥0) : ℝ≥0∞) := rfl
  have hτg : BouRabeeGwynne.continuousExitTime U z g =
      ⨅ t : {t : ℝ≥0 // z + f t ∉ U}, ((φ t.val : ℝ≥0) : ℝ≥0∞) := by
    unfold BouRabeeGwynne.continuousExitTime
    apply le_antisymm
    · apply le_iInf
      intro t
      exact iInf_le_of_le ⟨φ t.val, (hA t.val).mp t.property⟩ le_rfl
    · apply le_iInf
      intro s
      refine iInf_le_of_le ⟨φ.symm s.val,
        (hA _).mpr (by rw [φ.apply_symm_apply]; exact s.property)⟩ ?_
      exact (congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (φ.apply_symm_apply s.val)).le
  have hφ0 : φ 0 = 0 := by
    refine le_antisymm ?_ zero_le
    calc φ 0 ≤ φ (φ.symm 0) := φ.monotone zero_le
      _ = 0 := φ.apply_symm_apply 0
  unfold exitPointFrom
  by_cases hne : ∃ t, z + f t ∉ U
  · obtain ⟨t₀, ht₀⟩ := hne
    have hf : BouRabeeGwynne.continuousExitTime U z f ≠ ∞ := by
      rw [hτf]
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (iInf_le_of_le ⟨t₀, ht₀⟩ le_rfl)
    have hg : BouRabeeGwynne.continuousExitTime U z g ≠ ∞ := by
      rw [hτg]
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (iInf_le_of_le ⟨t₀, ht₀⟩ le_rfl)
    have key : φ (BouRabeeGwynne.continuousExitTime U z f).toNNReal =
        (BouRabeeGwynne.continuousExitTime U z g).toNNReal := by
      apply le_antisymm
      · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hg, hτg]
        apply le_iInf
        intro t
        rw [ENNReal.coe_le_coe, φ.le_iff_le, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hf, hτf]
        exact iInf_le_of_le t le_rfl
      · rw [← φ.apply_symm_apply (BouRabeeGwynne.continuousExitTime U z g).toNNReal,
          φ.le_iff_le, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hf, hτf]
        apply le_iInf
        intro t
        rw [ENNReal.coe_le_coe, ← φ.le_iff_le, φ.apply_symm_apply, ← ENNReal.coe_le_coe,
          ENNReal.coe_toNNReal hg, hτg]
        exact iInf_le_of_le t le_rfl
    rw [h, key]
  · have hempty : IsEmpty {t : ℝ≥0 // z + f t ∉ U} := ⟨fun t => hne ⟨t.val, t.property⟩⟩
    have hf : BouRabeeGwynne.continuousExitTime U z f = ∞ := by
      rw [hτf]
      exact iInf_of_empty _
    have hg : BouRabeeGwynne.continuousExitTime U z g = ∞ := by
      rw [hτg]
      exact iInf_of_empty _
    rw [hf, hg, h, ENNReal.toNNReal_top, hφ0]

/-- **Dilations.** For `c ≠ 0`, the path `c z + c ω` leaves `c U` at `c` times the point where
`z + ω` leaves `U`. -/
theorem exitPointFrom_smul {c : ℝ} (hc : c ≠ 0) (U : Set Plane) (z : Plane)
    (ω : BouRabeeGwynne.BrownianPath 2) :
    exitPointFrom ((fun x : Plane => c⁻¹ • x) ⁻¹' U) (c • z) (c • ω) =
      c • exitPointFrom U z ω := by
  have hτ : BouRabeeGwynne.continuousExitTime ((fun x : Plane => c⁻¹ • x) ⁻¹' U) (c • z) (c • ω) =
      BouRabeeGwynne.continuousExitTime U z ω :=
    continuousExitTime_congr fun t => by
      change c⁻¹ • (c • z + (c • ω) t) ∈ U ↔ z + ω t ∈ U
      rw [ContinuousMap.smul_apply, ← smul_add, inv_smul_smul₀ hc]
  unfold exitPointFrom
  rw [hτ, ContinuousMap.smul_apply, smul_add]

/-- For an open set `U`, the exit point `exitPointFrom U z ω` is jointly measurable in the start
`z` and the path `ω`. -/
theorem measurable_exitPointFrom {U : Set Plane} (hU : IsOpen U) :
    Measurable (fun x : Plane × BouRabeeGwynne.BrownianPath 2 => exitPointFrom U x.1 x.2) := by
  have htime : Measurable (fun x : Plane × BouRabeeGwynne.BrownianPath 2 =>
      (BouRabeeGwynne.continuousExitTime U x.1 x.2).toNNReal) :=
    ENNReal.measurable_toNNReal.comp (BouRabeeGwynne.measurable_continuousExitTime_joint hU)
  have heval : Measurable (fun q : BouRabeeGwynne.BrownianPath 2 × ℝ≥0 => q.1 q.2) := by
    fun_prop
  unfold exitPointFrom
  exact measurable_fst.add (heval.comp (measurable_snd.prodMk htime))

/-- For an open set `U` and a fixed start `z`, the exit point is a measurable function of the
path. -/
theorem measurable_exitPointFrom_path {U : Set Plane} (hU : IsOpen U) (z : Plane) :
    Measurable (exitPointFrom U z) :=
  (measurable_exitPointFrom hU).comp ((measurable_const (a := z)).prodMk measurable_id)

/-- Spatial scaling commutes with constant-step interpolation. -/
theorem constantStepPath_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c m : ℝ) (q : ℕ → E) (t : ℝ≥0) :
    LatticeProb.ConstantStepInterpolation.path m (fun n => c • q n) t =
      c • LatticeProb.ConstantStepInterpolation.path m q t := by
  simp only [LatticeProb.ConstantStepInterpolation.path, AffineMap.lineMap_apply_module,
    smul_add, smul_smul]
  congr 1 <;> rw [mul_comm]

namespace CellConfig

/-- `c` times the path `ε Ŷ` is the path `(c ε) Ŷ`. -/
theorem smul_scaledStepPath (H : CellConfig) (p : H.cells → Plane) (c ε : ℝ)
    (ω : ℕ → H.cells) :
    c • (H.scaledStepPath p ε ω : BouRabeeGwynne.BrownianPath 2) = H.scaledStepPath p (c * ε) ω := by
  ext1 t
  change c • LatticeProb.ConstantStepInterpolation.path 1 (fun n => ε • p (ω n)) t =
    LatticeProb.ConstantStepInterpolation.path 1 (fun n => (c * ε) • p (ω n)) t
  rw [← constantStepPath_smul]
  simp only [smul_smul]

/-- **The exit point of `Ŷ` and of the interpolated walk.** On a path of the jump chain whose
jump times are unbounded, `ε` times the point where `Ŷ` leaves `U` is the point where the
interpolated walk `t ↦ ε X̃_{t/ε²}` of Theorem 1.16 leaves `ε U`. -/
theorem smul_exitPointFrom_scaledStepPath (H : CellConfig) (p : H.cells → Plane)
    (ω : ℕ → H.cells) (hpos : ∀ K, 0 < H.holding K) (hunb : H.JumpTimesUnbounded ω)
    {ε : ℝ≥0} (hε : 0 < ε) (U : Set Plane) :
    (ε : ℝ) • exitPointFrom U 0 (H.scaledStepPath p 1 ω) =
      exitPointFrom ((fun x : Plane => (ε : ℝ)⁻¹ • x) ⁻¹' U) 0 (H.interpolatedWalk p ε ω) := by
  have hε' : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hε).ne'
  obtain ⟨φ, -, heq⟩ :=
    LatticeProb.CellConfigInterpolation.exists_orderIso_interpolatedWalk_eq_constantStep
      H p ω hpos hunb hε (one_pos : (0 : ℝ≥0) < 1)
  have h1 : ∀ t, H.interpolatedWalk p ε ω t = H.scaledStepPath p (ε : ℝ) ω (φ t) := fun t =>
    (heq t).trans (congrArg (fun m : ℝ => LatticeProb.ConstantStepInterpolation.path m
      (fun n => (ε : ℝ) • p (ω n)) (φ t)) NNReal.coe_one)
  rw [← exitPointFrom_smul hε', smul_zero, smul_scaledStepPath, mul_one]
  exact (exitPointFrom_eq_of_orderIso φ h1).symm

/-- **The exit law of `Ŷ` and of the interpolated walk.** On a recurrent configuration with
positive holding times, the image under `x ↦ ε x` of the law of the point where `Ŷ` leaves the
open set `U` is the law of the point where the interpolated walk at scale `ε` leaves `ε U`. -/
theorem map_walkExitLaw_smul {H : CellConfig} [Countable H.cells] (hrec : H.Recurrent)
    (hpos : ∀ K, 0 < H.holding K) {K₀ : H.cells} {Q : Measure (ℕ → H.cells)}
    (hQ : H.IsSRWLaw K₀ Q) (p : H.cells → Plane) {ε : ℝ≥0} (hε : 0 < ε) {U : Set Plane}
    (hU : IsOpen U) :
    (H.walkExitLaw p U Q).map (fun x => (ε : ℝ) • x) =
      Q.map (fun ω => exitPointFrom ((fun x : Plane => (ε : ℝ)⁻¹ • x) ⁻¹' U) 0
        (H.interpolatedWalk p ε ω)) := by
  have hε' : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hε).ne'
  have hU' : IsOpen ((fun x : Plane => (ε : ℝ)⁻¹ • x) ⁻¹' U) :=
    hU.preimage (continuous_const_smul _)
  have hg : AEMeasurable (fun ω => exitPointFrom ((fun x : Plane => (ε : ℝ)⁻¹ • x) ⁻¹' U) 0
      (H.interpolatedWalk p ε ω)) Q :=
    (measurable_exitPointFrom_path hU' 0).comp_aemeasurable
      (LatticeProb.CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ p ε)
  have hg' : AEMeasurable (fun ω => (ε : ℝ)⁻¹ • exitPointFrom
      ((fun x : Plane => (ε : ℝ)⁻¹ • x) ⁻¹' U) 0 (H.interpolatedWalk p ε ω)) Q :=
    (continuous_const_smul ((ε : ℝ)⁻¹)).measurable.comp_aemeasurable hg
  have hf : (fun ω => exitPointFrom U 0 (H.scaledStepPath p 1 ω)) =ᵐ[Q]
      fun ω => (ε : ℝ)⁻¹ • exitPointFrom ((fun x : Plane => (ε : ℝ)⁻¹ • x) ⁻¹' U) 0
        (H.interpolatedWalk p ε ω) := by
    filter_upwards [LatticeProb.CellConfigWalk.ae_jumpTimesUnbounded_of_recurrent hrec hpos hQ]
      with ω hω
    rw [← smul_exitPointFrom_scaledStepPath H p ω hpos hω hε U, inv_smul_smul₀ hε']
  unfold CellConfig.walkExitLaw
  rw [Measure.map_congr hf, AEMeasurable.map_map_of_aemeasurable
    (continuous_const_smul (ε : ℝ)).measurable.aemeasurable hg']
  congr 1
  funext ω
  simp only [Function.comp_apply, smul_inv_smul₀ hε']

end CellConfig

end

end ReflectedGMS.GMS
