import LatticeProb.Walk.ReflectedGMS.GMS.WalkTailCoupling
import LatticeProb.Walk.ReflectedGMS.GMS.WalkExitLawSeparation
import LatticeProb.Walk.CellWalks.CellConfigConstantStepComparison
import LatticeProb.Prob.CellConfigurations.CellConfigWalkMeasurable

/-!
# The walk curve law and the interpolated walk of Theorem 1.16

The path `ε Ŷ` of Theorem 3.10 of GMS (arXiv:1807.07515) runs through the points `ε p(Y_j)` at the
integer times `j`; the interpolated walk `t ↦ ε X̃_{t/ε²}` of Theorem 1.16 runs through the same
points at the jump times of the continuous-time walk, which spends `Area(H)/π(H)` units of time in
the cell `H`. The two paths differ by an increasing homeomorphism of the time ray, so they define the
same curve modulo time parametrization (1.8). Hence the walk curve law of Theorem 3.10 is the law
modulo time parametrization of the interpolated walk of Theorem 1.16. This is the remark "The timed
and step interpolations in Theorem 1.16 have the same limit" of the written proof of the
uniform-start step of GMS Theorem 3.10 ("Uniform starting points for the GMS invariance
principle", section "The good-start event and the almost-sure fraction").

## Main results

* `unboundedCurveLaw_map_eq`: the law modulo time parametrization of a random path with unbounded
  range is the law of its curve class.
* `CellConfig.ae_unbounded_scaledStepPath`: if the walk leaves every bounded set, `ε Ŷ` has
  unbounded range almost surely.
* `CellConfig.walkCurveLaw_eq_unboundedCurveLaw_interpolatedWalk`: the walk curve law is the law
  modulo time parametrization of the interpolated walk.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped NNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.UnboundedRayIntervalIntegrand LatticeProb.UnboundedRayCurveSpace

noncomputable section

local instance instMeasurableSpaceUnboundedRayCurveSpaceTimedStepCurveLaw : MeasurableSpace (UnboundedRayCurveSpace 2) := borel _
local instance instBorelSpaceUnboundedRayCurveSpaceTimedStepCurveLaw : BorelSpace (UnboundedRayCurveSpace 2) := ⟨rfl⟩

/-- The law modulo time parametrization of an almost everywhere measurable random path whose range
is unbounded almost surely is the law of its curve class. -/
theorem unboundedCurveLaw_map_eq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {F : Ω → Path 2} (hF : AEMeasurable F Q) (x₀ : UnboundedRayCurveSpace 2)
    (hunb : ∀ᵐ ω ∂Q, ¬ Bornology.IsBounded (Set.range (F ω))) :
    unboundedCurveLaw (Q.map F) = Q.map (curveOrDefault x₀ ∘ F) := by
  have hS : MeasurableSet unboundedPathSet :=
    measurableSet_continuousMap_unbounded_range (0 : Plane)
  have hemb : MeasurableEmbedding (Subtype.val : UnboundedRay 2 → Path 2) :=
    MeasurableEmbedding.subtype_coe hS
  ext B hB
  have hpB : MeasurableSet (project ⁻¹' B : Set (UnboundedRay 2)) :=
    continuous_project.measurable hB
  rw [unboundedCurveLaw, Measure.map_apply continuous_project.measurable hB, hemb.comap_apply,
    Measure.map_apply_of_aemeasurable hF (hemb.measurableSet_image' hpB),
    Measure.map_apply_of_aemeasurable ((measurable_curveOrDefault x₀).comp_aemeasurable hF) hB]
  refine measure_congr ?_
  filter_upwards [hunb] with ω hω
  apply propext
  change F ω ∈ Subtype.val '' (project ⁻¹' B) ↔ (curveOrDefault x₀ ∘ F) ω ∈ B
  rw [Function.comp_apply, curveOrDefault_of_unbounded x₀ hω]
  constructor
  · rintro ⟨x, hx, hxω⟩
    have hx' : x = ⟨F ω, hω⟩ := Subtype.ext hxω
    rw [← hx']
    exact hx
  · intro h
    exact ⟨⟨F ω, hω⟩, h, rfl⟩

namespace CellConfig

/-- `ε Ŷ` passes through `ε p(Y_n)` at the integer time `n`. -/
theorem scaledStepPath_natCast (H : CellConfig) (p : H.cells → Plane) (ε : ℝ)
    (ω : ℕ → H.cells) (n : ℕ) : H.scaledStepPath p ε ω n = ε • p (ω n) := by
  have h := ConstantStepInterpolation.path_knot (one_pos : (0 : ℝ≥0) < 1)
    (fun k => ε • p (ω k)) n
  rw [ConstantStepInterpolation.knot, div_one, NNReal.coe_one] at h
  exact h

/-- If the walk leaves every bounded set, then for `ε ≠ 0` and points `p K ∈ K` the path `ε Ŷ` has
unbounded range almost surely. -/
theorem ae_unbounded_scaledStepPath {H : CellConfig} (hL : H.LeavesBoundedSets)
    {p : H.cells → Plane} (hp : ∀ K : H.cells, p K ∈ ((K : Cell) : Set Plane)) {ε : ℝ}
    (hε : ε ≠ 0) {K₀ : H.cells} {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K₀ Q) :
    ∀ᵐ ω ∂Q, ¬ Bornology.IsBounded (Set.range (H.scaledStepPath p ε ω)) := by
  have h : ∀ᵐ ω ∂Q, ∀ N : ℕ, ∃ n, Disjoint ((ω n : Cell) : Set Plane) (closedBall 0 N) :=
    ae_all_iff.2 fun N => hL K₀ Q hQ _ isBounded_closedBall
  filter_upwards [h] with ω hω hb
  obtain ⟨C, hC⟩ := hb.subset_closedBall 0
  have hε' : 0 < |ε| := abs_pos.2 hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / |ε|)
  obtain ⟨n, hn⟩ := hω N
  have hmem : H.scaledStepPath p ε ω n ∈ closedBall (0 : Plane) C := hC ⟨n, rfl⟩
  have hpn : p (ω n) ∉ closedBall (0 : Plane) N := Set.disjoint_left.1 hn (hp (ω n))
  rw [scaledStepPath_natCast, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs] at hmem
  rw [mem_closedBall_zero_iff, not_le] at hpn
  have h1 : C < |ε| * N := by
    rw [div_lt_iff₀ hε'] at hN
    linarith
  have h2 := mul_lt_mul_of_pos_left hpn hε'
  linarith

/-- **The walk curve law is the curve law of the interpolated walk of Theorem 1.16.** On a
recurrent configuration with positive holding times whose walk leaves every bounded set, for points
`p K ∈ K` and `ε > 0`, the law modulo time parametrization of `ε Ŷ` is the law modulo time
parametrization of `t ↦ ε X̃_{t/ε²}`. -/
theorem walkCurveLaw_eq_unboundedCurveLaw_interpolatedWalk {H : CellConfig}
    [Countable H.cells] (hrec : H.Recurrent) (hpos : ∀ K, 0 < H.holding K)
    (hL : H.LeavesBoundedSets) {p : H.cells → Plane}
    (hp : ∀ K : H.cells, p K ∈ ((K : Cell) : Set Plane)) {ε : ℝ≥0} (hε : 0 < ε)
    {K₀ : H.cells} {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K₀ Q) :
    H.walkCurveLaw p ε Q =
      unboundedCurveLaw (Q.map fun ω => (H.interpolatedWalk p ε ω : Path 2)) := by
  have hε0 : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hε).ne'
  have hQp : IsProbabilityMeasure Q := hQ.1
  have hunb := ae_unbounded_scaledStepPath hL hp hε0 hQ
  have hjump := LatticeProb.CellConfigWalk.ae_jumpTimesUnbounded_of_recurrent hrec hpos hQ
  have htc : ∀ᵐ ω ∂Q, ∃ φ : ℝ≥0 ≃o ℝ≥0, ∀ t,
      (H.interpolatedWalk p ε ω : Path 2) t = H.scaledStepPath p ε ω (φ t) := by
    filter_upwards [hjump] with ω hω
    obtain ⟨φ, -, heq⟩ :=
      LatticeProb.CellConfigInterpolation.exists_orderIso_interpolatedWalk_eq_constantStep
        H p ω hpos hω hε (one_pos : (0 : ℝ≥0) < 1)
    exact ⟨φ, fun t => (heq t).trans (congrArg (fun m : ℝ =>
      LatticeProb.ConstantStepInterpolation.path m (fun n => (ε : ℝ) • p (ω n)) (φ t))
        NNReal.coe_one)⟩
  have hunb' : ∀ᵐ ω ∂Q,
      ¬ Bornology.IsBounded (Set.range (H.interpolatedWalk p ε ω : Path 2)) := by
    filter_upwards [hunb, htc] with ω hω hφ hb
    obtain ⟨φ, hφ⟩ := hφ
    apply hω
    refine hb.subset ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨φ.symm t, by rw [hφ, φ.apply_symm_apply]⟩
  have hne : (ae Q).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero Q)
  obtain ⟨ω₀, hω₀⟩ := hunb.exists
  obtain ⟨x₀⟩ : Nonempty (UnboundedRayCurveSpace 2) :=
    ⟨project (⟨H.scaledStepPath p ε ω₀, hω₀⟩ : UnboundedRay 2)⟩
  have hint : AEMeasurable (fun ω => (H.interpolatedWalk p ε ω : Path 2)) Q :=
    LatticeProb.CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ p ε
  rw [CellConfig.walkCurveLaw,
    unboundedCurveLaw_map_eq (H.measurable_scaledStepPath p ε).aemeasurable x₀ hunb,
    unboundedCurveLaw_map_eq hint x₀ hunb']
  refine Measure.map_congr ?_
  filter_upwards [hunb, hunb', htc] with ω hω hω' hφ
  obtain ⟨φ, hφ⟩ := hφ
  simp only [Function.comp_apply]
  rw [curveOrDefault_of_unbounded x₀ hω, curveOrDefault_of_unbounded x₀ hω',
    ← project_timeChange (⟨H.scaledStepPath p ε ω, hω⟩ : UnboundedRay 2) φ]
  congr 1
  apply Subtype.ext
  ext1 t
  exact (hφ t).symm

end CellConfig

end

end ReflectedGMS.GMS
