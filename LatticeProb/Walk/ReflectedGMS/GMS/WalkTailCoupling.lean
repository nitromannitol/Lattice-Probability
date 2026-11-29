import LatticeProb.Walk.ReflectedGMS.GMS.CurvePrefixDistance
import LatticeProb.Walk.ReflectedGMS.GMS.Theorem310Statement
import LatticeProb.Walk.CellWalks.CellConfigHittingRestart
import LatticeProb.Prob.LevyProkhorovDistance.StoppedPathCoupling

/-!
# The walk curve after the first hit of a good cell

Let `H` be a cell configuration, `p K ∈ K` a choice of points and `ε > 0`. The walk `Y` from a
cell `K` first hits a set of cells `I` at the time `τ`. Suppose that every cell outside `I`, and
every cell of a set `A₀`, has its rescaled point `ε p` within `a` of a point `z`. On the event
`Y_τ ∈ A₀` the path `ε Ŷ` up to time `τ` stays within `2a` of `ε p(Y_τ)`, so by the prefix bound
(`edist_project_le_of_prefix`) the curve of `ε Ŷ` and the curve of the walk after `τ` are within
`6a` in the local curve distance (1.8) of GMS (arXiv:1807.07515). By the strong Markov property
the walk after `τ` is a mixture of fresh walks from the cells `Y_τ`. If the walk curve law from
every cell of `A₀` is within `γ` of a law `ν` and `P(Y_τ ∉ A₀) ≤ β`, the walk curve law from `K`
is within `7a + 2β + γ` of `ν` in the Lévy–Prokhorov distance.

This is the step "At the hitting step the strong Markov property gives a future path law within
`η` of Brownian motion ... The compressed prefix has vanishing diameter" of the written proof of
the uniform-start step of GMS Theorem 3.10 ("Uniform starting points for the GMS invariance
principle", section "From area fraction to all graph starts").

## Main results

* `levyProkhorovEDist_le_of_mixture`: a mixture whose components of weight outside a set of mass
  `β` are within `γ` of `ν` is within `β + γ` of `ν`.
* `CellConfig.walkCurveLaw_eq_map`: the walk curve law is the law of the curve class of `ε Ŷ`.
* `levyProkhorovEDist_walkCurveLaw_le_of_firstHit`: the bound `7a + 2β + γ`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.UnboundedRayIntervalIntegrand LatticeProb.UnboundedRayCurveSpace
open MatedCRTHarmonic.Markov

noncomputable section

local instance instMeasurableSpaceUnboundedRayCurveSpaceWalkTailCoupling : MeasurableSpace (UnboundedRayCurveSpace 2) := borel _
local instance instBorelSpaceUnboundedRayCurveSpaceWalkTailCoupling : BorelSpace (UnboundedRayCurveSpace 2) := ⟨rfl⟩

/-! ### Mixtures -/

/-- **A mixture with little bad weight.** If `μ(B) = ∫ P_y(B) dm(y)` for a probability measure `m`
and sub-probability measures `P_y`, every `P_y` with `y ∈ A` is within `γ` of `ν`, and
`m(Aᶜ) ≤ β`, then `μ` is within `β + γ` of `ν` in the Lévy–Prokhorov distance. -/
theorem levyProkhorovEDist_le_of_mixture {S X : Type*} [MeasurableSpace S]
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure ν] (m : Measure S) [IsProbabilityMeasure m]
    (P : S → Measure X) (hμ : ∀ B, MeasurableSet B → μ B = ∫⁻ y, P y B ∂m)
    (hP1 : ∀ y, P y univ ≤ 1) {A : Set S} (hA : MeasurableSet A) {β γ : ℝ≥0∞}
    (hβ : m Aᶜ ≤ β) (hP : ∀ y ∈ A, levyProkhorovEDist (P y) ν ≤ γ) :
    levyProkhorovEDist μ ν ≤ β + γ := by
  refine levyProkhorovEDist_le_of_forall _ _ (β + γ) (fun c B hc hctop hB => ?_)
  have hβc : β ≤ c := le_self_add.trans hc.le
  have hγc' : γ < c - β := by
    by_contra h
    exact absurd hc (not_lt_of_ge ((tsub_le_iff_right.1 (not_lt.1 h)).trans_eq (add_comm _ _)))
  have hc'c : c - β + β = c := tsub_add_cancel_of_le hβc
  have hth : ∀ s : Set X, thickening (c - β).toReal s ⊆ thickening c.toReal s := fun s =>
    thickening_mono (ENNReal.toReal_mono hctop.ne tsub_le_self) s
  have hthm : MeasurableSet (thickening (c - β).toReal B) := isOpen_thickening.measurableSet
  have hmA : m A + m Aᶜ = 1 := by rw [measure_add_measure_compl hA, measure_univ]
  have hmA1 : m A ≤ 1 := prob_le_one
  constructor
  · calc μ B = ∫⁻ y, P y B ∂m := hμ B hB
      _ = ∫⁻ y in A, P y B ∂m + ∫⁻ y in Aᶜ, P y B ∂m := (lintegral_add_compl _ hA).symm
      _ ≤ ∫⁻ _ in A, (ν (thickening (c - β).toReal B) + (c - β)) ∂m + ∫⁻ _ in Aᶜ, 1 ∂m := by
          refine add_le_add (setLIntegral_mono' hA fun y hy => ?_)
            (setLIntegral_mono' hA.compl fun y _ => ?_)
          · exact left_measure_le_of_levyProkhorovEDist_lt ((hP y hy).trans_lt hγc') hB
          · exact (measure_mono (subset_univ _)).trans (hP1 y)
      _ = (ν (thickening (c - β).toReal B) + (c - β)) * m A + m Aᶜ := by
          rw [setLIntegral_const, setLIntegral_const, one_mul]
      _ ≤ (ν (thickening (c - β).toReal B) + (c - β)) + β :=
          add_le_add (mul_le_of_le_one_right' hmA1) hβ
      _ ≤ ν (thickening c.toReal B) + c := by
          rw [add_assoc, hc'c]
          exact add_le_add (measure_mono (hth B)) le_rfl
  · calc ν B = ν B * (m A + m Aᶜ) := by rw [hmA, mul_one]
      _ ≤ ν B * m A + m Aᶜ := by
          rw [mul_add]
          exact add_le_add le_rfl (mul_le_of_le_one_left' prob_le_one)
      _ = ∫⁻ _ in A, ν B ∂m + m Aᶜ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in A, (P y (thickening (c - β).toReal B) + (c - β)) ∂m + β :=
          add_le_add (setLIntegral_mono' hA fun y hy =>
            right_measure_le_of_levyProkhorovEDist_lt ((hP y hy).trans_lt hγc') hB) hβ
      _ = ∫⁻ y in A, P y (thickening (c - β).toReal B) ∂m + (c - β) * m A + β := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ ∫⁻ y, P y (thickening (c - β).toReal B) ∂m + (c - β) + β :=
          add_le_add (add_le_add (setLIntegral_le_lintegral _ _)
            (mul_le_of_le_one_right' hmA1)) le_rfl
      _ = μ (thickening (c - β).toReal B) + c := by rw [add_assoc, hc'c, hμ _ hthm]
      _ ≤ μ (thickening c.toReal B) + c := add_le_add (measure_mono (hth B)) le_rfl

/-! ### Unit-speed interpolation -/

open LatticeProb.ConstantStepInterpolation in
/-- The unit-speed interpolation after `n` steps is the interpolation of the shifted sequence. -/
theorem path_one_natCast_add {E : Type*} [AddCommGroup E] [Module ℝ E] (q : ℕ → E) (n : ℕ)
    (t : ℝ≥0) : path 1 q ((n : ℝ≥0) + t) = path 1 (fun k => q (n + k)) t := by
  have hfl : ⌊(n : ℝ) + (t : ℝ)⌋₊ = n + ⌊(t : ℝ)⌋₊ := by
    rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg n) (NNReal.coe_nonneg t))]
    push_cast
    constructor
    · linarith [Nat.floor_le (NNReal.coe_nonneg t)]
    · linarith [Nat.lt_floor_add_one (t : ℝ)]
  have hs : (n : ℝ) + (t : ℝ) - ((n + ⌊(t : ℝ)⌋₊ : ℕ) : ℝ) = (t : ℝ) - (⌊(t : ℝ)⌋₊ : ℝ) := by
    push_cast
    ring
  simp only [path, one_mul, NNReal.coe_add, NNReal.coe_natCast]
  rw [hfl, hs, add_assoc]

open LatticeProb.ConstantStepInterpolation in
/-- Up to the time `n`, the unit-speed interpolation stays in every closed ball containing the
first `n + 1` points. -/
theorem dist_path_one_le {q : ℕ → Plane} {c : Plane} {r : ℝ} {n : ℕ}
    (hq : ∀ j ≤ n, dist (q j) c ≤ r) {t : ℝ≥0} (ht : t ≤ n) :
    dist (path 1 q t) c ≤ r := by
  have hfl := Nat.floor_le (NNReal.coe_nonneg t)
  have hlt := Nat.lt_floor_add_one (t : ℝ)
  have ht' : (t : ℝ) ≤ n := by exact_mod_cast ht
  have hjn : ⌊(t : ℝ)⌋₊ ≤ n := by
    have h : (⌊(t : ℝ)⌋₊ : ℝ) ≤ n := hfl.trans ht'
    exact_mod_cast h
  simp only [path, one_mul]
  rcases hjn.lt_or_eq with hj | hj
  · have hmem : AffineMap.lineMap (q ⌊(t : ℝ)⌋₊) (q (⌊(t : ℝ)⌋₊ + 1))
        ((t : ℝ) - ⌊(t : ℝ)⌋₊) ∈ closedBall c r := by
      apply (convex_closedBall c r).segment_subset (mem_closedBall.2 (hq _ hjn))
        (mem_closedBall.2 (hq _ hj))
      rw [segment_eq_image_lineMap]
      exact ⟨_, ⟨sub_nonneg.2 hfl, by linarith⟩, rfl⟩
    exact mem_closedBall.1 hmem
  · have h0 : (t : ℝ) - (⌊(t : ℝ)⌋₊ : ℝ) = 0 := by
      rw [hj] at hfl ⊢
      linarith
    rw [h0, AffineMap.lineMap_apply_zero]
    exact hq _ hjn

/-! ### The curve class of the walk -/

/-- The continuous paths with unbounded range. -/
abbrev unboundedPathSet : Set (Path 2) := {f | ¬ Bornology.IsBounded (Set.range f)}

open Classical in
/-- The curve class of a path with unbounded range, and `x₀` for a bounded path. -/
def curveOrDefault (x₀ : UnboundedRayCurveSpace 2) (f : Path 2) : UnboundedRayCurveSpace 2 :=
  if h : f ∈ unboundedPathSet then project ⟨f, h⟩ else x₀

theorem curveOrDefault_of_unbounded (x₀ : UnboundedRayCurveSpace 2) {f : Path 2}
    (h : ¬ Bornology.IsBounded (Set.range f)) : curveOrDefault x₀ f = project ⟨f, h⟩ := by
  unfold curveOrDefault
  split_ifs with h'
  · rfl
  · exact absurd h h'

theorem measurable_curveOrDefault (x₀ : UnboundedRayCurveSpace 2) :
    Measurable (curveOrDefault x₀) := by
  classical
  have hS : MeasurableSet unboundedPathSet :=
    measurableSet_continuousMap_unbounded_range (0 : Plane)
  have hf : Measurable (fun x : unboundedPathSet => project (⟨x.1, x.2⟩ : UnboundedRay 2)) :=
    continuous_project.measurable.comp measurable_subtype_coe.subtype_mk
  have h := Measurable.dite hf
    (measurable_const : Measurable fun _ : (unboundedPathSetᶜ : Set (Path 2)) => x₀) hS
  have heq : curveOrDefault x₀ = fun f => if hf : f ∈ unboundedPathSet then
      project (⟨f, hf⟩ : UnboundedRay 2) else x₀ := by
    funext f
    unfold curveOrDefault
    split_ifs <;> rfl
  rw [heq]
  exact h

namespace CellConfig

variable (H : CellConfig)

theorem measurable_scaledStepPath [Countable H.cells] (p : H.cells → Plane) (ε : ℝ) :
    Measurable (H.scaledStepPath p ε) := by
  have hq : Measurable (fun ω : ℕ → H.cells => fun n => ε • p (ω n)) :=
    Measurable.of_eval fun n => (measurable_of_countable (fun K : H.cells => ε • p K)).comp
      (measurable_pi_apply n)
  exact LatticeProb.CellConfigWalk.measurable_constantStepPath _ hq 1

/-- The walk curve law is the law of the curve class of `ε Ŷ`, whenever `ε Ŷ` has unbounded range
almost surely. -/
theorem walkCurveLaw_eq_map [Countable H.cells] {p : H.cells → Plane} {ε : ℝ}
    {Q : Measure (ℕ → H.cells)} (x₀ : UnboundedRayCurveSpace 2)
    (hunb : ∀ᵐ ω ∂Q, ¬ Bornology.IsBounded (Set.range (H.scaledStepPath p ε ω))) :
    H.walkCurveLaw p ε Q = Q.map (curveOrDefault x₀ ∘ H.scaledStepPath p ε) := by
  have hS : MeasurableSet unboundedPathSet :=
    measurableSet_continuousMap_unbounded_range (0 : Plane)
  have hemb : MeasurableEmbedding (Subtype.val : UnboundedRay 2 → Path 2) :=
    MeasurableEmbedding.subtype_coe hS
  have hΦ := H.measurable_scaledStepPath p ε
  ext B hB
  have hpB : MeasurableSet (project ⁻¹' B : Set (UnboundedRay 2)) :=
    continuous_project.measurable hB
  rw [CellConfig.walkCurveLaw, unboundedCurveLaw,
    Measure.map_apply continuous_project.measurable hB, hemb.comap_apply,
    Measure.map_apply hΦ (hemb.measurableSet_image' hpB),
    Measure.map_apply ((measurable_curveOrDefault x₀).comp hΦ) hB]
  refine measure_congr ?_
  filter_upwards [hunb] with ω hω
  apply propext
  change H.scaledStepPath p ε ω ∈ Subtype.val '' (project ⁻¹' B) ↔
    (curveOrDefault x₀ ∘ H.scaledStepPath p ε) ω ∈ B
  rw [Function.comp_apply]
  rw [curveOrDefault_of_unbounded x₀ hω]
  constructor
  · rintro ⟨x, hx, hxω⟩
    have hx' : x = ⟨H.scaledStepPath p ε ω, hω⟩ := Subtype.ext hxω
    rw [← hx']
    exact hx
  · intro h
    exact ⟨⟨H.scaledStepPath p ε ω, hω⟩, h, rfl⟩

end CellConfig

/-! ### The first hit of a good cell -/

/-- **The walk curve law after the first hit of a good cell.** Let `τ` be the first hitting time
of a set of cells `I` by the walk from `K`, hit almost surely. Suppose every cell outside `I` and
every cell of `A₀` has its rescaled point `ε p` within `a` of `z`, the cells of `A₀` are not
isolated, the walk curve law from every cell of `A₀` is within `γ` of `ν`, and the walk hits `I`
outside `A₀` with probability at most `β`. Then the walk curve law from `K` is within
`7a + 2β + γ` of `ν`. (Written proof of the uniform-start step of GMS Theorem 3.10, "Uniform
starting points for the GMS invariance principle": "At the hitting step the strong Markov property
gives a future path law within `η` of Brownian motion ... The compressed prefix has vanishing
diameter.") -/
theorem levyProkhorovEDist_walkCurveLaw_le_of_firstHit (H : CellConfig) [Countable H.cells]
    (hH : H.IsCellConfiguration) (p : H.cells → Plane) (ε : ℝ)
    (hunb : ∀ (K : H.cells) (Q : Measure (ℕ → H.cells)), H.IsSRWLaw K Q →
      ∀ᵐ ω ∂Q, ¬ Bornology.IsBounded (Set.range (H.scaledStepPath p ε ω)))
    (ν : Measure (UnboundedRayCurveSpace 2)) [IsProbabilityMeasure ν]
    {I A₀ : Set H.cells} (z : Plane) {a : ℝ} (ha : 0 < a)
    (hout : ∀ K ∉ I, dist (ε • p K) z ≤ a)
    (hA₀ : ∀ K ∈ A₀, dist (ε • p K) z ≤ a ∧ 0 < H.pi K) {γ : ℝ≥0∞}
    (hgood : ∀ K ∈ A₀, ∀ Q : Measure (ℕ → H.cells), H.IsSRWLaw K Q →
      levyProkhorovEDist (H.walkCurveLaw p ε Q) ν ≤ γ)
    {K : H.cells} {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K Q)
    (hhit : ∀ᵐ ω ∂Q, hitTime I ω < ⊤) {β : ℝ≥0}
    (hfail : Q {ω | stopState (hitTime I) ω ∉ A₀} ≤ β) :
    levyProkhorovEDist (H.walkCurveLaw p ε Q) ν ≤ ENNReal.ofReal (7 * a) + β + (β + γ) := by
  have hQp : IsProbabilityMeasure Q := hQ.1
  have hI : MeasurableSet I := MeasurableSet.of_discrete
  have hτ : Measurable (hitTime I) := measurable_hitTime hI
  have hsh : Measurable (stopShift (hitTime I)) := measurable_stopShift hτ
  have hst : Measurable (stopState (hitTime I)) := measurable_stopState hτ
  have hΦ := H.measurable_scaledStepPath p ε
  -- a default curve class
  have hne : (ae Q).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero Q)
  obtain ⟨ω₀, hω₀⟩ := (hunb K Q hQ).exists
  obtain ⟨x₀⟩ : Nonempty (UnboundedRayCurveSpace 2) :=
    ⟨project (⟨H.scaledStepPath p ε ω₀, hω₀⟩ : UnboundedRay 2)⟩
  obtain ⟨Γ, hΓeq⟩ : ∃ Γ : (ℕ → H.cells) → UnboundedRayCurveSpace 2,
      Γ = curveOrDefault x₀ ∘ H.scaledStepPath p ε := ⟨_, rfl⟩
  have hΓ : Measurable Γ := by
    rw [hΓeq]
    exact (measurable_curveOrDefault x₀).comp hΦ
  have hlaw : H.walkCurveLaw p ε Q = Q.map Γ := by
    rw [hΓeq]
    exact H.walkCurveLaw_eq_map x₀ (hunb K Q hQ)
  -- the coupling of the walk with the walk after the first hit
  set r : ℝ≥0 := (7 * a).toNNReal + β with hr
  have hrcoe : (r : ℝ≥0∞) = ENNReal.ofReal (7 * a) + β := by
    rw [hr, ENNReal.coe_add]
    rfl
  have hcouple : levyProkhorovEDist (Q.map Γ) (Q.map fun ω => Γ (stopShift (hitTime I) ω)) ≤ r := by
    apply levyProkhorovEDist_map_le_of_bad Q hΓ (hΓ.comp hsh) r
    have hsub : {ω | (r : ℝ≥0∞) ≤ edist (Γ ω) (Γ (stopShift (hitTime I) ω))} ⊆
        ({ω | ¬ hitTime I ω < ⊤} ∪ {ω | stopState (hitTime I) ω ∉ A₀}) ∪
          {ω | ¬ ¬ Bornology.IsBounded (Set.range (H.scaledStepPath p ε ω))} := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
      obtain ⟨⟨hfin, hgoodω⟩, hunbω⟩ := hcon
      obtain ⟨N, hN⟩ : ∃ N : ℕ, hitTime I ω = N := ⟨(hitTime I ω).toNat,
        (coe_toNat_hitTime hfin.ne).symm⟩
      have hshift : stopShift (hitTime I) ω = walkShift N ω := stopShift_eq_of_eq hN
      have hstate : stopState (hitTime I) ω = ω N := stopState_eq_of_eq hN
      -- the prefix and the tail
      have hfg : ∀ t : ℝ≥0, H.scaledStepPath p ε ω ((N : ℝ≥0) + t) =
          H.scaledStepPath p ε (stopShift (hitTime I) ω) t := by
        intro t
        rw [hshift]
        exact path_one_natCast_add (fun n => ε • p (ω n)) N t
      have hnear : ∀ j ≤ N, dist (ε • p (ω j)) z ≤ a := by
        intro j hj
        rcases hj.lt_or_eq with hj | hj
        · exact hout _ (notMem_of_lt_hitTime (by rw [hN]; exact_mod_cast hj))
        · rw [hj]
          rw [hstate] at hgoodω
          exact (hA₀ _ hgoodω).1
      have hfz : ∀ t : ℝ≥0, t ≤ N → dist (H.scaledStepPath p ε ω t) z ≤ a :=
        fun t ht => dist_path_one_le (q := fun n => ε • p (ω n)) hnear ht
      have hg0 : H.scaledStepPath p ε (stopShift (hitTime I) ω) 0 =
          H.scaledStepPath p ε ω N := by
        rw [← hfg 0, add_zero]
      have hpre : ∀ t ≤ (N : ℝ≥0), dist (H.scaledStepPath p ε ω t)
          (H.scaledStepPath p ε (stopShift (hitTime I) ω) 0) ≤ 2 * a := by
        intro t ht
        rw [hg0]
        calc dist (H.scaledStepPath p ε ω t) (H.scaledStepPath p ε ω N)
            ≤ dist (H.scaledStepPath p ε ω t) z + dist (H.scaledStepPath p ε ω N) z :=
              dist_triangle_right _ _ _
          _ ≤ a + a := add_le_add (hfz t ht) (hfz N le_rfl)
          _ = 2 * a := by ring
      -- the tail is unbounded
      have hunb' : ¬ Bornology.IsBounded
          (Set.range (H.scaledStepPath p ε (stopShift (hitTime I) ω))) := by
        intro hb
        apply hunbω
        refine ((isCompact_Icc (a := (0 : ℝ≥0)) (b := (N : ℝ≥0))).image
          (H.scaledStepPath p ε ω).continuous).isBounded.union hb |>.subset ?_
        rintro _ ⟨t, rfl⟩
        by_cases ht : t ≤ (N : ℝ≥0)
        · exact Or.inl ⟨t, ⟨zero_le, ht⟩, rfl⟩
        · refine Or.inr ⟨t - N, ?_⟩
          rw [← hfg, add_tsub_cancel_of_le (lt_of_not_ge ht).le]
      have hd := edist_project_le_of_prefix (⟨_, hunbω⟩ : UnboundedRay 2)
        (⟨_, hunb'⟩ : UnboundedRay 2) (T₀ := (N : ℝ≥0)) (by linarith : (0 : ℝ) ≤ 2 * a) hfg hpre
      have hΓω : Γ ω = project (⟨_, hunbω⟩ : UnboundedRay 2) := by
        rw [hΓeq]
        exact curveOrDefault_of_unbounded x₀ hunbω
      have hΓω' : Γ (stopShift (hitTime I) ω) = project (⟨_, hunb'⟩ : UnboundedRay 2) := by
        rw [hΓeq]
        exact curveOrDefault_of_unbounded x₀ hunb'
      have hlt : edist (Γ ω) (Γ (stopShift (hitTime I) ω)) < r := by
        rw [hΓω, hΓω', hrcoe]
        calc edist (project (⟨_, hunbω⟩ : UnboundedRay 2)) (project (⟨_, hunb'⟩ : UnboundedRay 2))
            ≤ ENNReal.ofReal (3 * (2 * a)) := hd
          _ < ENNReal.ofReal (7 * a) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
            (by linarith)
          _ ≤ ENNReal.ofReal (7 * a) + β := le_self_add
      exact (not_le_of_gt hlt) hω
    have h1 : Q {ω | ¬ hitTime I ω < ⊤} = 0 := ae_iff.1 hhit
    have h3 : Q {ω | ¬ ¬ Bornology.IsBounded (Set.range (H.scaledStepPath p ε ω))} = 0 :=
      ae_iff.1 (hunb K Q hQ)
    calc Q {ω | (r : ℝ≥0∞) ≤ edist (Γ ω) (Γ (stopShift (hitTime I) ω))}
        ≤ Q (({ω | ¬ hitTime I ω < ⊤} ∪ {ω | stopState (hitTime I) ω ∉ A₀}) ∪
          {ω | ¬ ¬ Bornology.IsBounded (Set.range (H.scaledStepPath p ε ω))}) := measure_mono hsub
      _ ≤ Q {ω | ¬ hitTime I ω < ⊤} + Q {ω | stopState (hitTime I) ω ∉ A₀} +
          Q {ω | ¬ ¬ Bornology.IsBounded (Set.range (H.scaledStepPath p ε ω))} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ β := by rw [h1, h3, zero_add, add_zero]; exact hfail
      _ ≤ r := by rw [hrcoe]; exact le_add_self
  -- the walk after the first hit is a mixture of fresh walks
  have hm : IsProbabilityMeasure (Q.map (stopState (hitTime I))) :=
    (Measure.isProbabilityMeasure_map_iff hst.aemeasurable).2 hQp
  have htail : levyProkhorovEDist (Q.map fun ω => Γ (stopShift (hitTime I) ω)) ν ≤ β + γ := by
    refine levyProkhorovEDist_le_of_mixture _ ν (Q.map (stopState (hitTime I)))
      (fun y => (CellConfigSRW.walkLaw H hH y).map Γ) (fun B hB => ?_) (fun y => ?_)
      (MeasurableSet.of_discrete : MeasurableSet A₀) ?_ (fun y hy => ?_)
    · rw [show (fun ω => Γ (stopShift (hitTime I) ω)) = Γ ∘ stopShift (hitTime I) from rfl,
        ← Measure.map_map hΓ hsh, Measure.map_apply hΓ hB,
        CellConfigSRW.map_stopShift_hit H hH I hQ hhit,
        Measure.bind_apply (hΓ hB) (Kernel.aemeasurable _)]
      refine lintegral_congr fun y => ?_
      rw [pathKernel_apply, Measure.map_apply hΓ hB]
      rfl
    · have : IsProbabilityMeasure (CellConfigSRW.walkLaw H hH y) := by
        unfold CellConfigSRW.walkLaw
        infer_instance
      rw [Measure.map_apply hΓ MeasurableSet.univ]
      exact prob_le_one
    · rw [Measure.map_apply hst MeasurableSet.of_discrete]
      exact hfail
    · have hsrw := CellConfigSRW.isSRWLaw_walkLaw H hH (hA₀ y hy).2
      rw [hΓeq, ← H.walkCurveLaw_eq_map x₀ (hunb y _ hsrw)]
      exact hgood y hy _ hsrw
  have hmid : IsProbabilityMeasure (Q.map fun ω => Γ (stopShift (hitTime I) ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hΓ.comp hsh).aemeasurable).2 hQp
  rw [hlaw]
  calc levyProkhorovEDist (Q.map Γ) ν
      ≤ levyProkhorovEDist (Q.map Γ) (Q.map fun ω => Γ (stopShift (hitTime I) ω)) +
          levyProkhorovEDist (Q.map fun ω => Γ (stopShift (hitTime I) ω)) ν :=
        levyProkhorovEDist_triangle _ _ _
    _ ≤ (r : ℝ≥0∞) + (β + γ) := add_le_add hcouple htail
    _ = ENNReal.ofReal (7 * a) + β + (β + γ) := by rw [hrcoe]

end

end ReflectedGMS.GMS
