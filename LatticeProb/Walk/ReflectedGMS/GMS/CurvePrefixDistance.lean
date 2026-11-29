import LatticeProb.Topology.UnboundedRayCurveClasses.IntervalReparamScale
import LatticeProb.Topology.StoppedKnotsAndSegments.CurveSpace
import LatticeProb.Topology.UnboundedRayCurveClasses.UnboundedRayCurveSpace
import LatticeProb.Prob.StoppedPathExitTrials.NormalizedPrefixCurve
import LatticeProb.Prob.BrownianExitEstimates.BrownianOpenExit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A short prefix moves a curve little

Let `f` be a continuous unbounded ray which first runs through a prefix staying within distance
`a` of a point `g(0)`, up to time `T₀`, and then follows the ray `g`: `f(T₀ + t) = g(t)`. For the
local curve distance (1.8) of GMS (arXiv:1807.07515), which integrates against `e^{-r} dr` the
distance modulo reparametrization of the two curves stopped at their exits from the ball `B_r`,
the curves `f` and `g` are at distance at most `3a`:

* if `r > |g(0)| + a`, the prefix stays in `B_r`, the exit times differ by `T₀`, and a clock which
  waits at the start during the prefix shows that the stopped curves are within `a`;
* if `r ≤ |g(0)| - a`, both curves start outside `B_r` and their stopped curves are the starting
  points, within `a`;
* the remaining radii form an interval of length `2a`.

This is the step "Compress the initial path into a time interval of length tending to zero ... The
compressed prefix has vanishing diameter" of the written proof of the uniform-start step of GMS
Theorem 3.10 ("Uniform starting points for the GMS invariance principle", section "From area
fraction to all graph starts").

## Main results

* `intervalEDist_prefix_le`: the bound for the curves stopped at their exits.
* `openExitTime_eq_add_of_prefix`: the exit time after a prefix inside the set.
* `edist_project_le_of_prefix`: the bound `3a` for the curve classes.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal NNReal unitInterval Topology

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.IntervalReparamEDist LatticeProb.UnboundedRayIntervalIntegrand
  LatticeProb.UnboundedRayLocalDistance

/-! ### A clock waiting at the start -/

/-- The clock on the unit interval which waits at `0` for the fraction `T₀ / (T₀ + U)` of the
time and then runs linearly to `1`. -/
noncomputable def waitingClock (T₀ U : ℝ≥0) : C(unitInterval, unitInterval) where
  toFun u := Set.projIcc 0 1 zero_le_one (((u : ℝ) * ((T₀ : ℝ) + U) - T₀) / U)
  continuous_toFun := continuous_projIcc.comp (by fun_prop)

theorem monotone_waitingClock (T₀ U : ℝ≥0) : Monotone (waitingClock T₀ U) := by
  intro u v huv
  show Set.projIcc 0 1 zero_le_one _ ≤ Set.projIcc 0 1 zero_le_one _
  refine monotone_projIcc zero_le_one ?_
  have huv' : (u : ℝ) ≤ v := huv
  have hT : (0 : ℝ) ≤ (T₀ : ℝ) + U := by positivity
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (mul_le_mul_of_nonneg_right huv' hT) _) (NNReal.coe_nonneg U)

theorem coe_waitingClock_of_le {T₀ U : ℝ≥0} (hU : 0 < U) {u : unitInterval}
    (hu : (u : ℝ) * ((T₀ : ℝ) + U) ≤ T₀) : (waitingClock T₀ U u : ℝ) = 0 := by
  have hU' : (0 : ℝ) < U := NNReal.coe_pos.2 hU
  have h : ((u : ℝ) * ((T₀ : ℝ) + U) - T₀) / U ≤ 0 := by
    rw [div_le_iff₀ hU', zero_mul]
    linarith
  show ((Set.projIcc 0 1 zero_le_one (((u : ℝ) * ((T₀ : ℝ) + U) - T₀) / U) :
    Set.Icc (0 : ℝ) 1) : ℝ) = 0
  rw [Set.projIcc_of_le_left zero_le_one h]

theorem coe_waitingClock_of_ge {T₀ U : ℝ≥0} (hU : 0 < U) {u : unitInterval}
    (hu : (T₀ : ℝ) ≤ (u : ℝ) * ((T₀ : ℝ) + U)) :
    (waitingClock T₀ U u : ℝ) = ((u : ℝ) * ((T₀ : ℝ) + U) - T₀) / U := by
  have hU' : (0 : ℝ) < U := NNReal.coe_pos.2 hU
  have h0 : 0 ≤ ((u : ℝ) * ((T₀ : ℝ) + U) - T₀) / U := div_nonneg (by linarith) hU'.le
  have h1 : ((u : ℝ) * ((T₀ : ℝ) + U) - T₀) / U ≤ 1 := by
    rw [div_le_one hU']
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hT : (0 : ℝ) ≤ (T₀ : ℝ) + U := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hu1 hT]
  show ((Set.projIcc 0 1 zero_le_one (((u : ℝ) * ((T₀ : ℝ) + U) - T₀) / U) :
    Set.Icc (0 : ℝ) 1) : ℝ) = _
  rw [Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩]

theorem waitingClock_zero {T₀ U : ℝ≥0} (hU : 0 < U) : waitingClock T₀ U 0 = 0 := by
  apply Subtype.ext
  rw [coe_waitingClock_of_le hU (by simp)]
  rfl

theorem waitingClock_one {T₀ U : ℝ≥0} (hU : 0 < U) : waitingClock T₀ U 1 = 1 := by
  have hU' : (0 : ℝ) < U := NNReal.coe_pos.2 hU
  apply Subtype.ext
  rw [coe_waitingClock_of_ge hU (by simp), Set.Icc.coe_one, one_mul, add_sub_cancel_left,
    div_self hU'.ne']

/-! ### Curves stopped after a prefix -/

theorem normalizedPathPrefix_apply_eq {d : ℕ} (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (u : unitInterval) : normalizedPathPrefix w T u = w (Real.toNNReal ((u : ℝ) * T)) := by
  rw [normalizedPathPrefix_apply]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (mul_nonneg u.2.1 T.coe_nonneg)).symm

/-- **The stopped curves after a prefix.** If `f(T₀ + t) = g(t)` and `f` stays within `a` of
`g(0)` up to time `T₀`, then `f` stopped at `T₀ + U` and `g` stopped at `U > 0` are within `a`
modulo reparametrization. -/
theorem intervalEDist_prefix_le {d : ℕ} (f g : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    {T₀ U : ℝ≥0} (hU : 0 < U) {a : ℝ} (ha : 0 ≤ a) (hfg : ∀ t, f (T₀ + t) = g t)
    (hpre : ∀ t ≤ T₀, dist (f t) (g 0) ≤ a) :
    intervalEDist f g ((T₀ + U : ℝ≥0) : ℝ≥0∞) (U : ℝ≥0∞) ≤ ENNReal.ofReal a := by
  have hT : 0 < T₀ + U := lt_of_lt_of_le hU le_add_self
  have hU' : (0 : ℝ) < U := NNReal.coe_pos.2 hU
  rw [intervalEDist_eq_edist_normalizedPrefixCurve f g (T₀ + U) U hT hU]
  have hproj : normalizedPrefixCurve g U =
      CurveSpace.project ((normalizedPathPrefix g U).comp (waitingClock T₀ U)) :=
    (curveSpace_project_comp_monotone _ _ (monotone_waitingClock T₀ U) (waitingClock_zero hU)
      (waitingClock_one hU)).symm
  rw [hproj, normalizedPrefixCurve]
  refine (CurveSpace.project_lipschitz.edist_le_mul _ _).trans ?_
  rw [ENNReal.coe_one, one_mul, edist_dist]
  refine ENNReal.ofReal_le_ofReal ((ContinuousMap.dist_le ha).2 fun u => ?_)
  rw [ContinuousMap.comp_apply, normalizedPathPrefix_apply_eq, normalizedPathPrefix_apply_eq,
    NNReal.coe_add]
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  by_cases h : (u : ℝ) * ((T₀ : ℝ) + U) ≤ T₀
  · rw [coe_waitingClock_of_le hU h, zero_mul, Real.toNNReal_zero]
    exact hpre _ (Real.toNNReal_le_iff_le_coe.2 h)
  · have h' : (T₀ : ℝ) < (u : ℝ) * ((T₀ : ℝ) + U) := lt_of_not_ge h
    rw [coe_waitingClock_of_ge hU h'.le, div_mul_cancel₀ _ hU'.ne']
    have hsplit : Real.toNNReal ((u : ℝ) * ((T₀ : ℝ) + U)) =
        T₀ + Real.toNNReal ((u : ℝ) * ((T₀ : ℝ) + U) - T₀) := by
      apply NNReal.eq
      rw [NNReal.coe_add,
        Real.coe_toNNReal ((u : ℝ) * ((T₀ : ℝ) + U)) (mul_nonneg hu0 (by positivity)),
        Real.coe_toNNReal ((u : ℝ) * ((T₀ : ℝ) + U) - T₀) (by linarith)]
      ring
    rw [hsplit, hfg, dist_self]
    exact ha

/-! ### Exit times after a prefix -/

/-- A continuous path started in an open set stays there for a positive time. -/
theorem openExitTime_pos_of_mem {E : Type*} [TopologicalSpace E] {U : Set E} (hU : IsOpen U)
    {g : ℝ≥0 → E} (hg : Continuous g) (h0 : g 0 ∈ U) :
    0 < openExitTime (fun t (w : ℝ≥0 → E) => w t) U g := by
  have hpre : g ⁻¹' U ∈ 𝓝 (0 : ℝ≥0) := hg.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hle : ((Real.toNNReal ε : ℝ≥0) : ℝ≥0∞) ≤
      openExitTime (fun t (w : ℝ≥0 → E) => w t) U g := by
    refine le_iInf fun t => ?_
    have h1 : ε ≤ dist t.1 0 := not_lt.1 fun h => t.2 (hball (Metric.mem_ball.2 h))
    have h2 : dist t.1 0 = (t.1 : ℝ) := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.1.coe_nonneg]
    exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (h2 ▸ h1))
  exact lt_of_lt_of_le (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 hε)) hle

/-- **The exit time after a prefix inside the set.** If `f(T₀ + t) = g(t)` and `f` stays in `U`
up to time `T₀`, then `f` leaves `U` at `T₀` plus the time at which `g` leaves `U`. -/
theorem openExitTime_eq_add_of_prefix {E : Type*} {U : Set E} {f g : ℝ≥0 → E} {T₀ : ℝ≥0}
    (hfg : ∀ t, f (T₀ + t) = g t) (hpre : ∀ t ≤ T₀, f t ∈ U) :
    openExitTime (fun t (w : ℝ≥0 → E) => w t) U f =
      T₀ + openExitTime (fun t (w : ℝ≥0 → E) => w t) U g := by
  apply le_antisymm
  · have hadd : (T₀ : ℝ≥0∞) + openExitTime (fun t (w : ℝ≥0 → E) => w t) U g =
        ⨅ s : {s : ℝ≥0 // g s ∉ U}, (T₀ : ℝ≥0∞) + s.1 := ENNReal.add_iInf
    rw [hadd]
    refine le_iInf fun s => ?_
    have h : f (T₀ + s.1) ∉ U := by
      rw [hfg]
      exact s.2
    exact (openExitTime_le_of_not_mem (B := fun t (w : ℝ≥0 → E) => w t) (ω := f) h).trans_eq
      (ENNReal.coe_add _ _)
  · refine le_iInf fun t => ?_
    have ht : T₀ < t.1 := lt_of_not_ge fun h => t.2 (hpre t.1 h)
    have hs : g (t.1 - T₀) ∉ U := by
      rw [← hfg, add_tsub_cancel_of_le ht.le]
      exact t.2
    calc (T₀ : ℝ≥0∞) + openExitTime (fun t (w : ℝ≥0 → E) => w t) U g
        ≤ T₀ + ((t.1 - T₀ : ℝ≥0) : ℝ≥0∞) :=
          add_le_add le_rfl (openExitTime_le_of_not_mem (B := fun t (w : ℝ≥0 → E) => w t)
            (ω := g) hs)
      _ = t.1 := by rw [← ENNReal.coe_add, add_tsub_cancel_of_le ht.le]

/-- An unbounded ray leaves every ball centred at the origin. -/
theorem rayClock_lt_top {d : ℕ} (g : UnboundedRay d) (r : ℝ) : rayClock g.1 r < ⊤ := by
  have hex : ∃ t, g.1 t ∉ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
    by_contra h
    exact g.2 (isBounded_ball.subset (Set.range_subset_iff.2 fun t =>
      not_not.1 (not_exists.1 h t)))
  obtain ⟨t, ht⟩ := hex
  exact lt_of_le_of_lt (openExitTime_le_of_not_mem
    (B := fun t (w : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => w t) (ω := g.1) ht) ENNReal.coe_lt_top

/-! ### The local curve distance after a prefix -/

/-- **A short prefix moves a curve little.** If `f(T₀ + t) = g(t)` and `f` stays within `a` of
`g(0)` up to time `T₀`, the local curve distance (1.8) between `f` and `g` is at most `3a`. -/
theorem localEDist_le_of_prefix {d : ℕ} (f g : UnboundedRay d) {T₀ : ℝ≥0} {a : ℝ} (ha : 0 ≤ a)
    (hfg : ∀ t, f.1 (T₀ + t) = g.1 t) (hpre : ∀ t ≤ T₀, dist (f.1 t) (g.1 0) ≤ a) :
    localEDist f g ≤ ENNReal.ofReal (3 * a) := by
  have hg0 : dist (g.1 0) 0 = ‖g.1 0‖ := dist_zero_right _
  have hbound : ∀ r ∈ Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-r)) *
      min 1 (intervalEDist f.1 g.1 (rayClock f.1 r) (rayClock g.1 r)) ≤
        ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal a +
          (Ioc (‖g.1 0‖ - a) (‖g.1 0‖ + a)).indicator 1 r := by
    intro r hr
    have hr1 : (1 : ℝ) < r := hr
    by_cases hin : r ∈ Ioc (‖g.1 0‖ - a) (‖g.1 0‖ + a)
    · rw [indicator_of_mem hin, Pi.one_apply]
      refine le_add_left ?_
      calc ENNReal.ofReal (Real.exp (-r)) *
            min 1 (intervalEDist f.1 g.1 (rayClock f.1 r) (rayClock g.1 r)) ≤ 1 * 1 :=
            mul_le_mul' (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith)))
              (min_le_left _ _)
        _ = 1 := one_mul 1
    · refine le_add_right (mul_le_mul' le_rfl ((min_le_right _ _).trans ?_))
      rw [Set.mem_Ioc, not_and_or] at hin
      rcases hin with h | h
      · -- both curves start outside the ball
        have hr' : r ≤ ‖g.1 0‖ - a := le_of_not_gt h
        have hgout : g.1 0 ∉ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
          rw [mem_ball_zero_iff, not_lt]
          linarith
        have hfout : f.1 0 ∉ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
          rw [mem_ball_zero_iff, not_lt, ← dist_zero_right]
          have h1 := dist_triangle (g.1 0) (f.1 0) 0
          have h2 := hpre 0 zero_le
          rw [dist_comm] at h2
          linarith
        have hf0 : rayClock f.1 r = 0 := openExitTime_eq_zero_of_not_mem
          (B := fun t (w : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => w t) (ω := f.1) hfout
        have hg0' : rayClock g.1 r = 0 := openExitTime_eq_zero_of_not_mem
          (B := fun t (w : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => w t) (ω := g.1) hgout
        rw [hf0, hg0']
        refine (intervalEDist_le_iSup_edist _ _ 0).trans (iSup_le fun t => ?_)
        have ht0 : t.1 = 0 := ENNReal.coe_eq_zero.1 (nonpos_iff_eq_zero.1 t.2)
        rw [ht0, edist_dist]
        exact ENNReal.ofReal_le_ofReal (hpre 0 zero_le)
      · -- the prefix stays inside the ball
        have hr' : ‖g.1 0‖ + a < r := lt_of_not_ge h
        have hpreU : ∀ t ≤ T₀, f.1 t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
          intro t ht
          rw [mem_ball_zero_iff, ← dist_zero_right]
          have h1 := dist_triangle (f.1 t) (g.1 0) 0
          have h2 := hpre t ht
          linarith
        have hgin : g.1 0 ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
          rw [mem_ball_zero_iff]
          linarith
        have hpos : 0 < rayClock g.1 r :=
          openExitTime_pos_of_mem isOpen_ball g.1.continuous hgin
        have hfin := rayClock_lt_top g r
        have hUpos : 0 < (rayClock g.1 r).toNNReal := ENNReal.toNNReal_pos hpos.ne' hfin.ne
        have hTg : rayClock g.1 r = ((rayClock g.1 r).toNNReal : ℝ≥0∞) :=
          (ENNReal.coe_toNNReal hfin.ne).symm
        have hTf : rayClock f.1 r = ((T₀ + (rayClock g.1 r).toNNReal : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_add, ← hTg]
          exact openExitTime_eq_add_of_prefix hfg hpreU
        rw [hTf, hTg]
        exact intervalEDist_prefix_le f.1 g.1 hUpos ha hfg hpre
  have hmexp : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (-r)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)
  have hexp : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-r)) =
      ENNReal.ofReal (Real.exp (-1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 1)
      (ae_of_all _ fun r => (Real.exp_pos (-r)).le), integral_exp_neg_Ioi]
  calc localEDist f g
      = ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-r)) *
          min 1 (intervalEDist f.1 g.1 (rayClock f.1 r) (rayClock g.1 r)) := rfl
    _ ≤ ∫⁻ r in Ioi (1 : ℝ), (ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal a +
          (Ioc (‖g.1 0‖ - a) (‖g.1 0‖ + a)).indicator 1 r) :=
        setLIntegral_mono' measurableSet_Ioi hbound
    _ = (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal a) +
          ∫⁻ r in Ioi (1 : ℝ), (Ioc (‖g.1 0‖ - a) (‖g.1 0‖ + a)).indicator 1 r :=
        lintegral_add_left (hmexp.mul_const _) _
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal (2 * a) := by
        refine add_le_add ?_ ?_
        · rw [lintegral_mul_const _ hmexp, hexp]
          exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2
            (Real.exp_le_one_iff.2 (by norm_num)))
        · refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    _ = ENNReal.ofReal (3 * a) := by
        rw [← ENNReal.ofReal_add ha (by linarith)]
        congr 1
        ring

/-- **A short prefix moves a curve little**, for the curve classes. -/
theorem edist_project_le_of_prefix {d : ℕ} (f g : UnboundedRay d) {T₀ : ℝ≥0} {a : ℝ}
    (ha : 0 ≤ a) (hfg : ∀ t, f.1 (T₀ + t) = g.1 t) (hpre : ∀ t ≤ T₀, dist (f.1 t) (g.1 0) ≤ a) :
    edist (UnboundedRayCurveSpace.project f) (UnboundedRayCurveSpace.project g) ≤
      ENNReal.ofReal (3 * a) := by
  rw [UnboundedRayCurveSpace.edist_project]
  exact localEDist_le_of_prefix f g ha hfg hpre

end ReflectedGMS.GMS
