import LatticeProb.Walk.ReflectedGMS.GMS.TimedStepCurveLaw
import LatticeProb.Walk.CellWalks.CellConfigScaledAffine
import LatticeProb.Walk.CellWalks.CellConfigSRWValidPaths
import LatticeProb.Prob.LevyProkhorovDistance.StoppedPathCoupling

/-!
# Interpolated walks through two choices of points in the cells

The interpolated walk `t ↦ ε X̃_{t/ε²}` of Theorem 1.16 of GMS (arXiv:1807.07515) runs through the
points `ε p(Y_n)` at the scaled jump times. Two choices `p, p'` of points in the cells give paths
which, at matched times, differ by at most the largest scaled distance `ε |p(Y_n) - p'(Y_n)|` over the
cells visited so far and the next one. While the walk stays in a window in which every cell has
scaled diameter at most `m`, the two paths are within `m` of each other, so their laws are close in
the Lévy–Prokhorov distance for the local uniform metric `dUnif`. This is the step "Other choices of
representatives differ at matched times by at most the local mesh up to leaving a compact
neighborhood" of the written proof of the uniform-start step of GMS Theorem 3.10 ("Uniform starting
points for the GMS invariance principle").

## Main results

* `dist_lineMap_lineMap_le_of_le`: two segments with endpoints within `m` stay within `m`.
* `CellConfig.interpolatedWalk_scaledJumpTime`: the interpolated walk at the scaled jump time
  `ε² T_n` is `ε p(Y_n)`.
* `CellConfig.dist_interpolatedWalk_le`: the pathwise comparison of two point choices.
* `CellConfig.levyProkhorovEDist_interpolatedWalk_le_of_bad`,
  `CellConfig.levyProkhorovEDist_interpolatedWalk_le_of_window`: the comparison of their laws.
-/

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open scoped NNReal ENNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.UnboundedRayIntervalIntegrand

noncomputable section

/-- Two segments whose initial points and whose final points are within `m` of each other stay
within `m` of each other at every common parameter in `[0, 1]`. -/
theorem dist_lineMap_lineMap_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b a' b' : E} {c m : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : dist a a' ≤ m)
    (hb : dist b b' ≤ m) :
    dist (AffineMap.lineMap a b c) (AffineMap.lineMap a' b' c) ≤ m := by
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_eq_norm]
  rw [dist_eq_norm] at ha hb
  have h : (1 - c) • a + c • b - ((1 - c) • a' + c • b') =
      (1 - c) • (a - a') + c • (b - b') := by
    simp only [smul_sub]
    abel
  calc ‖(1 - c) • a + c • b - ((1 - c) • a' + c • b')‖
      = ‖(1 - c) • (a - a') + c • (b - b')‖ := by rw [h]
    _ ≤ ‖(1 - c) • (a - a')‖ + ‖c • (b - b')‖ := norm_add_le _ _
    _ = (1 - c) * ‖a - a'‖ + c * ‖b - b'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hc1),
          Real.norm_of_nonneg hc0]
    _ ≤ (1 - c) * m + c * m :=
        add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hc1))
          (mul_le_mul_of_nonneg_left hb hc0)
    _ = m := by ring

namespace CellConfig

variable {H : CellConfig}

/-- **The interpolated walk at a scaled jump time.** At a time `t = ε² T_n` the interpolated walk
is at the scaled point `ε p(Y_n)` of the `n`-th cell. -/
theorem interpolatedWalk_scaledJumpTime (hpos : ∀ K, 0 < H.holding K) {ω : ℕ → H.cells}
    (hunb : H.JumpTimesUnbounded ω) (p : H.cells → Plane) {ε : ℝ≥0} (hε : 0 < ε) (n : ℕ)
    {t : ℝ≥0} (ht : (t : ℝ) = (ε : ℝ) ^ 2 * H.jumpTime ω n) :
    H.interpolatedWalk p ε ω t = (ε : ℝ) • p (ω n) := by
  have he : 0 < (ε : ℝ) ^ 2 := pow_pos (NNReal.coe_pos.2 hε) 2
  have hlt := mul_lt_mul_of_pos_left
    (H.jumpTime_strictMono (ω := ω) hpos (Nat.lt_succ_self n)) he
  rw [CellConfigInterpolation.interpolatedWalk_eq_lineMap_of_scaled_jumpTime H p ω hpos hunb hε
    t ht.ge (ht.le.trans hlt.le), ht, sub_self ((ε : ℝ) ^ 2 * H.jumpTime ω n), zero_div,
    AffineMap.lineMap_apply_zero]

/-- **Two point choices give close interpolated walks.** If, for every jump time `T_n` with
`ε² T_n ≤ T`, the scaled points of the `n`-th and of the `(n+1)`-st cell for `p` and for `p'` are
within `m` of each other, then the two interpolated walks are within `m` of each other at every time
`t ≤ T`. -/
theorem dist_interpolatedWalk_le (hpos : ∀ K, 0 < H.holding K) {ω : ℕ → H.cells}
    (hunb : H.JumpTimesUnbounded ω) (p p' : H.cells → Plane) {ε : ℝ≥0} (hε : 0 < ε)
    {T : ℝ≥0} {m : ℝ}
    (hm : ∀ n, (ε : ℝ) ^ 2 * H.jumpTime ω n ≤ T →
      dist ((ε : ℝ) • p (ω n)) ((ε : ℝ) • p' (ω n)) ≤ m ∧
        dist ((ε : ℝ) • p (ω (n + 1))) ((ε : ℝ) • p' (ω (n + 1))) ≤ m)
    {t : ℝ≥0} (ht : t ≤ T) :
    dist (H.interpolatedWalk p ε ω t) (H.interpolatedWalk p' ε ω t) ≤ m := by
  have he : 0 < (ε : ℝ) ^ 2 := pow_pos (NNReal.coe_pos.2 hε) 2
  obtain ⟨n, h1, h2⟩ := H.exists_mem_Ico hpos hunb
    (div_nonneg (NNReal.coe_nonneg t) he.le : 0 ≤ (t : ℝ) / (ε : ℝ) ^ 2)
  have h1' : (ε : ℝ) ^ 2 * H.jumpTime ω n ≤ t :=
    (mul_comm _ _).trans_le ((le_div_iff₀ he).1 h1)
  have h2' : (t : ℝ) ≤ (ε : ℝ) ^ 2 * H.jumpTime ω (n + 1) :=
    ((div_lt_iff₀ he).1 h2).le.trans_eq (mul_comm _ _)
  have hlt := mul_lt_mul_of_pos_left
    (H.jumpTime_strictMono (ω := ω) hpos (Nat.lt_succ_self n)) he
  obtain ⟨hn, hn1⟩ := hm n (h1'.trans (NNReal.coe_le_coe.2 ht))
  rw [CellConfigInterpolation.interpolatedWalk_eq_lineMap_of_scaled_jumpTime H p ω hpos hunb hε
      t h1' h2',
    CellConfigInterpolation.interpolatedWalk_eq_lineMap_of_scaled_jumpTime H p' ω hpos hunb hε
      t h1' h2']
  exact dist_lineMap_lineMap_le_of_le (div_nonneg (sub_nonneg.2 h1') (sub_pos.2 hlt).le)
    ((div_le_one (sub_pos.2 hlt)).2 (by linarith)) hn hn1

attribute [local instance] dUnifMetricSpace

/-- **The laws of the interpolated walks for two point choices**, in the Lévy–Prokhorov distance for
`dUnif`. If with probability at least `1 - β` the scaled points for `p` and `p'` of every cell
entered by the time `T` and of the next cell are within `m` of each other, then the laws are within
any `r ≥ β` with `T m + e^{-T} < r`. -/
theorem levyProkhorovEDist_interpolatedWalk_le_of_bad [Countable H.cells] (hrec : H.Recurrent)
    (hpos : ∀ K, 0 < H.holding K) {K₀ : H.cells} {Q : Measure (ℕ → H.cells)}
    (hQ : H.IsSRWLaw K₀ Q) (p p' : H.cells → Plane) {ε : ℝ≥0} (hε : 0 < ε) {T : ℝ≥0} {m : ℝ}
    {β r : ℝ≥0} (hr : (T : ℝ) * m + Real.exp (-(T : ℝ)) < r) (hβ : β ≤ r)
    (hbad : Q {ω | ∃ n, (ε : ℝ) ^ 2 * H.jumpTime ω n ≤ T ∧
      (m < dist ((ε : ℝ) • p (ω n)) ((ε : ℝ) • p' (ω n)) ∨
        m < dist ((ε : ℝ) • p (ω (n + 1))) ((ε : ℝ) • p' (ω (n + 1))))} ≤ β) :
    levyProkhorovEDist (Q.map fun ω => (H.interpolatedWalk p ε ω : Path 2))
      (Q.map fun ω => (H.interpolatedWalk p' ε ω : Path 2)) ≤ r := by
  have hU : AEMeasurable (fun ω => (H.interpolatedWalk p ε ω : Path 2)) Q :=
    CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ p ε
  have hV : AEMeasurable (fun ω => (H.interpolatedWalk p' ε ω : Path 2)) Q :=
    CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ p' ε
  have hjump := CellConfigWalk.ae_jumpTimesUnbounded_of_recurrent hrec hpos hQ
  rw [Measure.map_congr hU.ae_eq_mk, Measure.map_congr hV.ae_eq_mk]
  apply levyProkhorovEDist_map_le_of_bad Q hU.measurable_mk hV.measurable_mk r
  refine (measure_mono_ae ?_).trans (hbad.trans (ENNReal.coe_le_coe.2 hβ))
  filter_upwards [hU.ae_eq_mk, hV.ae_eq_mk, hjump] with ω h1 h2 h3 hω
  change (r : ℝ≥0∞) ≤ edist (hU.mk _ ω) (hV.mk _ ω) at hω
  by_contra hgood
  have hgood' : ∀ n, (ε : ℝ) ^ 2 * H.jumpTime ω n ≤ T →
      dist ((ε : ℝ) • p (ω n)) ((ε : ℝ) • p' (ω n)) ≤ m ∧
        dist ((ε : ℝ) • p (ω (n + 1))) ((ε : ℝ) • p' (ω (n + 1))) ≤ m := by
    intro n hn
    by_contra hc
    rw [not_and_or, not_le, not_le] at hc
    exact hgood ⟨n, hn, hc⟩
  have hd : ∀ t ≤ T,
      dist (H.interpolatedWalk p ε ω t) (H.interpolatedWalk p' ε ω t) ≤ m :=
    fun t ht => dist_interpolatedWalk_le hpos h3 p p' hε hgood' ht
  have hdU := dUnif_le_of_forall_dist_le T hd
  rw [← h1, ← h2, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hω
  have hdist : dist (H.interpolatedWalk p ε ω : Path 2) (H.interpolatedWalk p' ε ω : Path 2) =
      dUnif (H.interpolatedWalk p ε ω) (H.interpolatedWalk p' ε ω) := rfl
  linarith

/-- **The laws of the interpolated walks for two point choices, in a window of small cells.** Let
every cell containing a point whose scaled image is within `R + 1` of `c` have scaled diameter at
most `m ≤ 1`. If the interpolated walk for `p'` leaves the closed ball of radius `R` about `c` by the
time `T` with probability at most `β`, then the laws of the interpolated walks for `p` and for `p'`
are within any `r ≥ β` with `T m + e^{-T} < r` in the Lévy–Prokhorov distance for `dUnif`. -/
theorem levyProkhorovEDist_interpolatedWalk_le_of_window [Countable H.cells]
    (hH : H.IsCellConfiguration) (hne : ∀ K : H.cells, ∃ K' : H.cells, H.Adj K K')
    (hrec : H.Recurrent) (hpos : ∀ K, 0 < H.holding K) {K₀ : H.cells}
    {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K₀ Q) {p p' : H.cells → Plane}
    (hp : ∀ K : H.cells, p K ∈ ((K : Cell) : Set Plane))
    (hp' : ∀ K : H.cells, p' K ∈ ((K : Cell) : Set Plane)) {ε : ℝ≥0} (hε : 0 < ε)
    (c : Plane) {R m : ℝ} (hm1 : m ≤ 1)
    (hmesh : ∀ K : H.cells, ∀ x ∈ ((K : Cell) : Set Plane), dist ((ε : ℝ) • x) c ≤ R + 1 →
      ∀ y ∈ ((K : Cell) : Set Plane), ∀ y' ∈ ((K : Cell) : Set Plane),
        dist ((ε : ℝ) • y) ((ε : ℝ) • y') ≤ m)
    {T : ℝ≥0} {β r : ℝ≥0} (hr : (T : ℝ) * m + Real.exp (-(T : ℝ)) < r) (hβ : β ≤ r)
    (hleave : Q {ω | ∃ t ≤ T, R < dist (H.interpolatedWalk p' ε ω t) c} ≤ β) :
    levyProkhorovEDist (Q.map fun ω => (H.interpolatedWalk p ε ω : Path 2))
      (Q.map fun ω => (H.interpolatedWalk p' ε ω : Path 2)) ≤ r := by
  have hadj := CellConfigWalk.ae_adjacent_of_isSRWLaw H hH hne hQ
  have hjump := CellConfigWalk.ae_jumpTimesUnbounded_of_recurrent hrec hpos hQ
  refine levyProkhorovEDist_interpolatedWalk_le_of_bad hrec hpos hQ p p' hε hr hβ
    ((measure_mono_ae ?_).trans hleave)
  filter_upwards [hadj, hjump] with ω hω hj hbad
  obtain ⟨n, hn, hd⟩ := hbad
  by_contra hstay
  have hstay' : ∀ t ≤ T, dist (H.interpolatedWalk p' ε ω t) c ≤ R := by
    intro t ht
    by_contra h
    exact hstay ⟨t, ht, not_le.1 h⟩
  have hnn : 0 ≤ (ε : ℝ) ^ 2 * H.jumpTime ω n :=
    mul_nonneg (sq_nonneg _) (H.jumpTime_nonneg (ω := ω) hpos n)
  have hT : (⟨(ε : ℝ) ^ 2 * H.jumpTime ω n, hnn⟩ : ℝ≥0) ≤ T := NNReal.coe_le_coe.1 hn
  have h0 := hstay' _ hT
  rw [interpolatedWalk_scaledJumpTime hpos hj p' hε n (t := ⟨_, hnn⟩) rfl] at h0
  have hpn := hmesh (ω n) (p' (ω n)) (hp' _) (by linarith) (p (ω n)) (hp _) (p' (ω n)) (hp' _)
  obtain ⟨w, hw1, hw2⟩ := hH.adj_inter _ _ (hω n)
  have hwm := hmesh (ω n) (p' (ω n)) (hp' _) (by linarith) w hw1 (p' (ω n)) (hp' _)
  have hwc : dist ((ε : ℝ) • w) c ≤ R + 1 :=
    (dist_triangle _ ((ε : ℝ) • p' (ω n)) _).trans (by linarith)
  have hpn1 := hmesh (ω (n + 1)) w hw2 hwc (p (ω (n + 1))) (hp _) (p' (ω (n + 1))) (hp' _)
  rcases hd with hd | hd <;> linarith

end CellConfig

end

end ReflectedGMS.GMS
