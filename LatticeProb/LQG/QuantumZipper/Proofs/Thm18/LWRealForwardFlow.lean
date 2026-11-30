/- The ODE construction and uniqueness arguments are adapted from Leonardo Bonanno's
   lean-formalizations (https://github.com/leobon12/lean-formalizations), modules
   QuantumZipper.Proofs.Loewner.RealLine and QuantumZipper.Proofs.Loewner.ForwardHolo
   at commit fdb5cad. -/
import LatticeProb.LQG.QuantumZipper.Proofs.Loewner.RealLine
import LatticeProb.LQG.QuantumZipper.Proofs.Loewner.ForwardHolo

/-!
# Positive real forward Loewner solutions

The positive centered real flow solves the forward Loewner integral equation.
The construction uses the globally bounded Lipschitz drift `2 / max c u`.
-/

noncomputable section

open Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology ENNReal NNReal

namespace QuantumZipper.Thm18Asm.LWFar

/-- A positive real solution of the centered forward Loewner equation on `[0,T]`. -/
def IsRealFwdSol (W : ℝ → ℝ) (x T : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Icc (0 : ℝ) T,
    0 < u t ∧ u t = x - W t + ∫ s in (0 : ℝ)..t, 2 / u s

/-- Restriction of a positive forward solution to an earlier time. -/
theorem isRealFwdSol_restrict {W : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℝ}
    (h : IsRealFwdSol W x T u) {t : ℝ} (ht : t ≤ T) : IsRealFwdSol W x t u :=
  ⟨h.1.mono (Icc_subset_Icc_right ht), fun s hs => h.2 s (Icc_subset_Icc_right ht hs)⟩

/-- The initial value of a positive forward solution. -/
theorem isRealFwdSol_zero {W : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℝ}
    (h : IsRealFwdSol W x T u) (hT : 0 ≤ T) : u 0 = x - W 0 := by
  have h0 := (h.2 0 ⟨le_rfl, hT⟩).2
  simpa only [integral_same, add_zero] using h0

/-- A positive solution has a positive uniform lower bound on its compact time interval. -/
theorem exists_pos_le_isRealFwdSol {W : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℝ}
    (h : IsRealFwdSol W x T u) (hT : 0 ≤ T) :
    ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) T, c ≤ u t := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) h.1
  exact ⟨u t, (h.2 t ht).1, fun s hs => hmin hs⟩

/-- The bounded real forward field, written for the uncentered coordinate. -/
def realFwdField (W : ℝ → ℝ) (c t y : ℝ) : ℝ := 2 / max c (y - W t)

/-- The truncated forward field is bounded by `2/c`. -/
theorem abs_realFwdField_le {W : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (t y : ℝ) :
    |realFwdField W c t y| ≤ 2 / c := by
  have hm : 0 < max c (y - W t) := hc.trans_le (le_max_left _ _)
  rw [realFwdField, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hm]
  exact div_le_div_of_nonneg_left (by norm_num) hc (le_max_left _ _)

/-- The truncated forward field is globally Lipschitz in its spatial variable. -/
theorem lipschitz_realFwdField {W : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (t : ℝ) :
    LipschitzWith (Real.toNNReal (2 / c ^ 2)) (realFwdField W c t) := by
  apply LipschitzWith.of_dist_le_mul
  intro y₁ y₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have h := RealLine.abs_neg_two_div_sub_le hc
    (show c ≤ |max c (y₁ - W t)| by rw [abs_of_pos (hc.trans_le (le_max_left _ _))]; exact le_max_left _ _)
    (show c ≤ |max c (y₂ - W t)| by rw [abs_of_pos (hc.trans_le (le_max_left _ _))]; exact le_max_left _ _)
  have he : -2 / max c (y₁ - W t) - -2 / max c (y₂ - W t) =
      -(realFwdField W c t y₁ - realFwdField W c t y₂) := by
    simp only [realFwdField]
    ring
  rw [he, abs_neg] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := abs_max_sub_max_le_abs (y₁ - W t) (y₂ - W t) c
  simpa only [max_comm c, sub_sub_sub_cancel_right] using hm

/-- The truncated forward field is continuous in time for a continuous driver. -/
theorem continuous_realFwdField {W : ℝ → ℝ} (hW : Continuous W) {c : ℝ} (hc : 0 < c)
    (y : ℝ) : Continuous (fun t => realFwdField W c t y) := by
  unfold realFwdField
  exact continuous_const.div (continuous_const.max (continuous_const.sub hW))
    (fun t => (hc.trans_le (le_max_left _ _)).ne')

/-- The truncated real forward equation has a solution on every bounded interval. -/
theorem exists_tamed_realFwdSol {W : ℝ → ℝ} (hW : Continuous W) {c T : ℝ}
    (hc : 0 < c) (hT : 0 ≤ T) (x : ℝ) :
    ∃ v : ℝ → ℝ, v 0 = x ∧ ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt v (realFwdField W c t (v t)) (Icc 0 T) t := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  set t0 : Icc (0 : ℝ) T := ⟨0, h0mem⟩ with ht0def
  have ht0 : (t0 : ℝ) = 0 := rfl
  have hf : IsPicardLindelof (realFwdField W c) t0 x (Real.toNNReal (2 / c * T)) 0
      (Real.toNNReal (2 / c)) (Real.toNNReal (2 / c ^ 2)) := by
    refine ⟨fun t _ => (lipschitz_realFwdField hc t).lipschitzOnWith,
      fun y _ => (continuous_realFwdField hW hc y).continuousOn, ?_, ?_⟩
    · intro t _ y _
      rw [Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
      exact abs_realFwdField_le hc t y
    · simp only [ht0, sub_zero, NNReal.coe_zero, max_eq_left hT,
        Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / c),
        Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / c * T), le_refl]
  have hx : x ∈ closedBall x ((0 : ℝ≥0) : ℝ) := mem_closedBall_self le_rfl
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, ?_, ?_⟩
  · show α.compProj (t0 : ℝ) = x
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc t0.2 hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ ht' => α.compProj_mem_closedBall hf.mul_max_le)
      x ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- A continuous driver started at zero has a local positive forward solution from `x > 0`. -/
theorem exists_isRealFwdSol_local {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {x : ℝ} (hx : 0 < x) : ∃ T > 0, ∃ u, IsRealFwdSol W x T u := by
  let c := x / 2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨v, hv0, hvd⟩ := exists_tamed_realFwdSol hW hc (T := 1) (by norm_num) x
  have hvc : ContinuousOn v (Icc (0 : ℝ) 1) := fun t ht => (hvd t ht).continuousWithinAt
  let u : ℝ → ℝ := fun t => v t - W t
  have huc : ContinuousOn u (Icc (0 : ℝ) 1) := hvc.sub hW.continuousOn
  have hu0 : u 0 = x := by simp [u, hv0, hW0]
  obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousWithinAt_iff.1 (huc 0 ⟨le_rfl, by norm_num⟩)
    (x / 2) (by positivity)
  let T := min (δ / 2) (1 / 2)
  have hT : 0 < T := by dsimp [T]; positivity
  have hT1 : T ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT1
  have hulow : ∀ t ∈ Icc (0 : ℝ) T, c ≤ u t := by
    intro t ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have h := min_le_left (δ / 2) (1 / 2 : ℝ)
      dsimp only [T] at ht
      linarith [ht.2]
    have h := hδprop (hsub ht) hdist
    rw [hu0, Real.dist_eq] at h
    have := (abs_lt.1 h).1
    dsimp only [c]
    linarith
  have hucont : ContinuousOn u (Icc (0 : ℝ) T) := huc.mono hsub
  have hderiv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt v (2 / u t) (Icc 0 T) t := by
    intro t ht
    have h := (hvd t (hsub ht)).mono hsub
    have he : realFwdField W c t (v t) = 2 / u t := by
      simp only [realFwdField, u, max_eq_right (hulow t ht)]
    rwa [he] at h
  refine ⟨T, hT, u, hucont, fun t ht => ⟨hc.trans_le (hulow t ht), ?_⟩⟩
  have hsubt : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hder : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt v (2 / u s) s := by
    intro s hs
    exact (hderiv s (hsubt (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hint : IntervalIntegrable (fun s => (2 : ℝ) / u s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_const.div (hucont.mono hsubt)
      (fun s hs => (hc.trans_le (hulow s (hsubt hs))).ne')
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le ht.1 (hvc.mono (hsubt.trans hsub)) hder hint
  rw [hv0] at hFTC
  show v t - W t = x - W t + ∫ s in (0 : ℝ)..t, 2 / u s
  linarith

/-- The shifted forward solution has derivative `2/u` on its existence interval. -/
theorem isRealFwdSol_hasDerivWithinAt {W : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℝ}
    (h : IsRealFwdSol W x T u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => u s + W s) (2 / u t) (Icc 0 T) t := by
  have hc : ContinuousOn (fun s => (2 : ℝ) / u s) (Icc 0 T) :=
    continuousOn_const.div h.1 (fun s hs => (h.2 s hs).1.ne')
  have : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hint : IntervalIntegrable (fun s => (2 : ℝ) / u s) volume 0 t :=
    (hc.mono hsub).intervalIntegrable
  have hder : HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, (2 : ℝ) / u s) (2 / u t)
      (Icc 0 T) t := integral_hasDerivWithinAt_right hint
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  refine (hder.const_add x).congr_of_mem (fun s hs => ?_) ht
  have he := (h.2 s hs).2
  show u s + W s = x + ∫ r in (0 : ℝ)..s, (2 : ℝ) / u r
  rw [he]
  ring

private theorem lipschitzOnWith_realFwdField {c : ℝ} (hc : 0 < c) (w : ℝ) :
    LipschitzOnWith (Real.toNNReal (2 / c ^ 2)) (fun y : ℝ => 2 / (y - w))
      {y | c ≤ |y - w|} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y₁ hy₁ y₂ hy₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have h := RealLine.abs_neg_two_div_sub_le hc hy₁ hy₂
  have he : -2 / (y₁ - w) - -2 / (y₂ - w) = -(2 / (y₁ - w) - 2 / (y₂ - w)) := by ring
  rw [he, abs_neg, show y₁ - w - (y₂ - w) = y₁ - y₂ by ring] at h
  exact h

private theorem fwd_deriv_Ici {W : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℝ}
    (h : IsRealFwdSol W x T u) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) :
    HasDerivWithinAt (fun s => u s + W s)
      ((fun t y => 2 / (y - W t)) t ((fun s => u s + W s) t)) (Ici t) t := by
  show HasDerivWithinAt (fun s => u s + W s) (2 / (u t + W t - W t)) (Ici t) t
  rw [add_sub_cancel_right]
  exact (isRealFwdSol_hasDerivWithinAt h ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)

private theorem fwd_deriv_Iic {W : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℝ}
    (h : IsRealFwdSol W x T u) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => u s + W s)
      ((fun t y => 2 / (y - W t)) t ((fun s => u s + W s) t)) (Iic t) t := by
  show HasDerivWithinAt (fun s => u s + W s) (2 / (u t + W t - W t)) (Iic t) t
  rw [add_sub_cancel_right]
  exact (isRealFwdSol_hasDerivWithinAt h ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE_of_mem ht)

private theorem fwd_mem {W : ℝ → ℝ} {T c : ℝ} {u : ℝ → ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) T, c ≤ |u t|) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (fun s => u s + W s) t ∈ (fun t => {y | c ≤ |y - W t|}) t := by
  show c ≤ |u t + W t - W t|
  rw [add_sub_cancel_right]
  exact hu t ht

/-- Positive solutions with the same initial point agree on their common interval. -/
theorem isRealFwdSol_unique {W : ℝ → ℝ} (hW : Continuous W) {x T : ℝ} (hT : 0 ≤ T)
    {u₁ u₂ : ℝ → ℝ} (h₁ : IsRealFwdSol W x T u₁) (h₂ : IsRealFwdSol W x T u₂) :
    EqOn u₁ u₂ (Icc 0 T) := by
  obtain ⟨c₁, hc₁, hcu₁⟩ := exists_pos_le_isRealFwdSol h₁ hT
  obtain ⟨c₂, hc₂, hcu₂⟩ := exists_pos_le_isRealFwdSol h₂ hT
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hb₁ : ∀ t ∈ Icc (0 : ℝ) T, min c₁ c₂ ≤ |u₁ t| := fun t ht => by
    rw [abs_of_pos (h₁.2 t ht).1]
    exact (min_le_left _ _).trans (hcu₁ t ht)
  have hb₂ : ∀ t ∈ Icc (0 : ℝ) T, min c₁ c₂ ≤ |u₂ t| := fun t ht => by
    rw [abs_of_pos (h₂.2 t ht).1]
    exact (min_le_right _ _).trans (hcu₂ t ht)
  have key := ODE_solution_unique_of_mem_Icc_right
    (fun t _ => lipschitzOnWith_realFwdField hc (W t))
    (h₁.1.add hW.continuousOn) (fun t ht => fwd_deriv_Ici h₁ ht)
    (fun t ht => fwd_mem hb₁ (Ico_subset_Icc_self ht))
    (h₂.1.add hW.continuousOn) (fun t ht => fwd_deriv_Ici h₂ ht)
    (fun t ht => fwd_mem hb₂ (Ico_subset_Icc_self ht))
    (by show u₁ 0 + W 0 = u₂ 0 + W 0
        rw [isRealFwdSol_zero h₁ hT, isRealFwdSol_zero h₂ hT])
  intro t ht
  exact add_right_cancel (key ht)

/-- Two positive solutions agreeing at a later time have the same starting point. -/
theorem eq_of_isRealFwdSol_eq {W : ℝ → ℝ} (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T)
    {x₁ x₂ : ℝ} {u₁ u₂ : ℝ → ℝ} (h₁ : IsRealFwdSol W x₁ T u₁)
    (h₂ : IsRealFwdSol W x₂ T u₂) (hTe : u₁ T = u₂ T) : x₁ = x₂ := by
  obtain ⟨c₁, hc₁, hcu₁⟩ := exists_pos_le_isRealFwdSol h₁ hT
  obtain ⟨c₂, hc₂, hcu₂⟩ := exists_pos_le_isRealFwdSol h₂ hT
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hb₁ : ∀ t ∈ Icc (0 : ℝ) T, min c₁ c₂ ≤ |u₁ t| := fun t ht => by
    rw [abs_of_pos (h₁.2 t ht).1]
    exact (min_le_left _ _).trans (hcu₁ t ht)
  have hb₂ : ∀ t ∈ Icc (0 : ℝ) T, min c₁ c₂ ≤ |u₂ t| := fun t ht => by
    rw [abs_of_pos (h₂.2 t ht).1]
    exact (min_le_right _ _).trans (hcu₂ t ht)
  have key := ODE_solution_unique_of_mem_Icc_left
    (fun t _ => lipschitzOnWith_realFwdField hc (W t))
    (h₁.1.add hW.continuousOn) (fun t ht => fwd_deriv_Iic h₁ ht)
    (fun t ht => fwd_mem hb₁ (Ioc_subset_Icc_self ht))
    (h₂.1.add hW.continuousOn) (fun t ht => fwd_deriv_Iic h₂ ht)
    (fun t ht => fwd_mem hb₂ (Ioc_subset_Icc_self ht))
    (by show u₁ T + W T = u₂ T + W T
        rw [hTe])
  have h0 : u₁ 0 + W 0 = u₂ 0 + W 0 := key ⟨le_rfl, hT⟩
  rw [isRealFwdSol_zero h₁ hT, isRealFwdSol_zero h₂ hT] at h0
  linarith

/-- Positive forward solutions preserve the strict order of their starting points. -/
theorem isRealFwdSol_lt {W : ℝ → ℝ} (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T)
    {x₁ x₂ : ℝ} {u₁ u₂ : ℝ → ℝ} (h₁ : IsRealFwdSol W x₁ T u₁)
    (h₂ : IsRealFwdSol W x₂ T u₂) (hx : x₁ < x₂) : u₁ T < u₂ T := by
  by_contra hcon
  push Not at hcon
  have hd : ContinuousOn (fun t => u₂ t - u₁ t) (Icc 0 T) := h₂.1.sub h₁.1
  have hmem : (0 : ℝ) ∈ Icc ((fun t => u₂ t - u₁ t) T) ((fun t => u₂ t - u₁ t) 0) := by
    show u₂ T - u₁ T ≤ 0 ∧ 0 ≤ u₂ 0 - u₁ 0
    rw [isRealFwdSol_zero h₁ hT, isRealFwdSol_zero h₂ hT]
    constructor <;> linarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hT hd hmem
  have he : u₁ s = u₂ s := by simp only at hs0; linarith
  have h := eq_of_isRealFwdSol_eq hW hs.1 (isRealFwdSol_restrict h₁ hs.2)
    (isRealFwdSol_restrict h₂ hs.2) he
  linarith

end QuantumZipper.Thm18Asm.LWFar
