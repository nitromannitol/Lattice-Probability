import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWBoundaryGapGenerator
import LatticeProb.LQG.QuantumZipper.Proofs.Probability.Girsanov.DynkinStop
import LatticeProb.LQG.QuantumZipper.Proofs.Probability.Williams.MarkovHit
import LatticeProb.LQG.QuantumZipper.Proofs.Thm11.NonSwallowing

/-!
# A stopped bound for the real Loewner gap ratio

On a closed region of positive, strictly ordered coordinates, the gap
power is nonnegative and its generator is nonpositive. Stopping when
the ratio reaches a threshold bounds the probability of reaching it.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.Dynkin

/-- The positive bounded region used before stopping the gap computation. -/
def realGapBox (c g M : ℝ) : Set (ℝ × ℝ) :=
  {z | c ≤ z.1 ∧ z.1 + g ≤ z.2 ∧ z.2 ≤ M}

/-- Stop on the boundary of the region or at gap ratio `a`. -/
def realGapStop (c g M a : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ≤ c ∨ z.2 ≤ z.1 + g ∨ M ≤ z.2 ∨ z.1 ≤ (1 - a) * z.2}

/-- The gap ratio raised to the SLE boundary exponent. -/
def realGapPower (κ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - z.1 / z.2) ^ (8 / κ - 1)

private theorem isClosed_realGapBox (c g M : ℝ) : IsClosed (realGapBox c g M) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le (continuous_fst.add continuous_const) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

private theorem isClosed_realGapStop (c g M a : ℝ) : IsClosed (realGapStop c g M a) :=
  (isClosed_le continuous_fst continuous_const).union
    ((isClosed_le continuous_snd (continuous_fst.add continuous_const)).union
      ((isClosed_le continuous_const continuous_snd).union
        (isClosed_le continuous_fst (continuous_const.mul continuous_snd))))

private theorem isOpen_positiveOrdered :
    IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)

private theorem realGapBox_subset_positiveOrdered {c g M : ℝ} (hc : 0 < c) (hg : 0 < g) :
    realGapBox c g M ⊆ {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} := by
  intro z hz
  exact ⟨hc.trans_le hz.1, (lt_add_of_pos_right _ hg).trans_le hz.2.1⟩

private theorem realGapPower_mem_Icc {p : ℝ} (hp : 0 ≤ p) {z : ℝ × ℝ}
    (hx : 0 < z.1) (hxy : z.1 < z.2) :
    (1 - z.1 / z.2) ^ p ∈ Icc 0 1 := by
  have hy : 0 < z.2 := hx.trans hxy
  have hr : 0 ≤ 1 - z.1 / z.2 := sub_nonneg.2 ((div_le_one hy).2 hxy.le)
  exact ⟨Real.rpow_nonneg hr p, Real.rpow_le_one hr (sub_le_self _ (by positivity)) hp⟩

private theorem contDiffOn_realGapPower (κ : ℝ) :
    ContDiffOn ℝ 3 (realGapPower κ) {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} := by
  unfold realGapPower
  have hy (z : ℝ × ℝ) (hz : 0 < z.1 ∧ z.1 < z.2) : 0 < z.2 := hz.1.trans hz.2
  have hratio : ContDiffOn ℝ 3 (fun z : ℝ × ℝ => 1 - z.1 / z.2)
      {z | 0 < z.1 ∧ z.1 < z.2} :=
    contDiffOn_const.sub (contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn
      (fun z hz => (hy z hz).ne'))
  exact hratio.rpow_const_of_ne (fun z hz => (sub_pos.2 ((div_lt_one (hy z hz)).2 hz.2)).ne')

private theorem mem_realGapBox_before_stop {Ω : Type*} {U : ℝ≥0 → Ω → ℝ × ℝ}
    {c g M a : ℝ} (hUc : ∀ ω, Continuous (U · ω))
    (hU0 : ∀ ω, U 0 ω ∈ realGapBox c g M)
    (ω : Ω) (t : ℝ≥0) (hs : ∀ s < t, U s ω ∉ realGapStop c g M a) :
    U t ω ∈ realGapBox c g M := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
  · rw [← h0]
    exact hU0 ω
  have hS : IsClosed {s : ℝ≥0 | U s ω ∈ realGapBox c g M} :=
    (isClosed_realGapBox c g M).preimage (hUc ω)
  have hsub : Iio t ⊆ {s : ℝ≥0 | U s ω ∈ realGapBox c g M} := by
    intro s hst
    have h := hs s hst
    simp only [realGapStop, mem_ofPred_eq, not_or, not_le] at h
    exact ⟨h.1.le, h.2.1.le, h.2.2.1.le⟩
  have h := hS.closure_subset_iff.2 hsub
  rw [closure_Iio' (a := t) ⟨0, hpos⟩] at h
  exact h (le_refl t)

/-- Reaching the gap threshold on a path that stays strictly inside the
localization box makes the stopped ratio meet the same threshold. -/
theorem gap_threshold_at_stop_of_exists {Ω : Type*} {U : ℝ≥0 → Ω → ℝ × ℝ}
    (hUc : ∀ ω, Continuous (U · ω)) {c g M a : ℝ} {t T : ℝ≥0} {ω : Ω} (ht : t ≤ T)
    (hinside : ∀ s ≤ t, c < (U s ω).1 ∧ (U s ω).1 + g < (U s ω).2 ∧ (U s ω).2 < M)
    (hhit : (U t ω).1 ≤ (1 - a) * (U t ω).2) :
    let z := U (hittingBtwn U (realGapStop c g M a) 0 T ω) ω
    z.1 ≤ (1 - a) * z.2 := by
  have htHit : U t ω ∈ realGapStop c g M a := Or.inr (Or.inr (Or.inr hhit))
  have hstop := Williams.mem_hittingBtwn_of_isClosed hUc (isClosed_realGapStop c g M a)
    ⟨t, ⟨zero_le, ht⟩, htHit⟩
  have hle := hittingBtwn_le_of_mem (zero_le : (0 : ℝ≥0) ≤ t) ht htHit
  obtain ⟨h1, h2, h3⟩ := hinside _ hle
  exact ((hstop.resolve_left h1.not_ge).resolve_left h2.not_ge).resolve_left h3.not_ge

/-- The probability of reaching the gap threshold before leaving the
positive box is at most the initial gap power divided by the threshold power. -/
theorem measure_gap_threshold_at_stop_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ t, Measurable (B t)) {κ c g M a x y : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8)
    (hc : 0 < c) (hg : 0 < g) (ha : 0 < a) (hxyK : (x, y) ∈ realGapBox c g M)
    {b : ℝ × ℝ → ℝ × ℝ} {Lb : ℝ≥0} {Mb : ℝ}
    (hb : LipschitzWith Lb b) (hbM : ∀ z, ‖b z‖ ≤ Mb)
    (hbK : ∀ z ∈ realGapBox c g M, b z = (2 / z.1, 2 / z.2))
    {U : ℝ≥0 → Ω → ℝ × ℝ} (hU0 : ∀ ω, U 0 ω = (x, y))
    (hU : ∀ ω (t : ℝ≥0), U t ω = (x, y) + (∫ r in (0 : ℝ)..t, b (U r.toNNReal ω))
      + B t ω • (-Real.sqrt κ, -Real.sqrt κ)) (T : ℝ≥0) :
    P {ω | let z := U (hittingBtwn U (realGapStop c g M a) 0 T ω) ω
           z.1 ≤ (1 - a) * z.2} ≤
      ENNReal.ofReal (realGapPower κ (x, y) / a ^ (8 / κ - 1)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let p := 8 / κ - 1
  have hp : 0 < p := by dsimp [p]; rw [sub_pos, lt_div_iff₀ hκ]; linarith
  let 𝓕 := NonSwallow.bmFilt hBm
  let τ : Ω → ℝ≥0 := fun ω => hittingBtwn U (realGapStop c g M a) 0 T ω
  have hUc := Dynkin.continuous_of_integralEq hBc hb.continuous hbM hU
  have hUm := Dynkin.measurable_of_integralEq 𝓕 (NonSwallow.bmFilt_adapted hBm)
    hBc hb hbM hU hUc
  have hprog : IsStronglyProgressive 𝓕 U :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hUm t).stronglyMeasurable) hUc
  have hτ : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) :=
    ItoLite.isStoppingTime_hittingBtwn_of_isClosed hUm hUc (isClosed_realGapStop c g M a) T
  have hUK (ω : Ω) (t : ℝ≥0) (_ : t ≤ T) (hs : ∀ s < t, U s ω ∉ realGapStop c g M a) :
      U t ω ∈ realGapBox c g M :=
    mem_realGapBox_before_stop hUc (fun ω => by simpa only [hU0 ω] using hxyK) ω t hs
  have hKτ (ω : Ω) : U (τ ω) ω ∈ realGapBox c g M :=
    hUK ω _ (hittingBtwn_le ω) (fun s hs => notMem_of_lt_hittingBtwn hs zero_le)
  have hKO := realGapBox_subset_positiveOrdered (M := M) hc hg
  have hFM (z : ℝ × ℝ) (hz : z ∈ realGapBox c g M) : |realGapPower κ z| ≤ 1 := by
    have h := realGapPower_mem_Icc hp.le (hKO hz).1 (hKO hz).2
    exact (abs_of_nonneg h.1).trans_le h.2
  have hLF (z : ℝ × ℝ) (hz : z ∈ realGapBox c g M) (_ : z ∉ realGapStop c g M a) :
      dynkinGen b (-Real.sqrt κ, -Real.sqrt κ) (realGapPower κ) z ≤ 0 := by
    rcases z with ⟨u, v⟩
    change dynkinGen b (-Real.sqrt κ, -Real.sqrt κ)
      (fun w : ℝ × ℝ => (1 - w.1 / w.2) ^ (8 / κ - 1)) (u, v) ≤ 0
    unfold dynkinGen
    rw [hbK _ hz]
    exact dynkinGen_boundary_gap_rpow_nonpos hκ hκ8 (hKO hz).1 (hKO hz).2
  have hExp : ∫ ω, realGapPower κ (U (τ ω) ω) ∂P ≤ realGapPower κ (x, y) := by
    have h := Girsanov.integral_mul_localDynkin_stopped_le hB hBc 𝓕
      (NonSwallow.bmFilt_adapted hBm) (NonSwallow.bmFilt_le_past hBm) hb hbM hU
      isOpen_positiveOrdered (isClosed_realGapStop c g M a) (isClosed_realGapBox c g M)
      hKO (contDiffOn_realGapPower κ) hLF T hUK hFM
      (isStoppingTime_const 𝓕 (0 : ℝ≥0)) hτ (fun _ => WithTop.coe_le_coe.2 zero_le)
      (fun _ => le_rfl) (Y := fun _ => 1) measurable_const (fun _ => zero_le_one)
      (CY := 1) (fun _ => le_rfl)
    have hr : (fun ω => realGapPower κ (U 0 ω)) = fun _ => realGapPower κ (x, y) :=
      funext fun ω => congrArg (realGapPower κ) (hU0 ω)
    simpa only [one_mul, stoppedValue, ItoLite.untopA_coe_nnreal, hr, MeasureTheory.integral_const,
      probReal_univ, smul_eq_mul] using h
  let F : Ω → ℝ := fun ω => realGapPower κ (U (τ ω) ω)
  have hmτ : Measurable (fun ω => U (τ ω) ω) :=
    (measurable_stoppedValue hprog hτ).mono hτ.measurableSpace_le le_rfl
  have hFm : Measurable F :=
    (measurable_const.sub ((measurable_fst.comp hmτ).div (measurable_snd.comp hmτ))).pow_const p
  have hF0 (ω : Ω) : 0 ≤ F ω := (realGapPower_mem_Icc hp.le (hKO (hKτ ω)).1
    (hKO (hKτ ω)).2).1
  have hFi : Integrable F P :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all P fun ω => by
      simpa only [Real.norm_eq_abs] using hFM _ (hKτ ω))
  have haP : 0 < a ^ p := Real.rpow_pos_of_pos ha _
  have hcomp : {ω | let z := U (τ ω) ω; z.1 ≤ (1 - a) * z.2} ⊆ {ω | a ^ p ≤ F ω} := by
    intro ω hw
    let z := U (τ ω) ω
    have hy : 0 < z.2 := (hKO (hKτ ω)).1.trans (hKO (hKτ ω)).2
    have hr : a ≤ 1 - z.1 / z.2 := by
      have h := (div_le_iff₀ hy).2 hw
      linarith
    exact Real.rpow_le_rpow ha.le hr hp.le
  apply (measure_mono hcomp).trans
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hF0) hFi (a ^ p)
  have hm' : P.real {ω | a ^ p ≤ F ω} ≤ realGapPower κ (x, y) / a ^ p :=
    (le_div_iff₀ haP).2 (by simpa only [mul_comm] using hm.trans hExp)
  exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.le.trans (ENNReal.ofReal_le_ofReal hm')

end QuantumZipper.Thm18Asm.LWFar
