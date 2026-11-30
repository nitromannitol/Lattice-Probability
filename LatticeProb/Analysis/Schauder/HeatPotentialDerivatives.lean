import LatticeProb.Analysis.Schauder.HeatAverageShortTimeBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Second derivatives of a finite-time heat potential

Integrable uniform bounds on the first and second derivatives justify
differentiation under the time integral. Dominated convergence supplies
continuity of the second derivative.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

variable {d : ℕ}

private abbrev normedIntegrableOn {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (s : Set ℝ) := IntegrableOn f s

private theorem continuousOn_heatTimeSlice {F : Type*} [TopologicalSpace F]
    {g : ℝ × Euc d → F} (hg : ContinuousOn g {p | 0 < p.1}) (T : ℝ) (x : Euc d) :
    ContinuousOn (fun t => g (t, x)) (Ioo 0 T) :=
  hg.comp (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => x))).continuousOn
    (fun _ ht => ht.1)

private theorem aestronglyMeasurable_heatTimeSlice {F : Type*} [NormedAddCommGroup F]
    {g : ℝ × Euc d → F} (hg : ContinuousOn g {p | 0 < p.1}) (T : ℝ) (x : Euc d) :
    AEStronglyMeasurable (fun t => g (t, x)) (volume.restrict (Ioo 0 T)) :=
  (continuousOn_heatTimeSlice hg T x).aestronglyMeasurable measurableSet_Ioo

private theorem integrableOn_heatTimeSlice_of_bound {F : Type*} [NormedAddCommGroup F]
    {g : ℝ × Euc d → F} (hg : ContinuousOn g {p | 0 < p.1})
    (T : ℝ) (x : Euc d) {c : ℝ → ℝ} (hc : IntegrableOn c (Ioo 0 T))
    (hb : ∀ t ∈ Ioo 0 T, ‖g (t, x)‖ ≤ c t) :
    IntegrableOn (fun t => g (t, x)) (Ioo 0 T) := by
  have hJ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), t ∈ Ioo 0 T :=
    self_mem_ae_restrict measurableSet_Ioo
  exact hc.mono' (aestronglyMeasurable_heatTimeSlice hg T x)
    (hJ.mono fun t ht => hb t ht)

private theorem contDiff_two_of_derivatives
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : X → Y} {D₁ : X → X →L[ℝ] Y} {D₂ : X → X →L[ℝ] X →L[ℝ] Y}
    (h₁ : ∀ x, HasFDerivAt u (D₁ x) x)
    (h₂ : ∀ x, HasFDerivAt D₁ (D₂ x) x) (hcont : Continuous D₂) :
    ContDiff ℝ 2 u ∧ fderiv ℝ (fderiv ℝ u) = D₂ := by
  have hD₁ : fderiv ℝ u = D₁ := funext fun x => (h₁ x).fderiv
  have hD₂ : fderiv ℝ (fderiv ℝ u) = D₂ := by
    rw [hD₁]
    exact funext fun x => (h₂ x).fderiv
  have hcont₁ : ContDiff ℝ 1 (fderiv ℝ u) := by
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨?_, ?_⟩
    · rw [hD₁]
      exact fun x => (h₂ x).differentiableAt
    · rw [hD₂]
      exact hcont
  refine ⟨?_, hD₂⟩
  apply (contDiff_succ_iff_fderiv (n := 1)).mpr
  exact ⟨fun x => (h₁ x).differentiableAt, by simp, hcont₁⟩

/-- Integrate the heat average from zero to the fixed positive time. -/
noncomputable def heatPotential (T : ℝ) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ t in Ioo 0 T, heatAverage t f x

/-- The Hessian of the heat average is integrable in time at every spatial point. -/
theorem integrableOn_fderiv_fderiv_heatAverage {σ H M T : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hH : 0 ≤ H) {f : Euc d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hM : ∀ x, |f x| ≤ M) (hinc : ∀ x y, |f (x - y) - f x| ≤ H * ‖y‖ ^ σ) (x : Euc d) :
    normedIntegrableOn (fun t => fderiv ℝ (fderiv ℝ (heatAverage t f)) x) (Ioo 0 T) := by
  let c (t : ℝ) := 32 * 2 ^ ((d : ℝ) / 2) * H * t ^ (σ / 2 - 1)
  have hc : IntegrableOn c (Ioo 0 T) := by
    have h := ((intervalIntegrable_rpow' (a := 0) (b := T)
      (show (-1 : ℝ) < σ / 2 - 1 by linarith)).const_mul (32 * 2 ^ ((d : ℝ) / 2) * H)).1
    exact h.mono_set Ioo_subset_Ioc_self
  exact integrableOn_heatTimeSlice_of_bound
    (contDiffOn_fderiv_heatAverage_pos hf hfc).2.continuousOn T x hc
    (fun t ht => norm_fderiv_fderiv_heatAverage_le_of_holder
      hσ.le hσ' hH ht.1 hf hfc hM hinc x)

/-- The finite-time heat potential is (C²), with the expected formula
for its second Fréchet derivative. -/
theorem contDiff_two_heatPotential {σ H M T : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hH : 0 ≤ H) (hT : 0 < T) {f : Euc d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hM : ∀ x, |f x| ≤ M)
    (hinc : ∀ x y, |f (x - y) - f x| ≤ H * ‖y‖ ^ σ) :
    ContDiff ℝ 2 (heatPotential T f) ∧ ∀ x,
      fderiv ℝ (fderiv ℝ (heatPotential T f)) x =
        ∫ t in Ioo 0 T, fderiv ℝ (fderiv ℝ (heatAverage t f)) x := by
  have _ : 0 < T := hT
  let J := Ioo 0 T
  let ν := volume.restrict J
  let F (x : Euc d) (t : ℝ) := heatAverage t f x
  let G (x : Euc d) (t : ℝ) := fderiv ℝ (heatAverage t f) x
  let Q (x : Euc d) (t : ℝ) := fderiv ℝ (fderiv ℝ (heatAverage t f)) x
  have hmeasF (x : Euc d) : AEStronglyMeasurable (F x) ν :=
    aestronglyMeasurable_heatTimeSlice (contDiffOn_heatAverage_pos hf hfc).continuousOn T x
  obtain ⟨hGcont, hQcont⟩ := contDiffOn_fderiv_heatAverage_pos hf hfc
  have hmeasG (x : Euc d) : AEStronglyMeasurable (G x) ν :=
    aestronglyMeasurable_heatTimeSlice hGcont.continuousOn T x
  have hmeasQ (x : Euc d) : AEStronglyMeasurable (Q x) ν :=
    aestronglyMeasurable_heatTimeSlice hQcont.continuousOn T x

  obtain ⟨C, _, hCb⟩ := exists_norm_fderiv_heatAverage_le_of_abs_le (d := d)
  let b (t : ℝ) := C * M * t ^ (-1 / 2 : ℝ)
  let c (t : ℝ) := 32 * 2 ^ ((d : ℝ) / 2) * H * t ^ (σ / 2 - 1)
  have hJ : ∀ᵐ t ∂ν, t ∈ J := self_mem_ae_restrict measurableSet_Ioo
  have hb (t : ℝ) (ht : t ∈ J) (x : Euc d) : ‖G x t‖ ≤ b t :=
    hCb ht.1 hf hfc hM x
  have hc (t : ℝ) (ht : t ∈ J) (x : Euc d) : ‖Q x t‖ ≤ c t :=
    norm_fderiv_fderiv_heatAverage_le_of_holder hσ.le hσ' hH ht.1 hf hfc hM hinc x
  have hbInt : Integrable b ν := by
    have h := ((intervalIntegrable_rpow' (a := 0) (b := T)
      (show (-1 : ℝ) < -1 / 2 by norm_num)).const_mul (C * M)).1
    exact h.mono_set Ioo_subset_Ioc_self
  have hcInt : Integrable c ν := by
    have h := ((intervalIntegrable_rpow' (a := 0) (b := T)
      (show (-1 : ℝ) < σ / 2 - 1 by linarith)).const_mul (32 * 2 ^ ((d : ℝ) / 2) * H)).1
    exact h.mono_set Ioo_subset_Ioc_self
  have hFInt (x : Euc d) : Integrable (F x) ν := by
    have hμ : ν univ < ⊤ := by
      change (volume.restrict (Ioo 0 T)) univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact measure_Ioo_lt_top
    have : IsFiniteMeasure ν := ⟨hμ⟩
    exact Integrable.of_bound (hmeasF x) M (hJ.mono fun t ht => by
      rw [Real.norm_eq_abs]
      exact abs_heatAverage_le_of_abs_le ht.1 hM x)
  have hGInt (x : Euc d) : Integrable (G x) ν :=
    hbInt.mono' (hmeasG x) (hJ.mono fun t ht => hb t ht x)
  have hFdiff (t : ℝ) (ht : t ∈ J) : ContDiff ℝ 2 (heatAverage t f) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_heatAverage_pos hf hfc).of_le (by simp) |>.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht.1)
  have hU₁ (x : Euc d) : HasFDerivAt (heatPotential T f) (∫ t, G x t ∂ν) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G) (bound := b)
      (univ_mem : (univ : Set (Euc d)) ∈ 𝓝 x) (Eventually.of_forall hmeasF)
      (hFInt x) (hmeasG x) (hJ.mono fun t ht y _ => hb t ht y) hbInt ?_
    exact hJ.mono fun t ht y _ => ((hFdiff t ht).differentiable (by norm_num) y).hasFDerivAt
  have hU₂ (x : Euc d) : HasFDerivAt (fun y => ∫ t, G y t ∂ν) (∫ t, Q x t ∂ν) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := Q) (bound := c)
      (univ_mem : (univ : Set (Euc d)) ∈ 𝓝 x) (Eventually.of_forall hmeasG)
      (hGInt x) (hmeasQ x) (hJ.mono fun t ht y _ => hc t ht y) hcInt ?_
    exact hJ.mono fun t ht y _ =>
      (((hFdiff t ht).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y).hasFDerivAt
  have hC₂ : Continuous (fun x => ∫ t, Q x t ∂ν) := by
    refine continuous_of_dominated hmeasQ (fun x => hJ.mono fun t ht => hc t ht x) hcInt ?_
    exact hJ.mono fun t ht =>
      ((hFdiff t ht).fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨hU, hD₂⟩ := contDiff_two_of_derivatives hU₁ hU₂ hC₂
  exact ⟨hU, congrFun hD₂⟩

end LatticeProb.Analysis.Schauder
