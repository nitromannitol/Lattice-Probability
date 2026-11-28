/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module BouRabeeGwynne.BrownianFiniteStopping at commit fdb5cad; only the module paths of local imports are changed, and deprecated names are replaced. -/
import LatticeProb.Bonanno.BouRabeeGwynne.BrownianLawUniqueness
import LatticeProb.Bonanno.BouRabeeGwynne.BrownianExitStoppingTime

/-!
# Brownian Markov identity at finitely valued stopping times

This proves the actual event-factorization identity by splitting according to
the stopping time. Each slice is measurable in the full canonical past at its
time value. This is the finite dyadic step in the ball-exit argument.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace BouRabeeGwynne

lemma brownianNaturalFiltration_eq_comap (d : ℕ) (t : ℝ≥0) :
    brownianNaturalFiltration d t = MeasurableSpace.comap
      (fun (ω : BrownianPath d) (s : Iic t) ↦ ω s) inferInstance := by
  unfold brownianNaturalFiltration
  exact Filtration.natural_eq_comap _ _ _

lemma standardBrownianLaw_indepFun_shiftedPath {d : ℕ}
    {μ : Measure (BrownianPath d)} (hμ : IsStandardBrownianLaw μ) (t : ℝ≥0) :
    IndepFun (shiftedBrownianPath t)
      (fun (ω : BrownianPath d) (s : Iic t) ↦ ω s) μ := by
  have hgen : brownianPathMeasurableSpace d =
      MeasurableSpace.comap (fun (ω : BrownianPath d) (s : ℝ≥0) ↦ ω s) inferInstance :=
    ContinuousMap.measurableSpace_eq_iSup_comap_eval.trans
      (MeasurableSpace.comap_process_pi (fun s (ω : BrownianPath d) ↦ ω s)).symm
  apply (IndepFun_iff _ _ _).mpr
  intro S A hS hA
  have hS' : MeasurableSet[MeasurableSpace.comap
      (fun (ω : BrownianPath d) (s : ℝ≥0) ↦ ω (t + s) - ω t) inferInstance] S := by
    rw [hgen, MeasurableSpace.comap_comp] at hS
    exact hS
  exact (standardBrownianLaw_indepFun_shift hμ t).meas_inter hS' hA

lemma standardBrownianLaw_shift_inter_past {d : ℕ}
    {μ : Measure (BrownianPath d)} (hμ : IsStandardBrownianLaw μ) (t : ℝ≥0)
    {A S : Set (BrownianPath d)}
    (hA : MeasurableSet[brownianNaturalFiltration d t] A) (hS : MeasurableSet S) :
    μ ((shiftedBrownianPath t) ⁻¹' S ∩ A) = μ S * μ A := by
  have hA' : MeasurableSet[MeasurableSpace.comap
      (fun (ω : BrownianPath d) (s : Iic t) ↦ ω s) inferInstance] A := by
    exact (brownianNaturalFiltration_eq_comap d t) ▸ hA
  have hprod := (standardBrownianLaw_indepFun_shiftedPath hμ t).meas_inter
    (show MeasurableSet[MeasurableSpace.comap (shiftedBrownianPath t) inferInstance]
      ((shiftedBrownianPath t) ⁻¹' S) from ⟨S, hS, rfl⟩) hA'
  rw [← Measure.map_apply (measurable_shiftedBrownianPath t) hS,
    standardBrownianLaw_map_shift hμ t] at hprod
  exact hprod

lemma measurable_variable_shiftedBrownianPath {d : ℕ}
    {σ : BrownianPath d → ℝ≥0} (hσ : Measurable σ) :
    Measurable (fun ω ↦ shiftedBrownianPath (σ ω) ω) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun ω : BrownianPath d ↦ ω (σ ω + t) - ω (σ ω))
  have heval : Measurable (fun p : BrownianPath d × ℝ≥0 ↦ p.1 p.2) := by fun_prop
  exact (heval.comp (measurable_id.prodMk (hσ.add_const t))).sub
    (heval.comp (measurable_id.prodMk hσ))

private lemma measure_eq_sum_finite_time_slices {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {σ : Ω → ℝ≥0} (hσ : Measurable σ)
    (I : Finset ℝ≥0) (hI : ∀ ω, σ ω ∈ I) {A : Set Ω} (hA : MeasurableSet A) :
    μ A = ∑ t ∈ I, μ (A ∩ {ω | σ ω = t}) := by
  have hdisj : PairwiseDisjoint (↑I) (fun t ↦ A ∩ {ω | σ ω = t}) := by
    intro t ht s hs hne
    apply Set.disjoint_left.mpr
    intro ω hω hω'
    exact hne (hω.2.symm.trans hω'.2)
  have hcover : (⋃ t ∈ I, A ∩ {ω | σ ω = t}) = A := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨t, ht, hω, heq⟩ ↦ hω, fun hω ↦ ⟨σ ω, hI ω, hω, rfl⟩⟩
  calc
    μ A = μ (⋃ t ∈ I, A ∩ {ω | σ ω = t}) := congrArg μ hcover.symm
    _ = _ := measure_biUnion_finset hdisj
      (fun t ht ↦ hA.inter (hσ (measurableSet_singleton t)))

/-- Strong Markov factorization for a genuinely finitely valued stopping time.
The event `A` belongs to the stopping-time sigma algebra, so all information
available by that stopping time is retained. -/
theorem standardBrownianLaw_finiteStopping_inter {d : ℕ}
    {μ : Measure (BrownianPath d)} (hμ : IsStandardBrownianLaw μ)
    {σ : BrownianPath d → ℝ≥0}
    (hσ : IsStoppingTime (brownianNaturalFiltration d) (fun ω ↦ (σ ω : ℝ≥0∞)))
    (I : Finset ℝ≥0) (hI : ∀ ω, σ ω ∈ I)
    {A S : Set (BrownianPath d)} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hS : MeasurableSet S) :
    μ ({ω | shiftedBrownianPath (σ ω) ω ∈ S} ∩ A) = μ S * μ A := by
  have hmσ : Measurable σ := by
    have hcoe : Measurable (fun ω ↦ (σ ω : ℝ≥0∞)) := hσ.measurable'
    simpa only [Function.comp_def, ENNReal.toNNReal_coe] using
      ENNReal.measurable_toNNReal.comp hcoe
  have hmA : MeasurableSet A := hσ.measurableSpace_le _ hA
  have hslice (t : ℝ≥0) :
      MeasurableSet[brownianNaturalFiltration d t] (A ∩ {ω | σ ω = t}) := by
    have hAt := (hσ.measurableSet_inter_eq_iff A t).mp
      (hA.inter (hσ.measurableSet_eq' t))
    change MeasurableSet[brownianNaturalFiltration d t]
      (A ∩ {ω : BrownianPath d | (σ ω : ℝ≥0∞) = (t : ℝ≥0∞)}) at hAt
    simpa only [ENNReal.coe_inj] using hAt
  have hevent : MeasurableSet {ω | shiftedBrownianPath (σ ω) ω ∈ S} :=
    (measurable_variable_shiftedBrownianPath hmσ) hS
  calc
    μ ({ω | shiftedBrownianPath (σ ω) ω ∈ S} ∩ A) =
        ∑ t ∈ I, μ (({ω | shiftedBrownianPath (σ ω) ω ∈ S} ∩ A) ∩ {ω | σ ω = t}) :=
      measure_eq_sum_finite_time_slices μ hmσ I hI (hevent.inter hmA)
    _ = ∑ t ∈ I, μ ((shiftedBrownianPath t) ⁻¹' S ∩ (A ∩ {ω | σ ω = t})) := by
      apply Finset.sum_congr rfl
      intro t ht
      congr 1
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨⟨hSω, hAω⟩, hσω⟩
        exact ⟨hσω ▸ hSω, hAω, hσω⟩
      · rintro ⟨hSω, hAω, hσω⟩
        exact ⟨⟨hσω.symm ▸ hSω, hAω⟩, hσω⟩
    _ = ∑ t ∈ I, μ S * μ (A ∩ {ω | σ ω = t}) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact standardBrownianLaw_shift_inter_past hμ t (hslice t) hS
    _ = μ S * μ A := by
      rw [← Finset.mul_sum, ← measure_eq_sum_finite_time_slices μ hmσ I hI hmA]

/-- The finite-stopping factorization as an equality of actual measures. -/
theorem standardBrownianLaw_finiteStopping_map_restrict {d : ℕ}
    {μ : Measure (BrownianPath d)} (hμ : IsStandardBrownianLaw μ)
    {σ : BrownianPath d → ℝ≥0}
    (hσ : IsStoppingTime (brownianNaturalFiltration d) (fun ω ↦ (σ ω : ℝ≥0∞)))
    (I : Finset ℝ≥0) (hI : ∀ ω, σ ω ∈ I)
    {A : Set (BrownianPath d)} (hA : MeasurableSet[hσ.measurableSpace] A) :
    (μ.restrict A).map (fun ω ↦ shiftedBrownianPath (σ ω) ω) = μ A • μ := by
  have hmσ : Measurable σ := by
    have hcoe : Measurable (fun ω ↦ (σ ω : ℝ≥0∞)) := hσ.measurable'
    simpa only [Function.comp_def, ENNReal.toNNReal_coe] using
      ENNReal.measurable_toNNReal.comp hcoe
  have hm := measurable_variable_shiftedBrownianPath hmσ
  ext S hS
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS),
    Measure.smul_apply, smul_eq_mul]
  exact (standardBrownianLaw_finiteStopping_inter hμ hσ I hI hA hS).trans (mul_comm _ _)

end BouRabeeGwynne
