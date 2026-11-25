import LatticeProb.Bonanno.MatedCRTHarmonic.HarmonicInfinity.Chain

/-!
# Hitting probabilities are bounded by superharmonic majorants

For a Markov chain on a countable state space, the probability that the chain started at `z`
visits a set `I` and first does so in `W` is at most `h z`, for every function `h ≥ 0` which is
superharmonic off `I` and at least `1` on `I ∩ W`. This is the bound used for the hitting
probability `u(H) = P_H(T_{A_1} < T_{A_0})` in the Dirichlet argument for uniform starting points
in the GMS invariance principle ("Uniform starting points for the GMS invariance principle",
section "From area fraction to all graph starts"; GMS, arXiv:1807.07515, proof of Lemma 2.17).

The proof truncates the hitting time: by induction on `n`, the probability of the event with
`T_I ≤ n` is at most `h z`, by the first-step decomposition of the path law; the event is the
increasing union of these truncations.

## Main results

* `chainLaw_hitEvent_le_of_superharmonic`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ReflectedGMS.GMS

open MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity

theorem add_one_le_natCast_succ_iff (t : ℕ∞) (n : ℕ) :
    t + 1 ≤ ((n + 1 : ℕ) : ℕ∞) ↔ t ≤ n := by
  induction t using ENat.recTopCoe with
  | top => simp
  | coe m =>
    norm_cast
    omega

section PathFacts

variable {S : Type*}

/-- The hitting event of `I` in `W` with hitting time at most `n`. -/
def hitEventLE (I W : Set S) (n : ℕ) : Set (ℕ → S) :=
  hitEvent I W ∩ {ω | hitTime I ω ≤ n}

theorem hitEventLE_mono (I W : Set S) : Monotone (hitEventLE I W) := by
  intro m n hmn ω hω
  refine ⟨hω.1, ?_⟩
  have h2 : hitTime I ω ≤ (m : ℕ∞) := hω.2
  show hitTime I ω ≤ (n : ℕ∞)
  exact h2.trans (Nat.cast_le.2 hmn)

theorem iUnion_hitEventLE (I W : Set S) : (⋃ n, hitEventLE I W n) = hitEvent I W := by
  ext ω
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hω⟩
    exact hω.1
  · intro hω
    refine ⟨(hitTime I ω).toNat, hω, ?_⟩
    show hitTime I ω ≤ ((hitTime I ω).toNat : ℕ∞)
    rw [coe_toNat_hitTime hω.1]

theorem consPath_preimage_hitEventLE {I : Set S} (W : Set S) {z : S} (hz : z ∉ I) (n : ℕ) :
    consPath z ⁻¹' hitEventLE I W (n + 1) = hitEventLE I W n := by
  ext q
  simp only [hitEventLE, mem_preimage, mem_inter_iff, mem_ofPred_eq,
    consPath_mem_hitEvent_iff hz, hitTime_consPath_of_notMem hz, add_one_le_natCast_succ_iff]

end PathFacts

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]

theorem measurableSet_hitEventLE (I W : Set S) (n : ℕ) : MeasurableSet (hitEventLE I W n) := by
  refine (measurableSet_hitEvent I W).inter ?_
  have h := isStoppingTime_hitTime (S := S) (A := I) MeasurableSet.of_discrete n
  exact measurableSet_of_measurableSet_piLE h

variable [Countable S] (κ : Kernel S S) [IsMarkovKernel κ]

theorem chainLaw_hitEvent_eq_zero_of_mem_of_notMem {I W : Set S} {z : S} (hzI : z ∈ I)
    (hzW : z ∉ W) : chainLaw κ z (hitEvent I W) = 0 := by
  refine measure_mono_null (t := {ω : ℕ → S | ω 0 ≠ z}) ?_ ?_
  · intro ω hω h0
    have h0' : hitTime I ω = ((0 : ℕ) : ℕ∞) := by
      rw [Nat.cast_zero]
      exact hitTime_eq_zero_iff.2 (h0 ▸ hzI)
    have := hω.2
    rw [stopState_eq_of_eq h0', h0] at this
    exact hzW this
  · have h := chainLaw_ae_start κ z
    rw [ae_iff] at h
    simpa only [ne_eq] using h

theorem chainLaw_hitEventLE_zero_eq_zero {I : Set S} (W : Set S) {z : S} (hz : z ∉ I) :
    chainLaw κ z (hitEventLE I W 0) = 0 := by
  refine measure_mono_null (t := {ω : ℕ → S | ω 0 ≠ z}) ?_ ?_
  · intro ω hω h0
    have h1 : hitTime I ω ≤ ((0 : ℕ) : ℕ∞) := hω.2
    rw [Nat.cast_zero, nonpos_iff_eq_zero, hitTime_eq_zero_iff, h0] at h1
    exact hz h1
  · have h := chainLaw_ae_start κ z
    rw [ae_iff] at h
    simpa only [ne_eq] using h

/-- **Hitting probabilities are bounded by superharmonic majorants.** If `h ≥ 0` is at least `1`
on `I ∩ W` and superharmonic off `I` (`∑ κ(s, {y}) h y ≤ h s`), then the probability that the
chain started at `z` visits `I` and first does so in `W` is at most `h z`. -/
theorem chainLaw_hitEvent_le_of_superharmonic {I W : Set S} {h : S → ℝ≥0∞}
    (hW : ∀ s ∈ I, s ∈ W → 1 ≤ h s) (hsup : ∀ s, s ∉ I → ∑' y, κ s {y} * h y ≤ h s) (z : S) :
    chainLaw κ z (hitEvent I W) ≤ h z := by
  have key : ∀ n : ℕ, ∀ z : S, chainLaw κ z (hitEventLE I W n) ≤ h z := by
    intro n
    induction n with
    | zero =>
      intro z
      by_cases hzI : z ∈ I
      · by_cases hzW : z ∈ W
        · exact prob_le_one.trans (hW z hzI hzW)
        · exact (measure_mono inter_subset_left).trans
            ((chainLaw_hitEvent_eq_zero_of_mem_of_notMem κ hzI hzW).le.trans zero_le)
      · rw [chainLaw_hitEventLE_zero_eq_zero κ W hzI]
        exact zero_le
    | succ n ih =>
      intro z
      by_cases hzI : z ∈ I
      · by_cases hzW : z ∈ W
        · exact prob_le_one.trans (hW z hzI hzW)
        · exact (measure_mono inter_subset_left).trans
            ((chainLaw_hitEvent_eq_zero_of_mem_of_notMem κ hzI hzW).le.trans zero_le)
      · rw [chainLaw_apply_eq_tsum_consPath κ z (measurableSet_hitEventLE I W (n + 1))]
        simp_rw [consPath_preimage_hitEventLE W hzI n]
        refine (ENNReal.tsum_le_tsum fun y => ?_).trans (hsup z hzI)
        gcongr
        exact ih y
  rw [← iUnion_hitEventLE, (hitEventLE_mono I W).measure_iUnion]
  exact iSup_le fun n => key n z

end ReflectedGMS.GMS
