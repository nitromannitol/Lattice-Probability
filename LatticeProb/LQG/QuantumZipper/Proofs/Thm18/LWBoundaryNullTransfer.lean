import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWBoundaryHitAssembly
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWTraceReflection
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Passing finite-horizon estimates to the trace hitting event

Bounds for the localizations persist under eventual pathwise containment.
Reflection transfers the positive real fixed-point estimate to the
negative real axis.
-/

noncomputable section

open Set Filter Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ComplexConjugate

namespace QuantumZipper.Thm18Asm.LWFar

/-- An event eventually contained in each of a sequence of bounded
events inherits their uniform outer-measure bound. -/
theorem measure_le_of_ae_eventually_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {A : ℕ → Set Ω} {C : ℝ≥0∞}
    (hA : ∀ n, P (A n) ≤ C)
    (hE : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop, ω ∈ A n) :
    P E ≤ C := by
  let S (N : ℕ) := {ω | ∀ n ≥ N, ω ∈ A n}
  have hS : Monotone S := fun _ _ h _ hω n hn => hω n (h.trans hn)
  have hsub : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ ⋃ N, S N := by
    filter_upwards [hE] with ω hω hmem
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω hmem)
    exact mem_iUnion.2 ⟨N, hN⟩
  apply (measure_mono_ae hsub).trans
  rw [hS.measure_iUnion]
  exact iSup_le fun N => (measure_mono (show S N ⊆ A N from fun _ h => h N le_rfl)).trans (hA N)

/-- Nullity at positive real points implies nullity at every nonzero real
point by reflecting the Brownian driver. -/
theorem fixedRealTraceNull_of_pos {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8)
    (hPos : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
      ∀ x : ℝ, 0 < x → P {ω | ∃ t : ℝ, 0 ≤ t ∧ sleTrace κ B ω t = (x : ℂ)} = 0) :
    FixedRealTraceNull κ := by
  intro Ω _ P _ B hB x hx
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · let B' : ℝ≥0 → Ω → ℝ := fun t ω => -B t ω
    have hB' : IsBrownianReal B' P := hB.neg
    have hbound := hPos P B' hB' (-x) (neg_pos.2 hxneg)
    apply le_antisymm _ bot_le
    change _ ≤ (0 : ℝ≥0∞)
    rw [← hbound]
    obtain ⟨δ, hδ, hgood⟩ := RS.ae_sleTrace_good hB hκ hκ8
    apply measure_mono_ae
    filter_upwards [hgood, hB.cont, hB.eval_zero_ae_eq_zero] with ω hgoodω hBc hB0
    rintro ⟨t, ht, hh⟩
    obtain ⟨C, hC⟩ := hgoodω.2.2 ⌈t⌉₊
    have htN : t ∈ Icc (0 : ℝ) ⌈t⌉₊ := ⟨ht, Nat.le_ceil t⟩
    have hlim := (tendstoUniformlyOn_fwdMapInv_mul_I_of_bound hδ hC).tendsto_at htN
    have hdr : drive κ B' ω = fun s => -drive κ B ω s := by
      funext s
      simp [B', drive]
    refine ⟨t, ht, ?_⟩
    change trace (drive κ B' ω) t = ((-x : ℝ) : ℂ)
    rw [hdr, trace_reflect_of_tendsto (drive_continuous hBc) (drive_zero hB0) ht hlim]
    change sleTrace κ B ω t = (x : ℂ) at hh
    rw [show trace (drive κ B ω) t = (x : ℂ) from hh]
    simp
  · exact hPos P B hB x hxpos

end QuantumZipper.Thm18Asm.LWFar
