/- Adapted from Leonardo Bonanno’s lean-formalizations
   (https://github.com/leobon12/lean-formalizations), QuantumZipper/Proofs/RS/OnePointFinal.lean
   at commit fdb5cad17d11550228cf8dbaf6216e69fc3d2d82. -/
import LatticeProb.LQG.QuantumZipper.Proofs.RS.OnePointWeighted

/-!
# Uniform upper bound for the SLE conformal-radius threshold

The threshold time occurs while the marked point is still outside the hull.
The scale exponent in the near-boundary regime is `8 / κ - 1`.
-/

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QuantumZipper.RS

open FrozenMart FwdHolo FwdClock

/-- **S1-3 with a uniform constant.** Same statement and proof as `prob_logCR_lt`, with `∃ C`
moved in front of the probability space. -/
theorem prob_logCR_lt_unif {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) : ∃ C : ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z ∈ H, ∀ r : ℝ, 0 < r → r ≤ z.im / 2 →
      P {ω | ∃ t ≥ (0 : ℝ), z ∉ fwdHull (drive κ B ω) t ∧
        Real.exp (fwdLogCR (drive κ B ω) t z) < r}
      ≤ ENNReal.ofReal (C * (r / z.im) ^ (1 - κ / 8) * (z.im / ‖z‖) ^ (8 / κ - 1)) := by
  have hp : 0 < 8 / κ - 1 := by rw [sub_pos, lt_div_iff₀ hκ]; linarith
  obtain ⟨K, hK0, hK⟩ := exists_barK hp
  obtain ⟨CW, hCW⟩ := barW_le_rpow hp
  have hW1 : 0 < barW (8 / κ - 1) 1 := by
    rw [barW_eq]; exact div_pos (barNum_pos hp one_pos) (barDen_pos hp)
  have hCW0 : 0 ≤ CW := by
    have h1 := hCW 1 zero_le_one
    rw [Real.one_rpow, mul_one] at h1
    exact (barW_mem_Icc hp zero_le_one).1.trans h1
  set A : ℝ := Real.exp (2 * K) * CW * (1 / Real.sqrt (min (κ / 4 * Real.log 2) 1)) ^ (8 / κ - 1)
    with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A / barW (8 / κ - 1) 1 * Real.exp ((1 - κ / 8) * (4 / κ)), ?_⟩
  intro Ω _ P _ B hB z hz r hr hrz
  have hz' : 0 < z.im := hz
  obtain ⟨B', hB'm, hB'c, hB'eq⟩ := WedgeRes.exists_good_version hB
  set B'' : ℝ≥0 → Ω → ℝ := fun t ω => B' t ω - B' 0 ω with hB''
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hB''eq : ∀ᵐ ω ∂P, ∀ t, B'' t ω = B t ω := by
    filter_upwards [hB'eq, hB0] with ω h1 h2
    intro t
    simp only [hB'', h1, h2, sub_zero]
  have hB''pre : IsPreBrownianReal B'' P :=
    hB.toIsPreBrownianReal.congr fun t => hB''eq.mono fun ω h => (h t).symm
  have hB''m : ∀ t, Measurable (B'' t) := fun t =>
    (hB'm.comp measurable_prodMk_left).sub (hB'm.comp measurable_prodMk_left)
  have hB''c : ∀ ω, Continuous (B'' · ω) := fun ω => (hB'c ω).sub continuous_const
  have hB''0 : ∀ ω, B'' 0 ω = 0 := fun ω => sub_self _
  have hcore := opw_prob_good hB''pre hB''c hB''m hB''0 hκ hκ8 hK0 hK hCW hz' hr hrz
  refine le_trans (measure_mono_ae ?_) (hcore.trans (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [hB''eq] with ω hω
    have hdr : drive κ B'' ω = drive κ B ω := funext fun t => by simp only [drive, hω]
    intro h
    simpa only [mem_ofPred_eq, hdr] using h
  · have h := opw_rhs_le hκ8 hz' hr
    have e : A * Real.exp ((1 - κ / 8) * min (Real.log z.im) (Real.log r + 4 / κ))
        * phiMF κ (z, Real.log z.im) / barW (8 / κ - 1) 1
        = A / barW (8 / κ - 1) 1 * (Real.exp ((1 - κ / 8) * min (Real.log z.im)
          (Real.log r + 4 / κ)) * phiMF κ (z, Real.log z.im)) := by ring
    rw [e]
    calc A / barW (8 / κ - 1) 1 * (Real.exp ((1 - κ / 8) * min (Real.log z.im)
          (Real.log r + 4 / κ)) * phiMF κ (z, Real.log z.im))
        ≤ A / barW (8 / κ - 1) 1 * (Real.exp ((1 - κ / 8) * (4 / κ)) * ((r / z.im) ^ (1 - κ / 8)
          * (z.im / ‖z‖) ^ (8 / κ - 1))) :=
          mul_le_mul_of_nonneg_left h (div_nonneg hA0 hW1.le)
      _ = _ := by ring

end QuantumZipper.RS
