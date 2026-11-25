import LatticeProb.Bonanno.ReflectedGMS.GMS.Lemma314Statement
import LatticeProb.Bonanno.BouRabeeGwynne.ContinuousExitProperties

/-!
# Continuity of the exit point at a regular exit

The deterministic half of the continuity of the exit point used in the proofs of Theorem 3.10
and Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515). The printed proofs use this
continuity without proof; we follow the written proof supplied for this gap ("Continuity of the
exit point"): let a continuous path start from `z`, leave an open set `U` at a finite time `τ`
and visit the open exterior `ℝ² \ closure U` at times arbitrarily close to `τ` after `τ`. Under
locally uniform convergence of paths and convergence of the starting points, each compact path
segment before `τ` stays inside `U` (a positive distance from `Uᶜ`), and each visit to the open
exterior persists. Thus the exit times converge to `τ`, and so do the exit points.

## Main results

* `continuousAt_continuousExitTime_toNNReal`: continuity of the exit time at a regular exit.
* `continuousAt_exitPointFrom_of_frequently`: continuity of the exit point at a regular exit,
  jointly in the starting point and the path.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

noncomputable section

/-- The value `x + g t` of the path `g` shifted to start at `x`, at the time `t`, is jointly
continuous in the starting point, the path (for the topology of locally uniform convergence) and
the time. -/
theorem continuous_shiftedPathEval :
    Continuous fun p : (Plane × BouRabeeGwynne.BrownianPath 2) × ℝ≥0 => p.1.1 + p.1.2 p.2 :=
  continuous_fst.fst.add (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))

/-- **Continuity of the exit time at a regular exit.** If the path `z + ω` visits the open
exterior of `U` at times arbitrarily close to its exit time from the open set `U` after it, then
the exit time `continuousExitTime U x g` is finite near `(z, ω)` and is continuous at `(z, ω)`,
jointly in the starting point and the path. -/
theorem continuousAt_continuousExitTime_toNNReal {U : Set Plane} (hU : IsOpen U) {z : Plane}
    {ω : BouRabeeGwynne.BrownianPath 2}
    (hreg : ∃ᶠ t in 𝓝[>] (BouRabeeGwynne.continuousExitTime U z ω).toNNReal,
      z + ω t ∉ closure U) :
    ContinuousAt (fun x : Plane × BouRabeeGwynne.BrownianPath 2 =>
      (BouRabeeGwynne.continuousExitTime U x.1 x.2).toNNReal) (z, ω) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, τ = (BouRabeeGwynne.continuousExitTime U z ω).toNNReal :=
    ⟨_, rfl⟩
  rw [← hτ] at hreg
  have hev : ∀ t : ℝ≥0, Continuous fun x : Plane × BouRabeeGwynne.BrownianPath 2 => x.1 + x.2 t :=
    fun t => continuous_fst.add ((continuous_eval_const t).comp continuous_snd)
  -- a visit to the open exterior persists, which bounds the exit time from above
  have hup : ∀ b : ℝ≥0, τ < b → ∀ᶠ x : Plane × BouRabeeGwynne.BrownianPath 2 in 𝓝 (z, ω),
      BouRabeeGwynne.continuousExitTime U x.1 x.2 < b := by
    intro b hb
    obtain ⟨t, hout, htb⟩ := (hreg.and_eventually (Ioo_mem_nhdsGT hb)).exists
    have hopen : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [(hev t).continuousAt.preimage_mem_nhds (hopen.mem_nhds hout)] with x hx
    have hx' : x.1 + x.2 t ∉ closure U := hx
    exact (BouRabeeGwynne.continuousExitTime_le_of_not_mem
      (U := U) (z := x.1) (ω := x.2) fun h => hx' (subset_closure h)).trans_lt
      (ENNReal.coe_lt_coe.2 htb.2)
  -- a compact path segment inside `U` stays inside `U`, which bounds the exit time from below
  have hlow : ∀ a : ℝ≥0, a < τ → ∀ᶠ x : Plane × BouRabeeGwynne.BrownianPath 2 in 𝓝 (z, ω),
      (a : ℝ≥0∞) < BouRabeeGwynne.continuousExitTime U x.1 x.2 := by
    intro a ha
    obtain ⟨a', haa', ha'τ⟩ := exists_between ha
    have hin : ∀ s ∈ Icc (0 : ℝ≥0) a',
        ∀ᶠ y : (Plane × BouRabeeGwynne.BrownianPath 2) × ℝ≥0 in 𝓝 ((z, ω), s),
          (fun (x : Plane × BouRabeeGwynne.BrownianPath 2) (s : ℝ≥0) => x.1 + x.2 s ∈ U)
            y.1 y.2 := by
      intro s hs
      have hsU : z + ω s ∈ U := by
        by_contra hout
        have h1 := ENNReal.toNNReal_mono ENNReal.coe_ne_top
          (BouRabeeGwynne.continuousExitTime_le_of_not_mem (U := U) (z := z) (ω := ω) hout)
        rw [ENNReal.toNNReal_coe, ← hτ] at h1
        exact absurd (hs.2.trans_lt ha'τ) (not_lt.2 h1)
      exact continuous_shiftedPathEval.continuousAt.preimage_mem_nhds (hU.mem_nhds hsU)
    have hK : IsCompact (Icc (0 : ℝ≥0) a') := isCompact_Icc
    filter_upwards [hK.eventually_forall_of_forall_eventually (x₀ := (z, ω))
      (P := fun (x : Plane × BouRabeeGwynne.BrownianPath 2) (s : ℝ≥0) => x.1 + x.2 s ∈ U) hin]
      with x hx
    have hle : (a' : ℝ≥0∞) ≤ BouRabeeGwynne.continuousExitTime U x.1 x.2 := by
      unfold BouRabeeGwynne.continuousExitTime
      refine le_iInf fun t => ?_
      by_contra hlt
      have ht : (t : ℝ≥0) ≤ a' := le_of_lt (ENNReal.coe_lt_coe.1 (not_le.1 hlt))
      exact t.2 (hx t ⟨zero_le, ht⟩)
    exact (ENNReal.coe_lt_coe.2 haa').trans_le hle
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have ha' : a < τ := by rw [hτ]; exact ha
    obtain ⟨b, hb⟩ := exists_gt τ
    filter_upwards [hlow a ha', hup b hb] with x h1 h2
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (ne_top_of_lt h2)]
    exact h1
  · have hb' : τ < b := by rw [hτ]; exact hb
    filter_upwards [hup b hb'] with x h2
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (ne_top_of_lt h2)]
    exact h2

/-- **Continuity of the exit point at a regular exit** (the written proof of the continuity of
the exit point for the proofs of Theorem 3.10 and Lemma 3.14 of arXiv:1807.07515). If the path
`z + ω` visits the open exterior of the open set `U` at times arbitrarily close to its exit time
after it, then the exit point `exitPointFrom U x g` is continuous at `(z, ω)`, jointly in the
starting point and the path. -/
theorem continuousAt_exitPointFrom_of_frequently {U : Set Plane} (hU : IsOpen U) {z : Plane}
    {ω : BouRabeeGwynne.BrownianPath 2}
    (hreg : ∃ᶠ t in 𝓝[>] (BouRabeeGwynne.continuousExitTime U z ω).toNNReal,
      z + ω t ∉ closure U) :
    ContinuousAt (fun x : Plane × BouRabeeGwynne.BrownianPath 2 => exitPointFrom U x.1 x.2)
      (z, ω) := by
  have h2 : ContinuousAt (fun x : Plane × BouRabeeGwynne.BrownianPath 2 =>
      (x, (BouRabeeGwynne.continuousExitTime U x.1 x.2).toNNReal)) (z, ω) :=
    continuousAt_id.prodMk (continuousAt_continuousExitTime_toNNReal hU hreg)
  exact continuous_shiftedPathEval.continuousAt.comp h2

end

end ReflectedGMS.GMS
