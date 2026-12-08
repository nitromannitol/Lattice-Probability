/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module LQGMetric.Field.HarmLocD at commit fdb5cad; only the module paths of local imports are changed. -/
module

public import LatticeProb.LQG.Metric.Papers.CONF.S3D110A

@[expose] public section

/-!
# Locality of the harmonic part for the mod-constant `IsHarmPart` (D110 P2): `GM.P412jHarmLoc`

Decision `decisions/DEC-110.md` §4 P2. Since D110 P1, `Blueprint.IsHarmPart` conditions on
`σ(h|_{ℂ∖U})` modulo additive constants (`fieldSigmaClosed0 h Uᶜ`). The locality argument of
`HarmLocC` (`p412jHarmLoc_raw`, for the raw conditioning σ-algebra; sources there: Sheffield,
math/0312099 §2.6 Thm 2.17; Berestycki–Powell arXiv:2404.16642 Thm 1.52) transfers by inside
normalization (CONF C:1187, "normalized so that … away from `U`"): with `ψ₀` a unit bump in
`V ∖ cl U` and `h' := normIn h ψ₀ = h − h(ψ₀)`,

* `IsHarmPart P h U H ↔ IsHarmPart P h' U (H − h(ψ₀))` (`CONF.isHarmPart0_addConst_iff`), and
  for `h'` the mod-constant and raw σ-algebras of `h'|_{ℂ∖U}` coincide
  (`CONF.fieldSigmaClosed_normIn_eq`, `supp ψ₀ ⊆ ℂ ∖ U`), so `H − h(ψ₀)` is a raw harmonic part
  of `h'`;
* `p412jHarmLoc_raw` for `h'` gives `σ(h'|_V)`-measurability of `H(u) − h(ψ₀) − h'_ρ(w)
  = H(u) − h_ρ(w)` a.s. (`CircleAvg.ae_circleAvg_addConst`), and
  `σ(h'|_V) = σ(h|_V mod const) ≤ σ(h|_V)` (`GM.gm_fieldSigma_eq_fieldSigma0On`, `supp ψ₀ ⊆ V`).

Own routine glue (D110 P2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric TopologicalSpace

namespace LQGMetric
namespace HarmLoc

open Blueprint CONF

/-- **`GM.P412jHarmLoc`** (D110 form of `IsHarmPart`): the harmonic part `𝔥^U(u) − h_ρ(w)` is a.s.
`σ(h|_V)`-measurable. -/
theorem p412jHarmLoc : GM.P412jHarmLoc := by
  intro Ω _ P _ h hh U V hV hUo hUb hUV ρ w hρ hS u hu
  have hcirc : Measurable[fieldSigma h (toOpens V hV)] fun ω => circleAvg (h ω) ρ w := by
    obtain ⟨ε, hε, hεV⟩ := (isCompact_sphere w ρ).exists_thickening_subset_open hV hS
    have hεV' : thickening ε (sphere w |ρ|) ⊆ V := by rwa [abs_of_pos hρ]
    exact (GM.measurable_circleAvg_fieldSigma h ρ w hε).mono
      (GM.fieldSigma_mono h (V := nbhdO ε (sphere w |ρ|)) (W := toOpens V hV) hεV') le_rfl
  by_cases hex : ∃ H, IsHarmPart P h U H
  swap
  · have e : harmPart P h U = fun _ _ => 0 := by
      unfold harmPart; split_ifs; rfl
    refine ⟨fun ω => -circleAvg (h ω) ρ w, hcirc.neg, Eventually.of_forall fun ω => ?_⟩
    simp [e]
  have hH : IsHarmPart P h U (harmPart P h U) := by
    unfold harmPart; split_ifs; exact hex.choose_spec
  set H := harmPart P h U
  -- the unit bump `ψ₀` in `V ∖ cl U`
  have hWne : (V ∩ (closure U)ᶜ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, ← Set.sdiff_eq, Set.sdiff_eq_empty] at hne
    have hcl : closure U = V := le_antisymm hUV hne
    have hclopen : IsClopen (closure U) := ⟨isClosed_closure, hcl ▸ hV⟩
    rcases isClopen_iff.1 hclopen with h0 | h1
    · rw [closure_empty_iff] at h0
      exact (h0 ▸ hu : u ∈ (∅ : Set ℂ))
    · exact NormedSpace.unbounded_univ ℝ ℂ (h1 ▸ hUb.closure)
  obtain ⟨ψ₀, hψW, hψ1⟩ := exists_unit_test (hV.inter isClosed_closure.isOpen_compl) hWne
  have hψV : tsupport (ψ₀ : ℂ → ℝ) ⊆ V := hψW.trans inter_subset_left
  have hψU : tsupport (ψ₀ : ℂ → ℝ) ⊆ Uᶜ :=
    hψW.trans (inter_subset_right.trans (compl_subset_compl.2 subset_closure))
  -- the raw harmonic part of `h' = normIn h ψ₀`
  set h' := normIn h ψ₀
  have hH' : IsHarmPart0 P (fun ω => addConst (h ω) (-(h ω ψ₀))) U
      (fun ω x => H ω x + -(h ω ψ₀)) :=
    (isHarmPart0_addConst_iff h (fun ω => -(h ω ψ₀)) U H).2 hH
  have eσ : fieldSigmaClosed h' Uᶜ = fieldSigmaClosed0 h' Uᶜ :=
    (fieldSigmaClosed_normIn_eq h hψ1 hψU).trans (fieldSigmaClosed0_addConst h _ Uᶜ).symm
  have hraw : IsHarmPartRaw P h' U (fun ω x => H ω x + -(h ω ψ₀)) := by
    unfold IsHarmPartRaw
    rw [eσ]
    exact hH'
  obtain ⟨G, hGm, hGe⟩ := p412jHarmLoc_raw (isWholePlaneGFF_normIn hh ψ₀) U V hV hUo hUb hUV ρ w
    hρ hS u hu hraw
  -- `σ(h'|_V) ≤ σ(h|_V)`
  have hle : fieldSigma h' (toOpens V hV) ≤ fieldSigma h (toOpens V hV) := by
    rw [GM.gm_fieldSigma_eq_fieldSigma0On (V := toOpens V hV) hψ1 (normIn_apply_psi h hψ1) hψV,
      fieldSigma0On_normIn]
    exact fieldSigma0On_le_fieldSigma h hV
  refine ⟨G, hGm.mono hle le_rfl, ?_⟩
  filter_upwards [hGe, CircleAvg.ae_circleAvg_addConst hh w hρ] with ω h1 h2
  have h3 : circleAvg (h' ω) ρ w = circleAvg (h ω) ρ w + -(h ω ψ₀) := h2 _
  rw [← h1]
  show H ω u - circleAvg (h ω) ρ w = H ω u + -(h ω ψ₀) - circleAvg (h' ω) ρ w
  rw [h3]
  ring

end HarmLoc
end LQGMetric
