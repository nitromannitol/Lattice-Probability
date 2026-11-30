import LatticeProb.Analysis.Elliptic.ClassicalDirichletAlgebra
import LatticeProb.Analysis.Elliptic.HolderLocalToGlobal
import LatticeProb.Analysis.Elliptic.HolderNormAlgebra
import LatticeProb.Analysis.Schauder.InteriorLaplacianRegularity

/-!
# From local to global Dirichlet regularity

Interior regularity handles the points in the domain. Local boundary
estimates cover the remaining points of the compact closure.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic
open scoped ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

private theorem finite_c2HolderNorm_of_compact_local {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {U : Set (E (d := d))} {u : E (d := d) → ℝ} (hK : IsCompact (closure U))
    (hloc : ∀ p ∈ closure U, ∃ r : ℝ, 0 < r ∧ c2HolderNorm σ (U ∩ ball p r) u < ⊤) :
    c2HolderNorm σ U u < ⊤ := by
  classical
  choose r hr hN using hloc
  let R (p : E (d := d)) := if hp : p ∈ closure U then r p hp else 1
  have hR (p : E (d := d)) (hp : p ∈ closure U) : 0 < R p := by
    simpa only [R, dite_eq_left hp] using hr p hp
  obtain ⟨s, hs, hpatch⟩ := exists_c2HolderNorm_le_of_local_cover hK R hR
  obtain ⟨C, _, hC⟩ := hpatch σ hσ hσ'
  let b (p : s) := c2HolderNorm σ (U ∩ ball (p : E (d := d)) (R p)) u
  have hb (p : s) : b p < ⊤ := by
    simpa only [b, R, dite_eq_left (hs p p.property)] using hN p (hs p p.property)
  let N := ∑ p : s, b p
  have hNfin : N < ⊤ := ENNReal.sum_lt_top.mpr fun p _ => hb p
  have hterm (p : E (d := d)) (hp : p ∈ s) : c2HolderNorm σ (U ∩ ball p (R p)) u ≤ N := by
    let q : s := ⟨p, hp⟩
    change b q ≤ ∑ q : s, b q
    exact Finset.single_le_sum (f := b) (fun _ _ => zero_le) (Finset.mem_univ q)
  exact (hC u N hterm).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNfin)

/-- Boundary patch regularity for normalized equations implies the
frozen Dirichlet boundary regularity statement. -/
theorem gilbargTrudingerBoundaryRegularity_of_local
    (hboundary : ∀ (d : ℕ), 2 ≤ d → ∀ (σ : ℝ), 0 < σ → σ < 1 →
      ∀ (U : Set (Fin d → ℝ)), IsC2HolderDomain σ U →
      ∀ (μ : ℝ), 0 ≤ μ → ∀ {f u : (Fin d → ℝ) → ℝ},
        c0HolderNorm σ (closure U) f < ⊤ → IsClassicalDirichletSolution U μ 1 f u →
        ∀ p ∈ frontier U, ∃ r : ℝ, 0 < r ∧ c2HolderNorm σ (U ∩ ball p r) u < ⊤) :
    LatticeProb.External.GilbargTrudingerBoundaryRegularity := by
  classical
  intro d hd σ hσ hσ' U hU a μ ha hμ f u hf hu
  let F := a⁻¹ • f
  have hF : c0HolderNorm σ (closure U) F < ⊤ := by
    change c0HolderNorm σ (closure U) (a⁻¹ • f) < ⊤
    rw [c0HolderNorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
  have hu' : IsClassicalDirichletSolution U (μ / a) 1 F u := by
    have he : (fun x => f x / a) = F := by funext x; simp [F, div_eq_mul_inv, mul_comm]
    rw [← he]
    exact (isClassicalDirichletSolution_div_iff ha.ne').mpr hu
  have hloc (p : E (d := d)) (hp : p ∈ closure U) :
      ∃ r : ℝ, 0 < r ∧ c2HolderNorm σ (U ∩ ball p r) u < ⊤ := by
    by_cases hpU : p ∈ U
    · obtain ⟨r, hr, hrU, hn⟩ :=
        exists_c2HolderNorm_ball_lt_top_of_classicalDirichletSolution hσ hσ' hU.1 ha.ne' hu hf hpU
      exact ⟨r, hr, ((HolderExtension.PatchAssembly.c2HolderNorm_mono σ inter_subset_right u).trans_lt hn)⟩
    · have hp' : p ∈ frontier U := by rw [hU.1.frontier_eq]; exact ⟨hp, hpU⟩
      exact hboundary d hd σ hσ hσ' U hU (μ / a) (div_nonneg hμ ha.le) hF hu' p hp'
  have hK : IsCompact (closure U) := isCompact_of_isClosed_isBounded isClosed_closure hU.2.2.1.closure
  exact finite_c2HolderNorm_of_compact_local hσ hσ' hK hloc

end LatticeProb.Analysis.Schauder
