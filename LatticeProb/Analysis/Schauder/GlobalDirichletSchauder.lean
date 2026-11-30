import LatticeProb.Analysis.Elliptic.ClassicalDirichletAlgebra
import LatticeProb.Analysis.Elliptic.HolderLocalAbsorption
import LatticeProb.External.GilbargTrudinger

/-!
# Global Dirichlet estimates from local normalized estimates

Patch the estimates with small global errors for the unit leading
coefficient, then restore the leading coefficient by dividing the equation.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic
open scoped ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- Fixed neighborhoods with arbitrarily small global errors give a normalized global estimate. -/
theorem exists_c2HolderNorm_dirichlet_le_of_local {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {U : Set (E (d := d))} (hU : IsC2HolderDomain σ U) (M : ℝ)
    (hlocal : ∀ p ∈ closure U, ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {μ : ℝ} {f u : E (d := d) → ℝ}, μ ∈ Icc 0 M →
      c0HolderNorm σ (closure U) f < ⊤ → IsClassicalDirichletSolution U μ 1 f u →
      c2HolderNorm σ U u < ⊤ →
      c2HolderNorm σ (U ∩ ball p r) u ≤
        ENNReal.ofReal C * (supNorm U u + c0HolderNorm σ (closure U) f) +
          ENNReal.ofReal ε * c2HolderNorm σ U u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ} {f u : E (d := d) → ℝ}, μ ∈ Icc 0 M →
      c0HolderNorm σ (closure U) f < ⊤ → IsClassicalDirichletSolution U μ 1 f u →
      c2HolderNorm σ U u < ⊤ →
      c2HolderNorm σ U u ≤ ENNReal.ofReal C * (supNorm U u + c0HolderNorm σ (closure U) f) := by
  classical
  choose r hr hest using hlocal
  let I := {z : ℝ × (E (d := d) → ℝ) × (E (d := d) → ℝ) //
    z.1 ∈ Icc 0 M ∧ c0HolderNorm σ (closure U) z.2.1 < ⊤ ∧
      IsClassicalDirichletSolution U z.1 1 z.2.1 z.2.2 ∧ c2HolderNorm σ U z.2.2 < ⊤}
  let R (p : E (d := d)) := if hp : p ∈ closure U then r p hp else 1
  let u₀ (z : I) := z.1.2.2
  let N₀ (z : I) := supNorm U (u₀ z) + c0HolderNorm σ (closure U) z.1.2.1
  have hcompact : IsCompact (closure U) := isCompact_of_isClosed_isBounded isClosed_closure hU.2.2.1.closure
  have hR (p : E (d := d)) (hp : p ∈ closure U) : 0 < R p := by simpa only [R, dite_eq_left hp] using hr p hp
  obtain ⟨C, hC, hCest⟩ := exists_c2HolderNorm_le_of_local_errors hσ hσ' hcompact R hR u₀ N₀
    (fun z => z.2.2.2.2) (by
      intro p hp ε hε
      obtain ⟨A, hA, hAest⟩ := hest p hp ε hε
      refine ⟨A, hA, fun z => ?_⟩
      simpa only [R, dite_eq_left hp, u₀, N₀] using hAest z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  exact ⟨C, hC, fun hμ hf hu hn => hCest ⟨⟨_, _, _⟩, hμ, hf, hu, hn⟩⟩

/-- Normalized estimates for bounded nonnegative mass imply the frozen GT estimate. -/
theorem gilbargTrudingerSchauderEstimate_of_normalized
    (hunit : ∀ (d : ℕ), 2 ≤ d → ∀ (σ : ℝ), 0 < σ → σ < 1 →
      ∀ (U : Set (Fin d → ℝ)), IsC2HolderDomain σ U →
      ∀ (M : ℝ), 0 ≤ M → ∃ C : ℝ, 0 < C ∧
        ∀ {μ : ℝ} {f u : (Fin d → ℝ) → ℝ}, μ ∈ Icc 0 M →
        c0HolderNorm σ (closure U) f < ⊤ → IsClassicalDirichletSolution U μ 1 f u →
        c2HolderNorm σ U u < ⊤ →
        c2HolderNorm σ U u ≤ ENNReal.ofReal C * (supNorm U u + c0HolderNorm σ (closure U) f)) :
    LatticeProb.External.GilbargTrudingerSchauderEstimate := by
  intro d hd σ hσ hσ' U hU Λ hΛ
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨C, hC, hest⟩ := hunit d hd σ hσ hσ' U hU (Λ * Λ) (mul_nonneg hΛp.le hΛp.le)
  refine ⟨C * Λ, mul_pos hC hΛp, ?_⟩
  intro a μ ha hμ f u hf hu huf
  have ha₀ : 0 < a := (inv_pos.mpr hΛp).trans_le ha.1
  have hi : a⁻¹ ≤ Λ := by
    calc a⁻¹ ≤ (Λ⁻¹)⁻¹ := inv_le_inv₀ ha₀ (inv_pos.mpr hΛp) |>.mpr ha.1
      _ = Λ := inv_inv _
  let F := a⁻¹ • f
  have hF : c0HolderNorm σ (closure U) F ≤ ENNReal.ofReal Λ * c0HolderNorm σ (closure U) f := by
    change c0HolderNorm σ (closure U) (a⁻¹ • f) ≤ _
    rw [c0HolderNorm_smul, abs_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hi) le_rfl
  have hFn := hF.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  have hμa : μ / a ∈ Icc 0 (Λ * Λ) := by
    rw [div_eq_mul_inv]
    exact ⟨mul_nonneg hμ.1 (inv_nonneg.mpr ha₀.le),
      mul_le_mul hμ.2 hi (inv_nonneg.mpr ha₀.le) hΛp.le⟩
  have hu' : IsClassicalDirichletSolution U (μ / a) 1 F u := by
    have h := (isClassicalDirichletSolution_div_iff ha₀.ne').mpr hu
    have he : (fun x => f x / a) = F := by funext x; simp [F, div_eq_mul_inv, mul_comm]
    rwa [he] at h
  refine (hest hμa hFn hu' huf).trans ?_
  rw [ENNReal.ofReal_mul hC.le, mul_assoc]
  apply mul_le_mul' le_rfl
  rw [mul_add]
  apply add_le_add ?_ hF
  have hΛ₁ : 1 ≤ ENNReal.ofReal Λ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hΛ
  simpa only [one_mul] using mul_le_mul' hΛ₁ (le_refl (supNorm U u))

end LatticeProb.Analysis.Schauder
