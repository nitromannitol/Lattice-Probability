import LatticeProb.Analysis.Elliptic.HolderCutoffCoefficients
import LatticeProb.Analysis.Elliptic.HolderSupportSeparation

/-!
# The cutoff commutator on a relative patch

Only the values and first derivatives of the solution enter the
commutator. The coefficients vanish outside the cutoff support.
-/

namespace LatticeProb.Elliptic

open Set Metric LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- The Hölder norm of the cutoff commutator on a relative patch. -/
theorem c0HolderNorm_cutoff_commutator_le {σ : ℝ} {S : Set (E (d := d))}
    (a : Fin d → Fin d → E (d := d) → ℝ) (b : Fin d → E (d := d) → ℝ)
    (χ u : E (d := d) → ℝ) {A M N : ℝ≥0∞}
    (ha : ∀ i j, c0HolderNorm σ S (a i j) ≤ A) (hb : ∀ i, c0HolderNorm σ S (b i) ≤ A)
    (hχ₁ : ∀ i, c0HolderNorm σ S (partialDeriv i χ) ≤ M)
    (hχ₂ : ∀ i j, c0HolderNorm σ S (secondPartial i j χ) ≤ M)
    (hu₀ : c0HolderNorm σ S u ≤ N) (hu₁ : ∀ i, c0HolderNorm σ S (partialDeriv i u) ≤ N) :
    c0HolderNorm σ S ((∑ j, cutoffDriftCoefficient a χ j * partialDeriv j u) +
      cutoffValueCoefficient a b χ * u) ≤ (3 * d * d + d) * A * M * N := by
  obtain ⟨hD, hV⟩ := c0HolderNorm_cutoffCoefficients_le a b χ ha hb hχ₁ hχ₂
  have h₁ : c0HolderNorm σ S (∑ j, cutoffDriftCoefficient a χ j * partialDeriv j u) ≤
      ∑ _j : Fin d, (2 * d) * A * M * N := by
    refine (c0HolderNorm_finsetSum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (c0HolderNorm_mul_le _ _).trans (mul_le_mul' (hD j) (hu₁ j))
  have h₂ : c0HolderNorm σ S (cutoffValueCoefficient a b χ * u) ≤ (d * d + d) * A * M * N :=
    (c0HolderNorm_mul_le _ _).trans (mul_le_mul' hV hu₀)
  refine (c0HolderNorm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The cutoff commutator vanishes away from the support of the cutoff. -/
theorem cutoff_commutator_eq_zero_of_notMem_tsupport
    (a : Fin d → Fin d → E (d := d) → ℝ) (b : Fin d → E (d := d) → ℝ)
    {χ u : E (d := d) → ℝ} {x : E (d := d)} (hx : x ∉ tsupport χ) :
    ((∑ j, cutoffDriftCoefficient a χ j * partialDeriv j u) + cutoffValueCoefficient a b χ * u) x = 0 := by
  obtain ⟨h₁, h₂⟩ := cutoffCoefficients_eq_zero_of_notMem_tsupport a b hx
  simp [Finset.sum_apply, h₁, h₂]

/-- If a relative ball of radius (r) lies in the wider patch,
any cutoff supported in its half-radius ball is separated from the
rest of the ambient domain. -/
theorem radius_support_gap_of_relative_ball {U T : Set (E (d := d))}
    {χ : E (d := d) → ℝ} {p : E (d := d)} {r : ℝ}
    (hχ : tsupport χ ⊆ closedBall p (r / 2)) (hT : U ∩ ball p r ⊆ T) :
    ∀ x ∈ U, x ∉ T → ∀ y ∈ U, y ∈ tsupport χ → r / 2 ≤ radius (x - y) := by
  intro x hx hxT y _ hy
  have hx' : r ≤ dist x p := le_of_not_gt fun h => hxT (hT ⟨hx, mem_ball.mpr h⟩)
  have hy' := mem_closedBall.mp (hχ hy)
  have h := dist_triangle x y p
  exact (show r / 2 ≤ dist x y by linarith).trans
    (by rw [dist_eq_norm]; exact pi_norm_le_radius _)

/-- The support-gap factor grows at most like the inverse radius. -/
theorem support_gap_factor_le {σ r : ℝ} (_hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hr : 0 < r) (hr₁ : r ≤ 1) : 2 * max 1 (((r / 2) ^ σ)⁻¹) ≤ 4 / r := by
  have hhalf : 0 < r / 2 := half_pos hr
  have hhalfp : r / 2 ≤ (r / 2) ^ σ :=
    Real.self_le_rpow_of_le_one hhalf.le (by linarith) hσ'
  have hI : ((r / 2) ^ σ)⁻¹ ≤ (r / 2)⁻¹ :=
    inv_le_inv₀ (Real.rpow_pos_of_pos hhalf _) hhalf |>.mpr hhalfp
  have h₁ : 1 ≤ (r / 2)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hhalf).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left (max_le h₁ hI) (by norm_num : (0 : ℝ) ≤ 2)
  refine h.trans_eq ?_
  field_simp
  norm_num

end LatticeProb.Elliptic
