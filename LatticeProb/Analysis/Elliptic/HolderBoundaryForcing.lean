import LatticeProb.Analysis.Elliptic.HolderCutoffCoefficients
import LatticeProb.Analysis.Elliptic.HolderLowerOrderProducts

/-!
# The forcing in a localized boundary equation

The cutoff multiplies the given forcing. Its commutator is controlled by
lower-order interpolation, with an arbitrarily small second-order term.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set
open scoped ENNReal

variable {d : ℕ}

/-- A bound for the complete forcing after multiplication by a cutoff on a half-space. -/
theorem exists_c0HolderNorm_localized_forcing_le (n : Fin d) {σ ε : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hε : 0 < ε)
    (a : Fin d → Fin d → E d → ℝ) (b : Fin d → E d → ℝ) (χ : E d → ℝ)
    (ha : ∀ i j, c0HolderNorm σ (halfSpace n) (a i j) < ⊤)
    (hb : ∀ i, c0HolderNorm σ (halfSpace n) (b i) < ⊤)
    (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f v : E d → ℝ}, ContDiffOn ℝ 2 v (halfSpace n) →
      c2HolderNorm σ (halfSpace n) v < ⊤ →
      c0HolderNorm σ (halfSpace n)
        (χ * f + ((∑ j, cutoffDriftCoefficient a χ j * partialDeriv j v) +
          cutoffValueCoefficient a b χ * v)) ≤
        ENNReal.ofReal C * (supNorm (halfSpace n) v + c0HolderNorm σ (halfSpace n) f) +
          ENNReal.ofReal ε * c2HolderNorm σ (halfSpace n) v := by
  let S := halfSpace n
  obtain ⟨B, hB, hR, hQ⟩ := exists_c0HolderNorm_cutoffCoefficients_le
    (S := S) hσ hσ' a b χ ha hb hχ hχc
  obtain ⟨M, hM, hI⟩ := exists_c0HolderNorm_linear_lower_order_le_of_halfSpace n hσ hσ' hε hB
  have hχn : c0HolderNorm σ S χ < ⊤ := by
    refine (add_le_add (PatchAssembly.supNorm_mono (subset_univ _) χ)
      (PatchAssembly.holderSeminorm_mono σ (subset_univ _) χ)).trans_lt ?_
    exact c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ' (hχ.of_le (by norm_num)) hχc
  let K := (c0HolderNorm σ S χ).toReal
  let C := max M K
  have hCM := ENNReal.ofReal_le_ofReal (le_max_left M K)
  have hCK := ENNReal.ofReal_le_ofReal (le_max_right M K)
  refine ⟨C, hM.trans (le_max_left _ _), ?_⟩
  intro f v hv hvn
  have hF : c0HolderNorm σ S (χ * f) ≤ ENNReal.ofReal C * c0HolderNorm σ S f := by
    refine (c0HolderNorm_mul_le χ f).trans (mul_le_mul' ?_ le_rfl)
    rw [← ENNReal.ofReal_toReal hχn.ne]
    exact hCK
  let R := (∑ j, cutoffDriftCoefficient a χ j * partialDeriv j v) +
    cutoffValueCoefficient a b χ * v
  have hS : c0HolderNorm σ S R ≤
      ENNReal.ofReal C * supNorm S v + ENNReal.ofReal ε * c2HolderNorm σ S v :=
    (hI _ _ hv hvn hR hQ).trans (add_le_add (mul_le_mul' hCM le_rfl) le_rfl)
  change c0HolderNorm σ S (χ * f + R) ≤ _
  calc
    _ ≤ c0HolderNorm σ S (χ * f) + c0HolderNorm σ S R := c0HolderNorm_add_le _ _
    _ ≤ _ := by
      refine (add_le_add hF hS).trans_eq ?_
      rw [mul_add]
      ac_rfl

end LatticeProb.Elliptic.HolderExtension
