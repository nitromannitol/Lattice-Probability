import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation
import LatticeProb.Analysis.Elliptic.HolderCoefficientProduct

/-!
# Lower-order terms with Hölder coefficients

The small-parameter interpolation estimates on a half-space control the sum of first-order and
zeroth-order terms with uniformly bounded Hölder coefficients.
-/

namespace LatticeProb.Elliptic.HolderExtension

open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- A lower-order interpolation bound controls finite sums with Hölder coefficients. -/
theorem exists_c0HolderNorm_linear_lower_order_le
    {S : Set (E d)} {σ ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (hinterp : ∀ α > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : E d → ℝ},
      ContDiffOn ℝ 2 v S → c2HolderNorm σ S v < ⊤ →
      c0HolderNorm σ S v ≤
          ENNReal.ofReal C * supNorm S v + ENNReal.ofReal α * c2HolderNorm σ S v ∧
      ∀ j, c0HolderNorm σ S (partialDeriv j v) ≤
          ENNReal.ofReal C * supNorm S v + ENNReal.ofReal α * c2HolderNorm σ S v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : E d → ℝ} (b : Fin d → E d → ℝ) (c : E d → ℝ),
      ContDiffOn ℝ 2 v S →
      c2HolderNorm σ S v < ⊤ →
      (∀ j, c0HolderNorm σ S (b j) ≤ ENNReal.ofReal B) →
      c0HolderNorm σ S c ≤ ENNReal.ofReal B →
      c0HolderNorm σ S ((∑ j, b j * partialDeriv j v) + c * v) ≤
        ENNReal.ofReal C * supNorm S v + ENNReal.ofReal ε * c2HolderNorm σ S v := by
  classical
  let D : ℝ := ((d : ℝ) + 1) * (B + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  let α : ℝ := ε / D
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨C₀, hC₀, hI⟩ := hinterp α hα
  let W : ℝ := ((d : ℝ) + 1) * B
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWD : W ≤ D := by dsimp [W, D]; nlinarith
  have hWα : W * α ≤ ε := by
    calc W * α = (W / D) * ε := by dsimp [α]; ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hD).2 hWD) hε.le
      _ = ε := one_mul _
  refine ⟨W * C₀, mul_nonneg hW hC₀, ?_⟩
  intro v b c hv hvn hb hc
  let R : ℝ≥0∞ := ENNReal.ofReal C₀ * supNorm S v +
    ENNReal.ofReal α * c2HolderNorm σ S v
  have hvalue : c0HolderNorm σ S v ≤ R := (hI hv hvn).1
  have hpartial (j : Fin d) : c0HolderNorm σ S (partialDeriv j v) ≤ R :=
    (hI hv hvn).2 j
  have hprod (j : Fin d) : c0HolderNorm σ S (b j * partialDeriv j v) ≤
      ENNReal.ofReal B * R :=
    (c0HolderNorm_mul_le (b j) (partialDeriv j v)).trans (mul_le_mul' (hb j) (hpartial j))
  have hmass : c0HolderNorm σ S (c * v) ≤ ENNReal.ofReal B * R :=
    (c0HolderNorm_mul_le c v).trans (mul_le_mul' hc hvalue)
  have hsum : c0HolderNorm σ S (∑ j, b j * partialDeriv j v) ≤
      ∑ _j : Fin d, ENNReal.ofReal B * R :=
    (c0HolderNorm_finsetSum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => hprod j)
  have hweight : (∑ _j : Fin d, ENNReal.ofReal B * R) + ENNReal.ofReal B * R =
      ENNReal.ofReal W * R := by
    dsimp [W]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity)]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  calc c0HolderNorm σ S ((∑ j, b j * partialDeriv j v) + c * v)
      ≤ c0HolderNorm σ S (∑ j, b j * partialDeriv j v) +
          c0HolderNorm σ S (c * v) := c0HolderNorm_add_le _ _
    _ ≤ (∑ _j : Fin d, ENNReal.ofReal B * R) + ENNReal.ofReal B * R :=
      add_le_add hsum hmass
    _ = ENNReal.ofReal W * R := hweight
    _ = ENNReal.ofReal (W * C₀) * supNorm S v +
          ENNReal.ofReal (W * α) * c2HolderNorm σ S v := by
      dsimp [R]
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hW,
        ← ENNReal.ofReal_mul hW]
    _ ≤ ENNReal.ofReal (W * C₀) * supNorm S v +
          ENNReal.ofReal ε * c2HolderNorm σ S v :=
      add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hWα) le_rfl)

/-- Drift and mass terms with bounded Hölder coefficients admit a small-parameter bound. -/
theorem exists_c0HolderNorm_linear_lower_order_le_of_halfSpace
    (n : Fin d) {σ ε B : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hε : 0 < ε) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : E d → ℝ} (b : Fin d → E d → ℝ) (c : E d → ℝ),
      ContDiffOn ℝ 2 v (halfSpace n) →
      c2HolderNorm σ (halfSpace n) v < ⊤ →
      (∀ j, c0HolderNorm σ (halfSpace n) (b j) ≤ ENNReal.ofReal B) →
      c0HolderNorm σ (halfSpace n) c ≤ ENNReal.ofReal B →
      c0HolderNorm σ (halfSpace n) ((∑ j, b j * partialDeriv j v) + c * v) ≤
        ENNReal.ofReal C * supNorm (halfSpace n) v +
          ENNReal.ofReal ε * c2HolderNorm σ (halfSpace n) v := by
  exact exists_c0HolderNorm_linear_lower_order_le hε hB fun _ hα =>
    exists_c0HolderNorm_lower_order_le_of_halfSpace n hσ hσ' hα

end
end LatticeProb.Elliptic.HolderExtension
