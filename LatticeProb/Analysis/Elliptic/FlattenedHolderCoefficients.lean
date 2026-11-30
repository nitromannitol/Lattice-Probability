import LatticeProb.Analysis.Elliptic.FlattenedEllipticOperator
import LatticeProb.Analysis.Elliptic.FrozenCoefficientAbsorption
import LatticeProb.Analysis.Elliptic.HolderDataBounds

/-!
# Hölder bounds for extended flattened coefficients

Extend the drift by composing the graph Laplacian with a globally
Lipschitz extension of the inverse chart.
-/

namespace LatticeProb.Elliptic

open Set
open scoped ENNReal NNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- A globally Lipschitz inverse-chart extension yields globally bounded
Hölder extensions of the drift entries. -/
theorem exists_flattenedDrift_holder_extension {σ : ℝ} (hσ : 0 ≤ σ)
    (i : Fin d) (ε : ℝ) {g : E (d := d) → ℝ} (hgn : c2HolderNorm σ univ g < ⊤)
    {S : Set (E (d := d))} {Ψ : E (d := d) → E (d := d)} {K : ℝ≥0}
    (hΨLip : LipschitzWith K Ψ) (hΨ : EqOn Ψ (unflattenGraph i ε g) S) :
    ∃ (B : ℝ) (b : Fin d → E (d := d) → ℝ), 0 ≤ B ∧
      ∀ j, c0HolderNorm σ univ (b j) ≤ ENNReal.ofReal B ∧
        EqOn (b j) (fun y => flattenedDrift i ε g y j) S := by
  let F := laplacian g ∘ Ψ
  have hF : c0HolderNorm σ univ F < ⊤ := by
    have h := (c0HolderNorm_laplacian_le univ g).trans_lt hgn
    exact (c0HolderNorm_comp_le_of_lipschitzOnWith hσ h (mapsTo_univ Ψ univ)
      hΨLip.lipschitzOnWith).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  let b (j : Fin d) := (-ε * (Pi.single i 1 : E (d := d)) j) • F
  have hbfin (j : Fin d) : c0HolderNorm σ univ (b j) < ⊤ := by
    dsimp only [b]
    rw [c0HolderNorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF
  let B := ∑ j : Fin d, (c0HolderNorm σ univ (b j)).toReal
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ⟨B, b, hB, fun j => ⟨?_, ?_⟩⟩
  · rw [← ENNReal.ofReal_toReal (hbfin j).ne]
    apply ENNReal.ofReal_le_ofReal
    exact Finset.single_le_sum (f := fun k => (c0HolderNorm σ univ (b k)).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  · intro y hy
    simp only [b, F, Function.comp_apply, hΨ hy, Pi.smul_apply, smul_eq_mul, flattenedDrift]
    ring

end LatticeProb.Elliptic
