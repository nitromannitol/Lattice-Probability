import LatticeProb.Analysis.Elliptic.CompactHolderData
import LatticeProb.Analysis.Elliptic.HolderNormAlgebra
import LatticeProb.Analysis.Elliptic.HolderNormExtension

/-!
# Compactly supported extensions of scalar Hölder data

On a fixed bounded set one may localize the global Hölder extension by a
single cutoff. The supporting ball and the operator bound are independent
of the datum.
-/

namespace LatticeProb.Elliptic

open Set Metric
open scoped ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- A bounded set admits scalar Hölder extensions supported in a fixed compact ball. -/
theorem exists_compact_c0HolderNorm_extension {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {S : Set (E (d := d))} (hS : Bornology.IsBounded S) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ {f : E (d := d) → ℝ},
      c0HolderNorm σ S f < ⊤ →
      ∃ F : E (d := d) → ℝ, Continuous F ∧ tsupport F ⊆ closedBall 0 R ∧
        EqOn F f S ∧ c0HolderNorm σ univ F ≤ ENNReal.ofReal C * c0HolderNorm σ S f := by
  obtain ⟨r, hr⟩ := hS.subset_closedBall (0 : E (d := d))
  let R₀ := max r 1
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ _)
  let χ : ContDiffBump (0 : E (d := d)) := ⟨R₀, 2 * R₀, hR₀, by linarith⟩
  have hχ : c0HolderNorm σ univ (χ : E (d := d) → ℝ) < ⊤ :=
    c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ' χ.contDiff χ.hasCompactSupport
  let C := (c0HolderNorm σ univ (χ : E (d := d) → ℝ)).toReal
  refine ⟨χ.rOut, C, χ.rOut_pos, ENNReal.toReal_nonneg, ?_⟩
  intro f hf
  obtain ⟨G, hG, hGeq, hGn⟩ := exists_c0HolderNorm_extension hσ hσ'.le hf
  let F := (χ : E (d := d) → ℝ) * G
  refine ⟨F, χ.continuous.mul hG, ?_, ?_, ?_⟩
  · rw [← χ.tsupport_eq]
    exact tsupport_mul_subset_left
  · intro x hx
    change χ x * G x = f x
    rw [χ.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_left _ _) (hr hx)),
      one_mul, hGeq hx]
  · dsimp only [C]
    rw [ENNReal.ofReal_toReal hχ.ne]
    exact (c0HolderNorm_mul_le χ G).trans (mul_le_mul' le_rfl hGn)

end LatticeProb.Elliptic
