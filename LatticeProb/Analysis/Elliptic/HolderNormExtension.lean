import LatticeProb.Analysis.Elliptic.HolderCompositionConvex
import LatticeProb.Analysis.Elliptic.HolderDataExtension

/-!
# Extension with a coordinate Hölder norm bound

The Euclidean distance is the radius of a coordinate difference. Transporting
bounded Hölder extension through the coordinate equivalence preserves both
parts of the coordinate norm.
-/

namespace LatticeProb.Elliptic

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Scalar coordinate data extend continuously to the whole space with
the same supremum and Hölder seminorm bounds. -/
theorem exists_c0HolderNorm_extension {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    {S : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} (hf : c0HolderNorm σ S f < ⊤) :
    ∃ g : (Fin d → ℝ) → ℝ, Continuous g ∧ EqOn g f S ∧
      c0HolderNorm σ univ g ≤ c0HolderNorm σ S f := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  let M := (supNorm S f).toReal
  let H : ℝ≥0 := ⟨(holderSeminorm σ S f).toReal, ENNReal.toReal_nonneg⟩
  have hsup : supNorm S f < ⊤ := lt_of_le_of_lt le_self_add hf
  have hsemi : holderSeminorm σ S f < ⊤ := lt_of_le_of_lt le_add_self hf
  have he (x y : EuclideanSpace ℝ (Fin d)) : radius (e x - e y) = dist x y := by
    rw [radius_norm, ← map_sub, dist_eq_norm]
    rfl
  obtain ⟨G, hG, hGeq, hGsup, hGinc⟩ := exists_bounded_holder_extension
    (S := e ⁻¹' S) (f := f ∘ e) (M := M) (H := H) hσ hσ' ENNReal.toReal_nonneg
    (fun _ hx => abs_le_supNorm_toReal hsup hx) (by
      intro x hx y hy
      rw [← he]
      exact abs_sub_le_holderSeminorm_toReal hf hx hy)
  refine ⟨G ∘ e.symm, hG.comp e.symm.continuous, ?_, ?_⟩
  · intro x hx
    have hx' : e.symm x ∈ e ⁻¹' S := by simpa only [mem_preimage, e.apply_symm_apply] using hx
    simpa only [Function.comp_apply, e.apply_symm_apply] using hGeq hx'
  · apply add_le_add
    · rw [← ENNReal.ofReal_toReal hsup.ne]
      exact supNorm_le_of_abs_bound (fun x _ => hGsup (e.symm x))
    · rw [← ENNReal.ofReal_toReal hsemi.ne]
      apply holderSeminorm_le_of_increment_bound
      intro x _ y _
      have h := hGinc (e.symm x) (e.symm y)
      rw [← he, e.apply_symm_apply, e.apply_symm_apply] at h
      exact h

end LatticeProb.Elliptic
