import LatticeProb.Analysis.Schauder.HalfSpaceLinearEquiv
import LatticeProb.Analysis.Schauder.LinearLaplacianTransform

/-!
# Constant principal operators on a half-space

An invertible factor of the principal matrix can be adjusted by an orthogonal
map to preserve the half-space while leaving the transformed Laplacian fixed.
-/

namespace LatticeProb.Analysis.Schauder

open LatticeProb.Elliptic Set
open scoped RealInnerProductSpace Laplacian

variable {d : ℕ}

/-- Align a principal factor to a chosen normal. The coordinate trace and the
operator norms of the change and its inverse have bounds in terms of the
original factor. -/
theorem exists_halfSpace_aligned_coordinateEquiv (i : Fin d)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    let L := ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖
    ∃ (T : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (b : ℝ), 0 < b ∧
      (∀ x, T x i = b * x i) ∧
      ‖T.toContinuousLinearMap‖ ≤ ‖B.toContinuousLinearMap‖ * L ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ ‖B.symm.toContinuousLinearMap‖ * L ∧
      ∀ (u : (Fin d → ℝ) → ℝ), ContDiff ℝ 2 u → ∀ x,
        laplacian (u ∘ T) x =
          ∑ j, ∑ k, (∑ l, B (Pi.single l 1) j * B (Pi.single l 1) k) * secondPartial j k u (T x) := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  let L := ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖
  let B' : Euc d ≃L[ℝ] Euc d := e.trans (B.trans e.symm)
  let n : Euc d := EuclideanSpace.single i 1
  have hn : ‖n‖ = 1 := by simp [n]
  obtain ⟨R, b, hb, hR⟩ := exists_halfSpace_aligned_linearIsometryEquiv B' n hn
  let P := e.symm.trans (R.toContinuousLinearEquiv.trans e)
  let T := P.trans B
  have hcoord (x : Euc d) : ⟪x, n⟫ = e x i := by
    simp [n, EuclideanSpace.inner_single_right, e]
  have hnormal (x : Fin d → ℝ) : T x i = b * x i := by
    have h := hR (e.symm x)
    rw [hcoord, hcoord, e.apply_symm_apply] at h
    change e (e.symm (T x)) i = b * x i at h
    simpa only [e.apply_symm_apply] using h
  have hbound (A : Euc d ≃ₗᵢ[ℝ] Euc d) (x : Fin d → ℝ) : ‖e (A (e.symm x))‖ ≤ L * ‖x‖ := by
    calc
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖A (e.symm x)‖ := e.toContinuousLinearMap.le_opNorm _
      _ = ‖e.toContinuousLinearMap‖ * ‖e.symm x‖ := by rw [A.norm_map]
      _ ≤ ‖e.toContinuousLinearMap‖ * (‖e.symm.toContinuousLinearMap‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm x) (norm_nonneg _)
      _ = _ := by dsimp [L]; rw [mul_assoc]
  refine ⟨T, b, hb, hnormal, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖B (P x)‖ ≤ _
    calc
      _ ≤ ‖B.toContinuousLinearMap‖ * ‖P x‖ := B.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖B.toContinuousLinearMap‖ * (L * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hbound R x) (norm_nonneg _)
      _ = _ := by
        change _ = ‖B.toContinuousLinearMap‖ * L * ‖x‖
        dsimp [L]
        ring
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖e (R.symm (e.symm (B.symm x)))‖ ≤ _
    calc
      _ ≤ L * ‖B.symm x‖ := hbound R.symm _
      _ ≤ L * (‖B.symm.toContinuousLinearMap‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (B.symm.toContinuousLinearMap.le_opNorm x) (by positivity)
      _ = _ := by ring
  · intro u hu x
    have hconvert (v : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
        laplacian v y = Δ (v ∘ e) (e.symm y) := by
      rw [← laplacianSum_eq_laplacian, ← laplacian_comp_euclideanSpace_equiv_symm]
      congr 1
    have hcomp : (u ∘ T) ∘ e = ((u ∘ B) ∘ e) ∘ R := by
      funext z
      change u (B (e (R (e.symm (e z))))) = u (B (e (R z)))
      rw [e.symm_apply_apply]
    have hpoint : R (e.symm x) = e.symm (P x) := (e.symm_apply_apply _).symm
    rw [hconvert, hcomp, LatticeProb.laplacian_comp_linearIsometryEquiv, hpoint, ← hconvert]
    exact coordinateLaplacian_comp_continuousLinearMap B.toContinuousLinearMap hu (P x)

end LatticeProb.Analysis.Schauder
