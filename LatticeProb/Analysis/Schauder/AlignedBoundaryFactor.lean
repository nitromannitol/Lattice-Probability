import LatticeProb.Analysis.Schauder.HalfSpaceLinearEquiv
import LatticeProb.Analysis.Elliptic.FrozenGraphDerivative

/-!
# Aligning the derivative of a boundary chart

The aligned change of variables preserves the normal coordinate up to a
positive factor. Applying its inverse to the frozen derivative leaves
an orthogonal principal factor.
-/

namespace LatticeProb.Analysis.Schauder

open LatticeProb.Elliptic
open scoped RealInnerProductSpace

variable {d : ℕ}
private abbrev E := Fin d → ℝ
private abbrev Euc := EuclideanSpace ℝ (Fin d)

/-- Alignment normalizes the frozen principal matrix to the identity. -/
theorem exists_aligned_boundaryFactor (i : Fin d)
    (B : E (d := d) ≃L[ℝ] E (d := d)) :
    ∃ (T : E (d := d) ≃L[ℝ] E (d := d)) (a : ℝ),
      0 < a ∧ (∀ x, T x i = a * x i) ∧
      (∀ j k, |T.symm (B (Pi.single j 1)) k| ≤ 1) ∧
      (∀ j k, (∑ l : Fin d, T.symm (B (Pi.single l 1)) j * T.symm (B (Pi.single l 1)) k) =
        if j = k then (1 : ℝ) else 0) := by
  classical
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  let B' : Euc (d := d) ≃L[ℝ] Euc (d := d) := e.trans (B.trans e.symm)
  let n : Euc (d := d) := EuclideanSpace.single i 1
  have hn : ‖n‖ = 1 := by simp [n]
  obtain ⟨R, a, ha, hR⟩ := exists_halfSpace_aligned_linearIsometryEquiv B' n hn
  let P := e.symm.trans (R.toContinuousLinearEquiv.trans e)
  let T := P.trans B
  let e₀ (j : Fin d) : Euc (d := d) := EuclideanSpace.single j 1
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).map R.symm
  have hnorm (j : Fin d) : ‖e₀ j‖ = 1 := by simp [e₀]
  have hb (j : Fin d) : b j = R.symm (e₀ j) := by
    simp only [b, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, e₀]
  have hbN (j : Fin d) : ‖b j‖ = 1 := by rw [hb, R.symm.norm_map, hnorm]
  have hcoord (l j : Fin d) : T.symm (B (Pi.single l 1)) j = ⟪e₀ j, b l⟫ := by
    rw [hb, EuclideanSpace.inner_single_left]
    change e (R.symm (e.symm (B.symm (B (Pi.single l 1))))) j = 1 * e (R.symm (e₀ l)) j
    rw [B.symm_apply_apply, one_mul]
    rfl
  refine ⟨T, a, ha, ?_, ?_, ?_⟩
  · intro x
    have hcoord' (y : Euc (d := d)) : ⟪y, n⟫ = e y i := by
      simp [n, EuclideanSpace.inner_single_right, e]
    have h := hR (e.symm x)
    rw [hcoord', hcoord', e.apply_symm_apply] at h
    change e (e.symm (T x)) i = a * x i at h
    simpa only [e.apply_symm_apply] using h
  · intro j k
    rw [hcoord]
    simpa only [hnorm, hbN, one_mul] using abs_real_inner_le_norm (e₀ k) (b j)
  · intro j k
    have he : ⟪e₀ j, e₀ k⟫ = if j = k then (1 : ℝ) else 0 := by
      simp [e₀, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp only [hcoord]
    rw [← he, ← b.sum_inner_mul_inner (e₀ j) (e₀ k)]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm (b l) (e₀ k)]

end LatticeProb.Analysis.Schauder
