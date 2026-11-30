import LatticeProb.Analysis.Elliptic.HolderPrincipalFactor
import LatticeProb.Analysis.Schauder.RoundedCoordinateMaps

/-!
# The principal error of a rounded chart

The aligned flat derivative is close to its orthogonal frozen value.
The sphere shear contributes an additional small first-derivative term.
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic
open LatticeProb.Elliptic.HolderExtension
open scoped ENNReal

variable {d : ℕ}

/-- Small errors in the flat derivative and the rounding derivative
give a small error in the rescaled principal matrix. -/
theorem c0HolderNorm_round_principalError_le {σ η r : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (i : Fin d) (hr : r ≠ 0) {g : E d → ℝ} (hg : ContDiff ℝ 1 g)
    (hgind : ∀ x t, g (Function.update x i t) = g x)
    {φ ψ : E d → E d} (hφ : ContDiff ℝ 1 φ) (hInv : Function.RightInverse ψ φ)
    {S : Set (E d)} {p : E d}
    (hbase : ∀ l j, |partialDeriv l (fun z => φ z j) p| ≤ 1)
    (hI : ∀ j k,
      (∑ l, partialDeriv l (fun z => φ z j) p * partialDeriv l (fun z => φ z k) p) =
        if j = k then (1 : ℝ) else 0)
    (hflat : ∀ l j, c0HolderNorm σ S (fun y => partialDeriv l (fun z => φ z j)
      (roundCoordinatesInv i r g ψ y) - partialDeriv l (fun z => φ z j) p) ≤ ENNReal.ofReal (η / 2))
    (hround : ∀ k, c0HolderNorm σ S (fun y => partialDeriv k g (y + Pi.single i 1)) ≤
      ENNReal.ofReal (η / (4 * (d + 1)))) :
    ∀ j k, c0HolderNorm σ S (principalError
      (fun y l j => r * partialDeriv l (fun z => roundCoordinates i r g φ z j)
        (roundCoordinatesInv i r g ψ y)) j k) ≤ ENNReal.ofReal (3 * d * η) := by
  classical
  let Q (l j : Fin d) := partialDeriv l (fun z => φ z j) p
  let Ψ := roundCoordinatesInv i r g ψ
  let A (l j : Fin d) (y : E d) := partialDeriv l (fun z => φ z j) (Ψ y)
  let D (k : Fin d) (y : E d) := partialDeriv k g (y + Pi.single i 1)
  let V (y : E d) (l j : Fin d) := r * partialDeriv l (fun z => roundCoordinates i r g φ z j) (Ψ y)
  have hA (l j : Fin d) : c0HolderNorm σ S (A l j) ≤ ENNReal.ofReal 2 := by
    have he : A l j = (fun y => A l j y - Q l j) + fun _ => Q l j := by
      ext y
      simp only [Pi.add_apply, sub_add_cancel]
    rw [he]
    refine (c0HolderNorm_add_le _ _).trans ((add_le_add (hflat l j)
      ((c0HolderNorm_const_le _).trans (ENNReal.ofReal_le_ofReal (hbase l j)))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hDA (l : Fin d) : c0HolderNorm σ S (∑ k, D k * A l k) ≤ ENNReal.ofReal (η / 2) := by
    refine (c0HolderNorm_finsetSum_le Finset.univ _).trans ((Finset.sum_le_sum fun k _ =>
      (c0HolderNorm_mul_le _ _).trans (mul_le_mul' (hround k) (hA l k))).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have he : (d : ℝ) * (η / (4 * (d + 1)) * 2) = (η / 2) * (d / (d + 1)) := by
      field_simp
      norm_num
    rw [he]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  apply c0HolderNorm_principalError_le_of_factor hη.le hη₁ (Q := Q) hbase hI
  intro l j
  by_cases hj : j = i
  · have he : (fun y => V y l j - Q l j) = (fun y => A l j y - Q l j) + ∑ k, D k * A l k := by
      ext y
      have h := mul_partialDeriv_roundCoordinates_inv i hr hg hgind hφ hInv y l j
      change V y l j = A l j y + (if j = i then ∑ k, D k y * A l k y else 0) at h
      rw [h, ite_eq_left hj]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
      ring
    rw [he]
    refine (c0HolderNorm_add_le _ _).trans ((add_le_add (hflat l j) (hDA l)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · have he : (fun y => V y l j - Q l j) = fun y => A l j y - Q l j := by
      ext y
      have h := mul_partialDeriv_roundCoordinates_inv i hr hg hgind hφ hInv y l j
      change V y l j = A l j y + (if j = i then ∑ k, D k y * A l k y else 0) at h
      rw [h, ite_eq_right hj, add_zero]
    rw [he]
    exact (hflat l j).trans (ENNReal.ofReal_le_ofReal (by linarith))

end LatticeProb.Analysis.Schauder
