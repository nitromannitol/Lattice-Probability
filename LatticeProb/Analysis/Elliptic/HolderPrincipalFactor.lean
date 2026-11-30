import LatticeProb.Analysis.Elliptic.LinearEllipticHomotopy
import LatticeProb.Analysis.Elliptic.HolderCoefficientProduct

/-!
# Perturbing an orthogonal principal factor

A small entrywise Hölder error in a factor gives a small error in
the principal matrix.
-/

namespace LatticeProb.Elliptic

open Set
open scoped ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- Entrywise Hölder control of a perturbed orthogonal factor controls the
error of its principal matrix from the identity. -/
theorem c0HolderNorm_principalError_le_of_factor {σ ε : ℝ} (_hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {S : Set (E (d := d))} {V : E (d := d) → Fin d → E (d := d)} {Q : Fin d → Fin d → ℝ}
    (hQ : ∀ l j, |Q l j| ≤ 1)
    (hI : ∀ j k, (∑ l, Q l j * Q l k) = if j = k then (1 : ℝ) else 0)
    (hV : ∀ l j, c0HolderNorm σ S (fun x => V x l j - Q l j) ≤ ENNReal.ofReal ε)
    (j k : Fin d) :
    c0HolderNorm σ S (principalError V j k) ≤ ENNReal.ofReal (3 * d * ε) := by
  let G (l j : Fin d) (x : E (d := d)) := V x l j - Q l j
  let T (l j : Fin d) (_ : E (d := d)) := Q l j
  let N := ENNReal.ofReal ε
  have hN : N ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hε₁
  have hCT (l j : Fin d) : c0HolderNorm σ S (T l j) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact (c0HolderNorm_const_le _).trans (ENNReal.ofReal_le_ofReal (hQ l j))
  have he : principalError V j k =
      ∑ l, (G l j * G l k + G l j * T l k + T l j * G l k) := by
    ext x
    simp only [principalError, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
    rw [← hI, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by dsimp [G, T]; ring
  have h₁ (l : Fin d) : c0HolderNorm σ S (G l j * G l k) ≤ N := by
    refine (c0HolderNorm_mul_le _ _).trans ?_
    simpa only [mul_one] using mul_le_mul' (hV l j) ((hV l k).trans hN)
  have h₂ (l : Fin d) : c0HolderNorm σ S (G l j * T l k) ≤ N := by
    refine (c0HolderNorm_mul_le _ _).trans ?_
    simpa only [mul_one] using mul_le_mul' (hV l j) (hCT l k)
  have h₃ (l : Fin d) : c0HolderNorm σ S (T l j * G l k) ≤ N := by
    refine (c0HolderNorm_mul_le _ _).trans ?_
    simpa only [one_mul] using mul_le_mul' (hCT l j) (hV l k)
  rw [he]
  calc
    _ ≤ ∑ _l : Fin d, (N + N + N) := by
      refine (c0HolderNorm_finsetSum_le Finset.univ _).trans (Finset.sum_le_sum fun l _ => ?_)
      exact (c0HolderNorm_add_le _ _).trans (add_le_add
        ((c0HolderNorm_add_le _ _).trans (add_le_add (h₁ l) (h₂ l))) (h₃ l))
    _ = _ := by
      dsimp only [N]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

end LatticeProb.Elliptic
