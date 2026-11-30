import LatticeProb.Analysis.Elliptic.HolderNormAlgebra
import LatticeProb.Analysis.Elliptic.HolderPatchAssembly

/-!
# Hölder bounds for coefficient errors

A matrix of Hölder coefficients multiplies the coordinate Hessian with a
bound linear in the largest coefficient norm.
-/

namespace LatticeProb.Elliptic

open HolderExtension.PatchAssembly
open scoped ENNReal

noncomputable section

variable {d : ℕ} {σ : ℝ} {S : Set (Fin d → ℝ)}

/-- The full scalar Hölder norm is subadditive. -/
theorem c0HolderNorm_add_le (f g : (Fin d → ℝ) → ℝ) :
    c0HolderNorm σ S (f + g) ≤ c0HolderNorm σ S f + c0HolderNorm σ S g := by
  unfold c0HolderNorm
  exact (add_le_add (supNorm_add_le S f g) (holderSeminorm_add_le σ S f g)).trans_eq (by ac_rfl)

/-- The norm of a constant is at most its absolute value. -/
theorem c0HolderNorm_const_le (a : ℝ) :
    c0HolderNorm σ S (fun _ => a) ≤ ENNReal.ofReal |a| := by
  rw [c0HolderNorm, holderSeminorm_const, add_zero]
  exact iSup₂_le fun _ _ => le_rfl

/-- The norm of a difference is bounded by the sum of the two norms. -/
theorem c0HolderNorm_sub_le (f g : (Fin d → ℝ) → ℝ) :
    c0HolderNorm σ S (f - g) ≤ c0HolderNorm σ S f + c0HolderNorm σ S g := by
  have heq : f - g = f + (-1 : ℝ) • g := by
    ext x
    simp [sub_eq_add_neg]
  rw [heq]
  simpa only [c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using
    (c0HolderNorm_add_le (σ := σ) (S := S) f ((-1 : ℝ) • g))

/-- The scalar Hölder norm of a finite sum is at most the sum of the component norms. -/
theorem c0HolderNorm_finsetSum_le {ι : Type*} (t : Finset ι) (f : ι → (Fin d → ℝ) → ℝ) :
    c0HolderNorm σ S (∑ i ∈ t, f i) ≤ ∑ i ∈ t, c0HolderNorm σ S (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, c0HolderNorm]
    have hsup : supNorm S (0 : (Fin d → ℝ) → ℝ) = 0 := by
      apply le_antisymm _ bot_le
      unfold supNorm
      refine iSup₂_le fun x hx => ?_
      simp
    rw [hsup, zero_add]
    change holderSeminorm σ S (fun _ => 0) ≤ 0
    rw [holderSeminorm_const]
  | insert i t hit ht =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit]
    exact (c0HolderNorm_add_le (f i) _).trans (add_le_add le_rfl ht)

/-- The contraction of coefficient errors with the coordinate Hessian is
bounded by the largest scalar coefficient norm times the full Hölder norm. -/
theorem c0HolderNorm_sum_mul_secondPartial_le
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ) {B : ℝ≥0∞}
    (ha : ∀ i j, c0HolderNorm σ S (a i j) ≤ B) :
    c0HolderNorm σ S (∑ i, ∑ j, a i j * secondPartial i j u) ≤
      B * c2HolderNorm σ S u := by
  have hsum : c0HolderNorm σ S (∑ i, ∑ j, a i j * secondPartial i j u) ≤
      ∑ i, ∑ j, c0HolderNorm σ S (a i j * secondPartial i j u) :=
    (c0HolderNorm_finsetSum_le Finset.univ _).trans
      (Finset.sum_le_sum fun i _ => c0HolderNorm_finsetSum_le Finset.univ _)
  refine hsum.trans ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (c0HolderNorm_mul_le (a i j) _).trans (mul_le_mul' (ha i j) le_rfl)).trans ?_)
  simp_rw [← Finset.mul_sum]
  apply mul_le_mul' le_rfl
  simp only [c0HolderNorm, Finset.sum_add_distrib, c2HolderNorm]
  calc
    _ ≤ (supNorm S u + ∑ i, supNorm S (partialDeriv i u)) +
        ((∑ i, ∑ j, supNorm S (secondPartial i j u)) +
          ∑ i, ∑ j, holderSeminorm σ S (secondPartial i j u)) := le_add_self
    _ = _ := by ac_rfl

/-- The scalar Hölder norm of the coordinate Laplacian is controlled by the
full second-order Hölder norm. -/
theorem c0HolderNorm_laplacian_le {σ : ℝ} (S : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ) :
    c0HolderNorm σ S (laplacian u) ≤ c2HolderNorm σ S u := by
  have heq : laplacian u = ∑ i, secondPartial i i u := by
    funext x
    simp only [laplacian, Finset.sum_apply]
  rw [heq]
  refine (c0HolderNorm_finsetSum_le Finset.univ _).trans ?_
  calc
    (∑ i, c0HolderNorm σ S (secondPartial i i u)) ≤
      ∑ i, ∑ j, c0HolderNorm σ S (secondPartial i j u) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.single_le_sum (f := fun j => c0HolderNorm σ S (secondPartial i j u))
          (fun _ _ => zero_le) (Finset.mem_univ i)
    _ ≤ c2HolderNorm σ S u := by
      simp only [c0HolderNorm, Finset.sum_add_distrib, c2HolderNorm]
      rw [add_assoc (supNorm S u + ∑ i, supNorm S (partialDeriv i u))]
      exact le_add_self

/-- Absorption of a strictly smaller multiple of a finite extended norm. -/
theorem le_of_le_add_ofReal_mul_self {X Y : ℝ≥0∞} (hX : X < ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (h : X ≤ Y + ENNReal.ofReal ε * X) :
    X ≤ ENNReal.ofReal (1 / (1 - ε)) * Y := by
  by_cases hY : Y = ⊤
  · rw [hY, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hεX : ENNReal.ofReal ε * X ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX).ne
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hY, hεX⟩) h
  rw [ENNReal.toReal_add hY hεX, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at ht
  have hbound : X.toReal ≤ (1 / (1 - ε)) * Y.toReal := by
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ (sub_pos.mpr hε')).2
    nlinarith only [ht]
  rw [← ENNReal.ofReal_toReal hX.ne, ← ENNReal.ofReal_toReal hY,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbound

end
end LatticeProb.Elliptic
