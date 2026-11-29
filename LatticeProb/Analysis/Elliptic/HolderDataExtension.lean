import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Snowflaking

/-!
# Extension of bounded Hölder data

The power of the distance defines a metric for exponents in `(0, 1]`.
Apply the real Lipschitz extension theorem in this metric and truncate the
extension to the range allowed by the supremum bound.
-/

namespace LatticeProb.Elliptic

open Set Metric
open scoped NNReal

/-- Bounded real Hölder data extend without increasing either bound. -/
theorem exists_bounded_holder_extension {X : Type*} [MetricSpace X] {S : Set X}
    {f : X → ℝ} {σ M : ℝ} {H : ℝ≥0} (hσ : 0 < σ) (hσ' : σ ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ x ∈ S, |f x| ≤ M)
    (hinc : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ (H : ℝ) * dist x y ^ σ) :
    ∃ g : X → ℝ, Continuous g ∧ EqOn g f S ∧
      (∀ x, |g x| ≤ M) ∧ ∀ x y, |g x - g y| ≤ (H : ℝ) * dist x y ^ σ := by
  let Xσ := Snowflaking X σ hσ hσ'
  let e : Xσ ≃ X := Snowflaking.ofSnowflaking
  have hdist (x y : X) : dist (e.symm x) (e.symm y) = dist x y ^ σ :=
    Snowflaking.dist_toSnowflaking_toSnowflaking x y
  have hfσ : LipschitzOnWith H (f ∘ e) (e ⁻¹' S) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    change |f (e x) - f (e y)| ≤ (H : ℝ) * dist (e x) (e y) ^ σ
    exact hinc (e x) hx (e y) hy
  obtain ⟨F, hF, hEq⟩ := hfσ.extend_real
  let G : Xσ → ℝ := fun x => min M (max (-M) (F x))
  have hG : LipschitzWith H G := (hF.const_max (-M)).const_min M
  refine ⟨G ∘ e.symm, hG.continuous.comp Snowflaking.continuous_toSnowflaking, ?_, ?_, ?_⟩
  · intro x hx
    have heq := hEq (x := e.symm x) (by simpa only [mem_preimage, e.apply_symm_apply] using hx)
    change f (e (e.symm x)) = F (e.symm x) at heq
    rw [e.apply_symm_apply] at heq
    change min M (max (-M) (F (e.symm x))) = f x
    rw [← heq, max_eq_right (abs_le.mp (hf x hx)).1, min_eq_right (abs_le.mp (hf x hx)).2]
  · intro x
    exact abs_le.mpr ⟨le_min (neg_le_self hM) (le_max_left _ _), min_le_left _ _⟩
  · intro x y
    simpa only [Real.dist_eq, Function.comp_apply, hdist] using hG.dist_le_mul (e.symm x) (e.symm y)

end LatticeProb.Elliptic
