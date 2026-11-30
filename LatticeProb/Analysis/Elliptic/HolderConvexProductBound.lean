import LatticeProb.Analysis.Elliptic.CoordinateLaplacianProduct
import LatticeProb.Analysis.Elliptic.FrozenCoefficientAbsorption
import LatticeProb.Analysis.Elliptic.HolderInteriorCutoff
import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation
import LatticeProb.Analysis.Elliptic.HolderSupportSeparation

/-!
# Products on a relative Hölder patch

Scalar Hölder multiplication and the coordinate product rule control
the full second-order norm from the lower-order bounds on the patch.
-/

namespace LatticeProb.Elliptic

open Set HolderExtension.InteriorCutoff
open scoped ENNReal ContDiff

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- Multiplication by an ambient cutoff controls the coordinate Hölder
norm using only the function norms on the relative patch. -/
theorem c2HolderNorm_mul_le_of_lower_order_bounds {σ : ℝ}
    {S : Set (E (d := d))} (hS : IsOpen S)
    {χ u : E (d := d) → ℝ} (hχ : ContDiff ℝ 2 χ) (hu : ContDiffOn ℝ 2 u S)
    {A B : ℝ≥0∞} (hχ₀ : c0HolderNorm σ S χ ≤ A)
    (hχ₁ : ∀ i, c0HolderNorm σ S (partialDeriv i χ) ≤ A)
    (hχ₂ : ∀ i j, c0HolderNorm σ S (secondPartial i j χ) ≤ A)
    (hu₀ : c0HolderNorm σ S u ≤ B)
    (hu₁ : ∀ i, c0HolderNorm σ S (partialDeriv i u) ≤ B)
    (hu₂ : ∀ i j, c0HolderNorm σ S (secondPartial i j u) ≤ B) :
    c2HolderNorm σ S (χ * u) ≤ (↑(1 + 2 * d + 4 * d * d) : ℝ≥0∞) * (A * B) := by
  let P := A * B
  have hproduct {f g : E (d := d) → ℝ} (hf : c0HolderNorm σ S f ≤ A)
      (hg : c0HolderNorm σ S g ≤ B) : c0HolderNorm σ S (f * g) ≤ P :=
    (c0HolderNorm_mul_le f g).trans (mul_le_mul' hf hg)
  have h0 : supNorm S (χ * u) ≤ P := le_self_add.trans (hproduct hχ₀ hu₀)
  have h1 (i : Fin d) : supNorm S (partialDeriv i (χ * u)) ≤ P + P := by
    have he : EqOn (partialDeriv i (χ * u)) (χ * partialDeriv i u + partialDeriv i χ * u) S := by
      intro x hx
      exact partialDeriv_mul i (hχ.differentiable (by norm_num) x)
        ((hu.contDiffAt (hS.mem_nhds hx)).differentiableAt (by norm_num))
    refine (show supNorm S (partialDeriv i (χ * u)) ≤ c0HolderNorm σ S (partialDeriv i (χ * u)) from
      le_self_add).trans ?_
    rw [c0HolderNorm_congr he]
    exact (c0HolderNorm_add_le _ _).trans (add_le_add (hproduct hχ₀ (hu₁ i)) (hproduct (hχ₁ i) hu₀))
  have h2 (i j : Fin d) : c0HolderNorm σ S (secondPartial i j (χ * u)) ≤ P + P + P + P := by
    have he : EqOn (secondPartial i j (χ * u))
        (χ * secondPartial i j u + partialDeriv i χ * partialDeriv j u +
          partialDeriv j χ * partialDeriv i u + secondPartial i j χ * u) S := by
      intro x hx
      exact secondPartial_mul hχ.contDiffAt (hu.contDiffAt (hS.mem_nhds hx)) i j
    rw [c0HolderNorm_congr he]
    exact (c0HolderNorm_add_le _ _).trans (add_le_add
      ((c0HolderNorm_add_le _ _).trans (add_le_add
        ((c0HolderNorm_add_le _ _).trans (add_le_add (hproduct hχ₀ (hu₂ i j))
          (hproduct (hχ₁ i) (hu₁ j)))) (hproduct (hχ₁ j) (hu₁ i)))) (hproduct (hχ₂ i j) hu₀))
  have hsplit : c2HolderNorm σ S (χ * u) =
      supNorm S (χ * u) + (∑ i, supNorm S (partialDeriv i (χ * u))) +
        ∑ i, ∑ j, c0HolderNorm σ S (secondPartial i j (χ * u)) := by
    simp only [c2HolderNorm, c0HolderNorm, Finset.sum_add_distrib]
    ac_rfl
  rw [hsplit]
  calc
    _ ≤ P + (∑ _i : Fin d, (P + P)) + ∑ _i : Fin d, ∑ _j : Fin d, (P + P + P + P) :=
      add_le_add (add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      ring

/-- The full coordinate norm bounds the Hölder norms of the value and
each first and second coordinate derivative on an open convex patch. -/
theorem c0HolderNorm_jet_le_of_convex {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {S : Set (E (d := d))} (hS : IsOpen S) (hSc : Convex ℝ S)
    {u : E (d := d) → ℝ} (hu : ContDiffOn ℝ 2 u S) (hun : c2HolderNorm σ S u < ⊤) :
    c0HolderNorm σ S u ≤ ENNReal.ofReal (d + 3) * c2HolderNorm σ S u ∧
      (∀ i, c0HolderNorm σ S (partialDeriv i u) ≤ ENNReal.ofReal (d + 3) * c2HolderNorm σ S u) ∧
      ∀ i j, c0HolderNorm σ S (secondPartial i j u) ≤ ENNReal.ofReal (d + 3) * c2HolderNorm σ S u := by
  let N := (c2HolderNorm σ S u).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hscalar (g : E (d := d) → ℝ) (h₀ : ∀ x ∈ S, |g x| ≤ N)
      (h₁ : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ (d * N) * LatticeProb.Euclidean.Lattice.radius (x - y)) :
      c0HolderNorm σ S g ≤ ENNReal.ofReal (d + 3) * c2HolderNorm σ S u := by
    have h := add_le_add (supNorm_le_of_abs_bound h₀)
      (HolderExtension.holderSeminorm_le_of_abs_and_radius_lipschitz hσ hσ'
        (show (0 : ℝ) < 1 by norm_num) hN (by positivity) h₀ h₁)
    simp only [Real.one_rpow, div_one, one_mul] at h
    refine h.trans_eq ?_
    rw [← ENNReal.ofReal_add hN (by positivity), ← ENNReal.ofReal_toReal hun.ne,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨hscalar u (fun _ hx => abs_le_c2HolderNorm_toReal hun hx) ?_, ?_, ?_⟩
  · exact fun _ hx _ hy => HolderExtension.abs_sub_le_radius_of_coordinate_bound hS hSc
      (hu.of_le (by norm_num)) hN (fun i _ hz => abs_partialDeriv_le_c2HolderNorm_toReal hun i hz) hx hy
  · intro i
    apply hscalar _ (fun _ hx => abs_partialDeriv_le_c2HolderNorm_toReal hun i hx)
    intro x hx y hy
    exact (abs_sub_partialDeriv_le_of_convex hS hSc hu hun i hx hy).trans
      (mul_le_mul_of_nonneg_left (pi_norm_le_radius _) (by positivity))
  · intro i j
    have h := add_le_add (secondPartial_supNorm_le_c2HolderNorm (σ := σ) (S := S) (u := u) i j)
      (secondPartial_holderSeminorm_le_c2HolderNorm (σ := σ) (S := S) (u := u) i j)
    refine h.trans ?_
    rw [← two_mul]
    exact mul_le_mul' (by
      rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
      exact ENNReal.ofReal_le_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) d])) le_rfl

/-- A cutoff supported away from the edge of a convex patch gives a
whole-domain estimate in terms of the norm on that patch. -/
theorem c2HolderNorm_mul_le_of_convex_support_gap {σ τ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hτ : 0 < τ)
    {S U : Set (E (d := d))} (hS : IsOpen S) (hSc : Convex ℝ S)
    {χ u : E (d := d) → ℝ} (hχ : ContDiff ℝ 2 χ) (hu : ContDiffOn ℝ 2 u S)
    (hun : c2HolderNorm σ S u < ⊤)
    (hgap : ∀ x ∈ U, x ∉ S → ∀ y ∈ U, y ∈ tsupport χ →
      τ ≤ LatticeProb.Euclidean.Lattice.radius (x - y))
    {A : ℝ≥0∞} (hA : A < ⊤) (hχ₀ : c0HolderNorm σ S χ ≤ A)
    (hχ₁ : ∀ i, c0HolderNorm σ S (partialDeriv i χ) ≤ A)
    (hχ₂ : ∀ i j, c0HolderNorm σ S (secondPartial i j χ) ≤ A) :
    c2HolderNorm σ U (χ * u) ≤ ENNReal.ofReal (2 * max 1 ((τ ^ σ)⁻¹)) *
      (↑(1 + 2 * d + 4 * d * d) : ℝ≥0∞) * A * ENNReal.ofReal (d + 3) * c2HolderNorm σ S u := by
  obtain ⟨hu₀, hu₁, hu₂⟩ := c0HolderNorm_jet_le_of_convex hσ hσ' hS hSc hu hun
  have hp := c2HolderNorm_mul_le_of_lower_order_bounds hS hχ hu hχ₀ hχ₁ hχ₂ hu₀ hu₁ hu₂
  have hpfin := hp.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.mul_lt_top hA (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hun)))
  refine (c2HolderNorm_le_of_support_gap hσ.le hτ
    (fun x hx hxS y hy hyS => hgap x hx hxS y hy (tsupport_mul_subset_left hyS)) hpfin).trans ?_
  exact (mul_le_mul' le_rfl hp).trans_eq (by ring)

end LatticeProb.Elliptic
