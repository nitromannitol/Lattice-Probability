import LatticeProb.Analysis.Elliptic.HolderCompositionConvex
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Boundary data for a flat trace lift

Project the Laplacian onto the boundary and keep it constant in the normal
coordinate. The projection preserves the size and Hölder bounds and the
datum is supported in a bounded set of tangential coordinates.
-/

namespace LatticeProb.Elliptic

open Set Metric MeasureTheory LatticeProb.Euclidean.Lattice
open scoped BigOperators

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- A smooth profile supported in the unit ball with Haar integral one. -/
theorem exists_boundaryLift_profile {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [HasContDiffBump V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [Measure.IsAddHaarMeasure ν] :
    ∃ η : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ tsupport η ⊆ closedBall (0 : V) 1 ∧
      ∫ z, η z ∂ν = 1 := by
  let φ : ContDiffBump (0 : V) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨φ.normed ν, φ.contDiff_normed, ?_, φ.integral_normed⟩
  exact (φ.tsupport_normed_eq (μ := ν)).le

/-- Removing one coordinate cannot increase the Euclidean distance. -/
theorem radius_update_zero_sub_le (i : Fin d) (x y : E (d := d)) :
    radius (Function.update x i 0 - Function.update y i 0) ≤ radius (x - y) := by
  unfold radius
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  by_cases hji : j = i
  · subst j
    simpa only [Pi.sub_apply, Function.update_self, sub_self, zero_pow (by decide : 2 ≠ 0)] using
      sq_nonneg (x i - y i)
  · simp only [Pi.sub_apply, Function.update_of_ne hji, le_refl]

/-- A compactly supported (C^2) function has a Laplacian trace that is bounded
and Hölder in all coordinates after extension by the normal projection. -/
theorem exists_laplacian_trace_datum (i : Fin d) {σ M H : ℝ}
    (hσ : 0 ≤ σ) (hH : 0 ≤ H)
    {u : E (d := d) → ℝ} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (huM : ∀ x, x i = 0 → |laplacian u x| ≤ M)
    (huH : ∀ x y, x i = 0 → y i = 0 →
      |laplacian u x - laplacian u y| ≤ H * radius (x - y) ^ σ) :
    ∃ (g : E (d := d) → ℝ) (R : ℝ), 0 < R ∧ Continuous g ∧
      (∀ x, g x = laplacian u (Function.update x i 0)) ∧
      (∀ x, |g x| ≤ M) ∧
      (∀ x y, |g x - g y| ≤ H * radius (x - y) ^ σ) ∧
      ∀ x, R < ‖Function.update x i 0‖ → g x = 0 := by
  let g (x : E (d := d)) := laplacian u (Function.update x i 0)
  obtain ⟨r, hr⟩ := huc.isCompact.isBounded.subset_closedBall (0 : E (d := d))
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have cΔ : Continuous (laplacian u) := by
    unfold laplacian secondPartial
    exact continuous_finsetSum _ (fun j _ => hu.continuous_iteratedFDeriv'.eval continuous_const)
  have cproj : Continuous (fun x : E (d := d) => Function.update x i 0) := by
    apply continuous_pi
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using
        (continuous_const : Continuous fun _ : E (d := d) => (0 : ℝ))
    · simpa only [Function.update_of_ne hji] using
        (continuous_apply j : Continuous fun x : E (d := d) => x j)
  refine ⟨g, R, hR, cΔ.comp cproj, fun _ => rfl, ?_, ?_, ?_⟩
  · exact fun x => huM _ (Function.update_self i 0 x)
  · intro x y
    refine (huH _ _ (Function.update_self i 0 x) (Function.update_self i 0 y)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (radius_nonneg _) (radius_update_zero_sub_le i x y) hσ) hH
  · intro x hx
    have hn : Function.update x i (0 : ℝ) ∉ tsupport u := by
      intro h
      have hx' := mem_closedBall.mp (hr h)
      rw [dist_zero_right] at hx'
      exact (not_le_of_gt hx) (hx'.trans (le_max_right _ _))
    have h0 : iteratedFDeriv ℝ 2 u (Function.update x i 0) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_iteratedFDeriv_subset 2 h)
    simp [g, laplacian, secondPartial, h0]

end LatticeProb.Elliptic
