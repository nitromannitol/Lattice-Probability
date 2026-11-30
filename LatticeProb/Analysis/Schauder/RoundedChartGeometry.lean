import LatticeProb.Analysis.Elliptic.EuclideanBallDomain
import LatticeProb.Analysis.Schauder.RoundedCoordinateMaps

/-!
# Geometry of a rounded Dirichlet chart

The centered sphere cap lies on the original boundary after applying
the inverse chart. A small physical neighborhood on the domain side
is sent back into the unit ball.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Euclidean.Lattice
open LatticeProb.Elliptic.HolderExtension
open scoped Topology

variable {d : ℕ}
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

/-- Membership in the closed coordinate unit ball is determined by the Euclidean radius. -/
theorem mem_closure_coordinate_unitBall_iff {x : E d} :
    x ∈ closure (Ball d) ↔ radius x ≤ 1 := by
  rw [closure_radius_lt_one_eq_preimage_closedBall, mem_preimage, mem_closedBall_zero_iff, radius_norm]
  rfl

/-- Membership in the frontier of the coordinate unit ball is the Euclidean unit-radius condition. -/
theorem mem_frontier_coordinate_unitBall_iff {x : E d} :
    x ∈ frontier (Ball d) ↔ radius x = 1 := by
  rw [frontier_radius_lt_one_eq_preimage_sphere, mem_preimage, mem_sphere_zero_iff_norm, radius_norm]
  rfl

/-- Centering the bottom sphere cap gives the unit-ball geometry and the
exact boundary correspondence required by Dirichlet regularity. -/
theorem roundedChart_geometry {U : Set (E d)} {p : E d} (i : Fin d)
    {R r ρ : ℝ} (hR : 0 < R) (hr : 0 < r) (hρ : 0 < ρ)
    {g : E d → ℝ} (hg₀ : g 0 = 0) (hgind : ∀ x t, g (Function.update x i t) = g x)
    (hgI : ∀ z, radius (z - Pi.single i 1) < 1 → 0 < flattenGraph i 1 g z i)
    (hgC : ∀ z, radius (z - Pi.single i 1) ≤ 1 → 0 ≤ flattenGraph i 1 g z i)
    (hgF : ∀ z, radius (z - Pi.single i 1) = 1 → ‖z‖ < ρ → flattenGraph i 1 g z i = 0)
    (hgLocal : ∀ z, ‖z‖ < ρ → (radius (z - Pi.single i 1) < 1 ↔ 0 < flattenGraph i 1 g z i))
    {φ ψ : E d → E d} (hφp : φ p = 0)
    (hInv : Function.RightInverse ψ φ)
    (hside : ∀ x ∈ ball p R, (x ∈ U ↔ 0 < φ x i) ∧
      (x ∈ closure U ↔ 0 ≤ φ x i) ∧ (x ∈ frontier U ↔ φ x i = 0))
    (hφ : Continuous (roundCoordinates i r g φ))
    (hnear : MapsTo (roundCoordinatesInv i r g ψ) (closure (Ball d)) (ball p R)) :
    let q : E d := -(Pi.single i 1)
    let Φ := roundCoordinates i r g φ
    let Ψ := roundCoordinatesInv i r g ψ
    q ∈ frontier (Ball d) ∧ Φ p = q ∧
      MapsTo Ψ (Ball d) U ∧ MapsTo Ψ (closure (Ball d)) (closure U) ∧
      MapsTo Ψ (frontier (Ball d) ∩ ball q ρ) (frontier U) ∧
      ∃ R₀ : ℝ, 0 < R₀ ∧ MapsTo Φ (U ∩ ball p R₀) (Ball d) := by
  classical
  let c : E d := Pi.single i 1
  let q := -c
  let Φ := roundCoordinates i r g φ
  let Ψ := roundCoordinatesInv i r g ψ
  have hq : q ∈ frontier (Ball d) := by
    rw [mem_frontier_coordinate_unitBall_iff, radius_norm]
    change ‖-(PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1
    simp [PiLp.norm_single]
  have hΦp : Φ p = q := by
    have he : unflattenGraph i 1 g 0 = (0 : E d) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [unflattenGraph, hg₀]
      · simp [unflattenGraph, Function.update_of_ne hj]
    simp only [Φ, roundCoordinates, hφp, smul_zero, he, zero_sub, q, c]
  have hplot (y : E d) : φ (Ψ y) i = r * flattenGraph i 1 g (y + c) i := by
    change φ (ψ (r • flattenGraph i 1 g (y + c))) i = _
    rw [hInv (r • flattenGraph i 1 g (y + c)), Pi.smul_apply, smul_eq_mul]
  have hclose : MapsTo Ψ (closure (Ball d)) (closure U) := by
    intro y hy
    apply ((hside (Ψ y) (hnear hy)).2.1).mpr
    rw [hplot]
    exact mul_nonneg hr.le (hgC (y + c) (by
      rw [add_sub_cancel_right]
      exact mem_closure_coordinate_unitBall_iff.mp hy))
  refine ⟨hq, hΦp, ?_, hclose, ?_, ?_⟩
  · intro y hy
    apply ((hside (Ψ y) (hnear (subset_closure hy))).1).mpr
    rw [hplot]
    exact mul_pos hr (hgI (y + c) (by rw [add_sub_cancel_right]; exact hy))
  · intro y hy
    apply ((hside (Ψ y) (hnear (frontier_subset_closure hy.1))).2.2).mpr
    rw [hplot, hgF (y + c) ?_ ?_, mul_zero]
    · rw [add_sub_cancel_right]
      exact mem_frontier_coordinate_unitBall_iff.mp hy.1
    · simpa only [mem_ball, dist_eq_norm, q, sub_neg_eq_add] using hy.2
  · have hmem : Φ ⁻¹' ball q ρ ∈ 𝓝 p :=
      hφ.continuousAt.preimage_mem_nhds (by
        change ball q ρ ∈ 𝓝 (Φ p)
        rw [hΦp]
        exact ball_mem_nhds _ hρ)
    obtain ⟨s, hs, hsmap⟩ := Metric.mem_nhds_iff.mp hmem
    let R₀ := min R s
    have hR₀ : 0 < R₀ := lt_min hR hs
    refine ⟨R₀, hR₀, ?_⟩
    intro x hx
    have hxU : 0 < φ x i :=
      ((hside x (ball_subset_ball (min_le_left _ _) hx.2)).1).mp hx.1
    have hΦx : ‖Φ x + c‖ < ρ := by
      have h := hsmap (ball_subset_ball (min_le_right _ _) hx.2)
      simpa only [mem_preimage, mem_ball, dist_eq_norm, q, sub_neg_eq_add] using h
    have hx' : 0 < flattenGraph i 1 g (Φ x + c) i := by
      simp only [Φ, roundCoordinates, c, sub_add_cancel,
        flattenGraph_unflattenGraph i 1 g (by norm_num) hgind, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hr) hxU
    have h := (hgLocal (Φ x + c) hΦx).mpr hx'
    rw [add_sub_cancel_right] at h
    exact h

end LatticeProb.Analysis.Schauder
