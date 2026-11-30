import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth approximation with a fixed zero boundary patch

Extend the continuous boundary values and multiply by a smooth factor
that vanishes near the smaller patch. Smooth approximation then
preserves the vanishing and keeps the error on the whole boundary.
-/

namespace LatticeProb.Elliptic

open Set Metric
open scoped ContDiff

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- Approximate continuous data on a compact boundary by compactly
supported smooth functions that vanish on a fixed smaller patch. -/
theorem exists_smooth_boundary_approximation {S : Set (E (d := d))}
    (hS : IsCompact S) {v : E (d := d) → ℝ} (hv : ContinuousOn v S)
    {p : E (d := d)} {r R ε : ℝ} (hr : 0 < r) (hrR : r < R) (hε : 0 < ε)
    (hv0 : ∀ x ∈ S ∩ ball p R, v x = 0) :
    ∃ g : E (d := d) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x ∈ ball p r, g x = 0) ∧ ∀ x ∈ S, |g x - v x| ≤ ε := by
  let vS : C(S, ℝ) := ⟨fun x => v x, continuousOn_iff_continuous_domRestrict.mp hv⟩
  obtain ⟨V, hV⟩ := ContinuousMap.exists_restrict_eq hS.isClosed vS
  have hVeq (x : E (d := d)) (hx : x ∈ S) : V x = v x :=
    congrArg (fun f : C(S, ℝ) => f ⟨x, hx⟩) hV
  obtain ⟨M, hM⟩ := hS.isBounded.subset_closedBall (0 : E (d := d))
  let L := max 1 M
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let θ : ContDiffBump (0 : E (d := d)) := ⟨L, 2 * L, hL, by linarith⟩
  let χ : ContDiffBump p := ⟨r, R, hr, hrR⟩
  let F : E (d := d) → ℝ := fun x => θ x * (1 - χ x) * V x
  have hF : Continuous F := (θ.continuous.mul (continuous_const.sub χ.continuous)).mul
    V.continuous
  have hFc : HasCompactSupport F := (θ.hasCompactSupport.mul_right).mul_right
  have hFS : EqOn F v S := by
    intro x hx
    have ht : θ x = 1 := θ.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_right _ _) (hM hx))
    by_cases hxR : x ∈ ball p R
    · rw [hv0 x ⟨hx, hxR⟩]
      simp only [F, hVeq x hx, hv0 x ⟨hx, hxR⟩, mul_zero]
    · have hdist : R ≤ dist x p := le_of_not_gt hxR
      change θ x * (1 - χ x) * V x = v x
      rw [ht, χ.zero_of_le_dist hdist, hVeq x hx, sub_zero, one_mul, one_mul]
  obtain ⟨g, hg, hdist, hsupp⟩ :=
    hF.exists_contDiff_approx (⊤ : ℕ∞) continuous_const (fun _ => hε)
  refine ⟨g, hg, hFc.isCompact.of_isClosed_subset (isClosed_tsupport g) (closure_mono hsupp), ?_, ?_⟩
  · intro x hx
    have hFx : F x = 0 := by
      have hc := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
      simp only [F, hc, sub_self, mul_zero, zero_mul]
    by_contra h
    exact (hsupp (Function.mem_support.mpr h)) hFx
  · intro x hx
    have h := (hdist x).le
    rw [Real.dist_eq, hFS hx] at h
    exact h

end LatticeProb.Elliptic
