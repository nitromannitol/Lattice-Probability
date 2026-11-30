import LatticeProb.Analysis.Elliptic.FlattenedLaplacian
import LatticeProb.Lattice.Euclidean.Lattice

/-!
# Geometry of a ball tangent to a coordinate plane

The bottom hemisphere of the unit ball centred at a coordinate unit vector is a graph
whose height is determined by the squared tangential coordinates.
-/

noncomputable section

open scoped BigOperators Topology
open Filter
open LatticeProb.Euclidean.Lattice

namespace LatticeProb.Elliptic

/-- The squared distance from the centre of a tangent ball splits into normal and
 tangential contributions. -/
theorem radius_sub_single_one_sq {d : ℕ} (i : Fin d) (y : Fin d → ℝ) :
    radius (y - Pi.single i 1) ^ 2 =
      (y i - 1) ^ 2 + ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := by
  classical
  rw [radius_sq]
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin d => ((y - Pi.single i 1 : Fin d → ℝ) j) ^ 2)
    (Finset.mem_univ i)
  simp only [Pi.sub_apply, Pi.single_eq_same] at h
  simp only [Pi.sub_apply]
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [hji]

/-- The bottom hemisphere is nonnegative for every value of the tangential coordinates. -/
theorem sphere_bottom_nonneg {d : ℕ} (i : Fin d) (y : Fin d → ℝ) :
    0 ≤ 1 - Real.sqrt (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2) := by
  have hs : 0 ≤ ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg (y j)
  have h : Real.sqrt (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  linarith

/-- Every point of the closed ball lies on or above its bottom hemisphere. -/
theorem sphere_bottom_le_of_radius_le_one {d : ℕ} (i : Fin d) (y : Fin d → ℝ)
    (hy : radius (y - Pi.single i 1) ≤ 1) :
    1 - Real.sqrt (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2) ≤ y i := by
  have hr := radius_nonneg (y - Pi.single i 1)
  have hsq := radius_sub_single_one_sq i y
  have hs : 0 ≤ ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg (y j)
  have hrad : 0 ≤ 1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := by nlinarith [sq_nonneg (y i - 1)]
  have hsqrt := Real.sq_sqrt hrad
  have hsqrtn := Real.sqrt_nonneg (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2)
  nlinarith [sq_nonneg (y i - 1 + Real.sqrt (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2))]

/-- Every point of the open ball lies strictly above its bottom hemisphere. -/
theorem sphere_bottom_lt_of_radius_lt_one {d : ℕ} (i : Fin d) (y : Fin d → ℝ)
    (hy : radius (y - Pi.single i 1) < 1) :
    1 - Real.sqrt (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2) < y i := by
  have hr := radius_nonneg (y - Pi.single i 1)
  have hsq := radius_sub_single_one_sq i y
  have hs : 0 ≤ ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg (y j)
  have hrad : 0 ≤ 1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := by nlinarith [sq_nonneg (y i - 1)]
  have hsqrt := Real.sq_sqrt hrad
  have hsqrtn := Real.sqrt_nonneg (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2)
  nlinarith [sq_nonneg (y i - 1 + Real.sqrt (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2))]

/-- A sphere point below the height of the centre lies on the lower hemisphere. -/
theorem sphere_bottom_eq_of_radius_eq_one {d : ℕ} (i : Fin d) (y : Fin d → ℝ)
    (hy : radius (y - Pi.single i 1) = 1) (hi : y i ≤ 1) :
    1 - Real.sqrt (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2) = y i := by
  have hsq := radius_sub_single_one_sq i y
  rw [hy] at hsq
  have hrad : 0 ≤ 1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := by nlinarith [sq_nonneg (y i - 1)]
  have hsqrt := Real.sq_sqrt hrad
  have hsqrtn := Real.sqrt_nonneg (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2)
  nlinarith

/-- A smooth shear whose zero set agrees locally with the lower sphere, and which
maps the tangent unit ball into the upper half-space. -/
theorem exists_sphere_bottom_shear {d : ℕ} (i : Fin d) :
    ∃ (g : (Fin d → ℝ) → ℝ) (r : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ 0 < r ∧
      (∀ y t, g (Function.update y i t) = g y) ∧
      (∀ y, 0 ≤ g y) ∧
      (∀ y, radius (y - (Pi.single i 1 : Fin d → ℝ)) < 1 →
        0 < flattenGraph i 1 g y i) ∧
      (∀ y, radius (y - (Pi.single i 1 : Fin d → ℝ)) ≤ 1 →
        0 ≤ flattenGraph i 1 g y i) ∧
      (∀ y, radius (y - (Pi.single i 1 : Fin d → ℝ)) = 1 → ‖y‖ < r →
        flattenGraph i 1 g y i = 0) := by
  classical
  let S : (Fin d → ℝ) → ℝ := fun y => ∑ j ∈ Finset.univ.erase i, (y j) ^ 2
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := fun s => b s * (1 - Real.sqrt (1 - s))
  have hS : ContDiff ℝ (⊤ : ℕ∞) S := by
    apply ContDiff.sum
    intro j hj
    exact (contDiff_apply ℝ ℝ j).pow 2
  have hS0 : S 0 = 0 := by simp [S]
  have hS_nonneg (y : Fin d → ℝ) : 0 ≤ S y := by
    exact Finset.sum_nonneg fun j _ => sq_nonneg (y j)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x < 3 / 4
    · have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (1 - s)) x :=
        (contDiffAt_const.sub contDiffAt_id).sqrt (by change 1 - x ≠ 0; linarith)
      exact b.contDiffAt.mul (contDiffAt_const.sub hs)
    · have hx' : (1 / 2 : ℝ) < x := by linarith
      apply (show ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ)) x from
        contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hx'] with s hs
      have hb : b s = 0 := by
        apply b.zero_of_le_dist
        simp only [b, dist_zero_right, Real.norm_eq_abs]
        exact le_trans hs.le (le_abs_self s)
      simp [f, hb]
  have hne : ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), S y < 1 / 4 := by
    have hnear : ∀ᶠ s in 𝓝 (S 0), s < (1 / 4 : ℝ) := by
      apply eventually_lt_nhds
      rw [hS0]
      norm_num
    exact (hS.continuous.continuousAt (x := 0)).eventually hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hne
  refine ⟨fun y => f (S y), min r 1, hf.comp hS, lt_min hr zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro y t
    change f (S (Function.update y i t)) = f (S y)
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hji]
  · intro y
    change 0 ≤ b (S y) * (1 - Real.sqrt (1 - S y))
    apply mul_nonneg b.nonneg
    exact sphere_bottom_nonneg i y
  · intro y hy
    have hβ := sphere_bottom_lt_of_radius_lt_one i y hy
    have hβ0 := sphere_bottom_nonneg i y
    have hg : f (S y) ≤ 1 - Real.sqrt (1 - S y) := by
      exact mul_le_of_le_one_left hβ0 b.le_one
    simp only [flattenGraph, Function.update_self, one_mul]
    change 0 < y i - f (S y)
    linarith
  · intro y hy
    have hβ := sphere_bottom_le_of_radius_le_one i y hy
    have hβ0 := sphere_bottom_nonneg i y
    have hg : f (S y) ≤ 1 - Real.sqrt (1 - S y) := by
      exact mul_le_of_le_one_left hβ0 b.le_one
    simp only [flattenGraph, Function.update_self, one_mul]
    change 0 ≤ y i - f (S y)
    linarith
  · intro y hy hyr
    have hyr' : ‖y‖ < r := lt_of_lt_of_le hyr (min_le_left _ _)
    have hmem : y ∈ Metric.ball (0 : Fin d → ℝ) r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hyr'
    have hsmall : S y < 1 / 4 := hball hmem
    have hb : b (S y) = 1 := by
      apply b.one_of_mem_closedBall
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      rw [abs_of_nonneg (hS_nonneg y)]
      exact hsmall.le
    have hi : y i ≤ 1 := by
      have hcoord : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
      have hnorm : ‖y‖ < 1 := lt_of_lt_of_le hyr (min_le_right _ _)
      have := le_abs_self (y i)
      linarith
    have heq := sphere_bottom_eq_of_radius_eq_one i y hy hi
    simp only [flattenGraph, Function.update_self, one_mul]
    change y i - f (S y) = 0
    simp only [f, hb, one_mul]
    exact sub_eq_zero.mpr heq.symm

end LatticeProb.Elliptic
