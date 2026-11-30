import LatticeProb.Analysis.Elliptic.EuclideanBallDomain
import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation

/-!
# Lower-order interpolation on a Euclidean ball

A short contraction toward the center provides room for coordinate
segments, including near the boundary.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set Metric LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

/-- The coordinate Euclidean unit ball is convex. -/
theorem convex_radius_lt_one : Convex ℝ (Ball d) := by
  change Convex ℝ {x : E d | radius x < 1}
  rw [radius_lt_one_eq_preimage_ball]
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).linear_preimage
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.toLinearMap

private theorem abs_partialDeriv_le_of_ball_bounds {σ h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1 / 2)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 2 u (Ball d)) (hn : c2HolderNorm σ (Ball d) u < ⊤)
    (i : Fin d) {x : E d} (hx : x ∈ Ball d) :
    |partialDeriv i u x| ≤ 2 * (supNorm (Ball d) u).toReal / h +
      (2 * d) * h * (c2HolderNorm σ (Ball d) u).toReal := by
  let e := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm
  let ei : E d := Pi.single i 1
  let z := (1 - h) • x
  let M := (supNorm (Ball d) u).toReal
  let N := (c2HolderNorm σ (Ball d) u).toReal
  have hopen : IsOpen (Ball d) := (isC2HolderDomain_euclidean_unitBall σ).1
  have he : ‖e ei‖ = 1 := by
    change ‖(PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1
    rw [PiLp.norm_single, norm_one]
  have hx' : ‖e x‖ < 1 := by
    have h : x ∈ {x : E d | radius x < 1} := hx
    rw [radius_lt_one_eq_preimage_ball] at h
    exact mem_ball_zero_iff.mp h
  have hs : 0 < 1 - h := by linarith
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) : z + t • ei ∈ Ball d := by
    change radius (z + t • ei) < 1
    rw [radius_norm]
    change ‖e (z + t • ei)‖ < 1
    simp only [z, map_add, map_smul]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_nonneg ht.1, he, mul_one]
    have h := mul_lt_mul_of_pos_left hx' hs
    linarith [ht.2]
  obtain ⟨s, hst, hp⟩ := exists_partialDeriv_eq_forward_slope_of_mem_segment
    hopen i (hu.of_le (by norm_num)) hh hmem
  have hz : z ∈ Ball d := by simpa only [zero_smul, add_zero] using hmem 0 ⟨le_rfl, hh.le⟩
  have hzh := hmem h ⟨hh.le, le_rfl⟩
  have hzs := hmem s (Ioo_subset_Icc_self hst)
  have hmfin := supNorm_le_c2HolderNorm.trans_lt hn
  have hvalue : |partialDeriv i u (z + s • ei)| ≤ 2 * M / h := by
    rw [hp, abs_div, abs_of_pos hh]
    apply (div_le_div_iff_of_pos_right hh).mpr
    calc
      _ ≤ |u (z + h • ei)| + |u z| := abs_sub _ _
      _ ≤ M + M := add_le_add (abs_le_supNorm_toReal hmfin hzh) (abs_le_supNorm_toReal hmfin hz)
      _ = 2 * M := by ring
  have hdist : ‖x - (z + s • ei)‖ ≤ 2 * h := by
    have hsub : x - (z + s • ei) = h • x + (-s) • ei := by
      ext j
      simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hh, abs_neg, abs_of_pos hst.1]
    have hn' : ‖x‖ ≤ 1 := (pi_norm_le_radius x).trans hx.le
    have he' : ‖ei‖ = 1 := by simp [ei, Pi.norm_single]
    rw [he', mul_one]
    calc
      _ ≤ h * 1 + h := add_le_add (mul_le_mul_of_nonneg_left hn' hh.le) hst.2.le
      _ = _ := by ring
  have hcompare := (abs_sub_partialDeriv_le_of_convex hopen convex_radius_lt_one hu hn i hx hzs).trans
    (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ (d : ℝ) * N))
  calc
    _ ≤ |partialDeriv i u x - partialDeriv i u (z + s • ei)| +
        |partialDeriv i u (z + s • ei)| := by
      simpa only [sub_add_cancel] using abs_add_le
        (partialDeriv i u x - partialDeriv i u (z + s • ei)) (partialDeriv i u (z + s • ei))
    _ ≤ (d * N) * (2 * h) + 2 * M / h := add_le_add hcompare hvalue
    _ = _ := by ring

/-- The value and first partial Hölder norms on the unit ball admit small-parameter interpolation. -/
theorem exists_c0HolderNorm_lower_order_le_of_unitBall {σ ε : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E d → ℝ},
      ContDiffOn ℝ 2 u (Ball d) → c2HolderNorm σ (Ball d) u < ⊤ →
      c0HolderNorm σ (Ball d) u ≤ ENNReal.ofReal C * supNorm (Ball d) u +
        ENNReal.ofReal ε * c2HolderNorm σ (Ball d) u ∧
      ∀ i, c0HolderNorm σ (Ball d) (partialDeriv i u) ≤ ENNReal.ofReal C * supNorm (Ball d) u +
        ENNReal.ofReal ε * c2HolderNorm σ (Ball d) u := by
  exact exists_c0HolderNorm_lower_order_le_of_convex
    (isC2HolderDomain_euclidean_unitBall σ).1 convex_radius_lt_one
    (show 0 ≤ (2 : ℝ) * d by positivity) hσ hσ' hε
    (fun hh hh₁ _ hu hn i _ hx => abs_partialDeriv_le_of_ball_bounds hh hh₁ hu hn i hx)

end LatticeProb.Elliptic.HolderExtension
