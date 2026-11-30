import LatticeProb.Analysis.Schauder.RoundedCoordinateMaps

/-!
# Uniform bounds on the inverse of a shrinking rounded chart

Before applying the original graph inverse, the rounded inverse is
the product of the dilation radius and a fixed smooth map on a
bounded set.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic
open LatticeProb.Elliptic.HolderExtension
open scoped NNReal ContDiff

variable {d : ℕ}

/-- The rounded inverse approaches the original boundary point at
linear rate in the physical scale, including in its Lipschitz constant. -/
theorem exists_roundedInverse_lipschitz_and_dist_le (i : Fin d)
    {g : E d → ℝ} (hg : ContDiff ℝ 1 g) {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ)
    {p : E d} (hp : ψ 0 = p) :
    ∃ (C : ℝ) (hC : 1 ≤ C), ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 / C →
      (∀ y ∈ closedBall (0 : E d) 1, ‖roundCoordinatesInv i r g ψ y - p‖ ≤ C * r) ∧
      LipschitzOnWith ⟨C * r, mul_nonneg (zero_le_one.trans hC) hr.le⟩
        (roundCoordinatesInv i r g ψ) (closedBall (0 : E d) 1) := by
  let S := closedBall (0 : E d) 1
  let T := ball (0 : E d) 2
  let G (y : E d) := flattenGraph i 1 g (y + Pi.single i 1)
  have hG : ContDiff ℝ 1 G :=
    (contDiff_flattenGraph_one i hg).comp (contDiff_id.add contDiff_const)
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_ball_of_contDiff hG (0 : E d) 2
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_ball_of_contDiff hψ (0 : E d) 2
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E d) 1).exists_bound_of_continuousOn hG.continuous.continuousOn
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  let C := 1 + M + (L : ℝ) * M + (L : ℝ) * ↑K
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg L.coe_nonneg hM, mul_nonneg L.coe_nonneg K.coe_nonneg]
  have hCp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC, ?_⟩
  intro r hr hrC
  have hrCM : r * C ≤ 1 := (le_div_iff₀ hCp).mp hrC
  have hMap : MapsTo (fun y => r • G y) S T := by
    intro y hy
    apply mem_ball_zero_iff.mpr
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hyM : ‖G y‖ ≤ M := (hM₀ y hy).trans (le_max_left _ _)
    have hMC : M ≤ C := by
      dsimp [C]
      nlinarith [mul_nonneg L.coe_nonneg hM, mul_nonneg L.coe_nonneg K.coe_nonneg]
    have hh := mul_le_mul_of_nonneg_left (hyM.trans hMC) hr.le
    linarith [hh.trans hrCM]
  have hψlip := hL
  have hSR : S ⊆ T := closedBall_subset_ball (by norm_num)
  constructor
  · intro y hy
    have h :=
      hψlip.dist_le_mul (r • G y) (hMap hy) 0 (show (0 : E d) ∈ T from mem_ball_self (by norm_num))
    rw [hp, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, dist_eq_norm] at h
    change ‖ψ (r • G y) - p‖ ≤ C * r
    calc
      _ ≤ (L : ℝ) * (r * ‖G y‖) := h
      _ ≤ (L : ℝ) * (r * M) := by gcongr; exact (hM₀ y hy).trans (le_max_left _ _)
      _ = ((L : ℝ) * M) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        dsimp [C]
        nlinarith [mul_nonneg L.coe_nonneg K.coe_nonneg]) hr.le
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h :=
      hψlip.dist_le_mul (r • G x) (hMap hx) (r • G y) (hMap hy)
    have hG' := hK.dist_le_mul x (hSR hx) y (hSR hy)
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at h
    rw [dist_eq_norm] at hG'
    calc
      _ ≤ (L : ℝ) * (r * ‖G x - G y‖) := h
      _ ≤ (L : ℝ) * (r * (K * dist x y)) := by gcongr
      _ = ((L : ℝ) * K) * r * dist x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
        dsimp [C]
        nlinarith [mul_nonneg L.coe_nonneg hM]) hr.le) dist_nonneg

end LatticeProb.Analysis.Schauder
