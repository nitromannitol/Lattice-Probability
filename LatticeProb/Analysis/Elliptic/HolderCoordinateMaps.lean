import LatticeProb.Analysis.Elliptic.CompactHolderData
import LatticeProb.Analysis.Elliptic.HolderComposition
import LatticeProb.Analysis.Elliptic.HolderDataBounds
import LatticeProb.Analysis.Elliptic.HolderPatchAssembly

/-!
# Hölder coordinate maps on bounded neighborhoods

Smooth affine maps and graph charts have finite coordinate norms on
bounded balls. These properties are stable under composition.
-/

namespace LatticeProb.Elliptic

open Set Metric HolderExtension.PatchAssembly
open scoped ENNReal NNReal ContDiff

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- A continuously differentiable coordinate map is Lipschitz on each bounded ball. -/
theorem exists_lipschitzOnWith_ball_of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E (d := d) → F} (hφ : ContDiff ℝ 1 φ) (p : E (d := d)) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K φ (ball p R) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by norm_num)).continuousOn
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨K, (convex_ball p R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hφ.differentiable (by norm_num) x) ?_⟩
  intro x hx
  exact (hM x (ball_subset_closedBall hx)).trans (le_max_left _ _)

/-- Smooth coordinate functions have finite second-order Hölder norm on bounded balls. -/
theorem c2HolderNorm_ball_lt_top_of_contDiff_three {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {u : E (d := d) → ℝ} (hu : ContDiff ℝ 3 u) (p : E (d := d)) (R : ℝ) :
    c2HolderNorm σ (ball p R) u < ⊤ := by
  let r := max 1 R
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  let χ : ContDiffBump p := ⟨r, 2 * r, hr, by linarith⟩
  let v : E (d := d) → ℝ := χ * u
  have hv : ContDiff ℝ 3 v := χ.contDiff.mul hu
  have hn := c2HolderNorm_lt_top_of_contDiff_three_compactSupport hσ hσ' hv χ.hasCompactSupport.mul_right
  have he : EqOn u v (ball p R) := by
    intro x hx
    have h := χ.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_right _ _) (ball_subset_closedBall hx))
    change u x = χ x * u x
    rw [h, one_mul]
  rw [c2HolderNorm_congr_on_open isOpen_ball σ he]
  exact (c2HolderNorm_mono σ (subset_univ _) v).trans_lt hn

/-- Composition preserves finite Hölder norms of the coordinates on bounded balls. -/
theorem c2HolderNorm_ball_comp_coord_lt_top {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {φ ψ : E (d := d) → E (d := d)} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hφn : ∀ p R j, c2HolderNorm σ (ball p R) (fun x => φ x j) < ⊤)
    (hψn : ∀ p R j, c2HolderNorm σ (ball p R) (fun x => ψ x j) < ⊤)
    (p : E (d := d)) (R : ℝ) (j : Fin d) :
    c2HolderNorm σ (ball p R) (fun x => ψ (φ x) j) < ⊤ := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn hφ.continuous.continuousOn
  let T := ball (0 : E (d := d)) (1 + max A 0)
  have hmap : MapsTo φ (ball p R) T := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    exact (hA x (ball_subset_closedBall hx)).trans_lt (by linarith [le_max_left A 0])
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_ball_of_contDiff (hφ.of_le (by norm_num)) p R
  obtain ⟨C, _, hC⟩ := c2HolderNorm_comp hσ hσ' (ball p R) T isOpen_ball isOpen_ball
    (convex_ball _ _) (convex_ball _ _) φ hφ.contDiffOn hmap (hφn p R) K hK
  have hψj : ContDiffOn ℝ 2 (fun x => ψ x j) T := ((contDiff_apply ℝ ℝ j).comp hψ).contDiffOn
  exact ((hC _ hψj (hψn _ _ j)).2).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hψn _ _ j))

/-- Pull a finite Hölder norm on a convex coordinate patch back to an
arbitrary open partner, using bounds on a larger convex neighborhood. -/
theorem c2HolderNorm_comp_patch_lt_top {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {S S₀ T : Set (E (d := d))} (hS : IsOpen S) (hS₀ : IsOpen S₀) (hT : IsOpen T)
    (hSsub : S ⊆ S₀) (hS₀c : Convex ℝ S₀) (hTc : Convex ℝ T)
    {φ : E (d := d) → E (d := d)} (hφ : ContDiffOn ℝ 2 φ S₀) (hmap : MapsTo φ S T)
    (hφn : ∀ j, c2HolderNorm σ S₀ (fun x => φ x j) < ⊤)
    {K : ℝ≥0} (hLip : LipschitzOnWith K φ S₀)
    {v : E (d := d) → ℝ} (hv : ContDiffOn ℝ 2 v T) (hvn : c2HolderNorm σ T v < ⊤) :
    c2HolderNorm σ S (v ∘ φ) < ⊤ := by
  have hFirst (i j : Fin d) : holderSeminorm σ S (partialDeriv j (fun x => φ x i)) < ⊤ := by
    have hφi : ContDiffOn ℝ 2 (fun x => φ x i) S₀ := (contDiff_apply ℝ ℝ i).comp_contDiffOn hφ
    exact (holderSeminorm_mono σ hSsub _).trans_lt
      ((holderSeminorm_partialDeriv_le_c2HolderNorm_of_convex hσ hσ' hS₀ hS₀c hφi (hφn i) j).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφn i)))
  obtain ⟨C, _, hC⟩ := c2HolderNorm_comp_of_first_holder hσ hσ' S T hS hT φ (hφ.mono hSsub) hmap
    (fun j => (c2HolderNorm_mono σ hSsub _).trans_lt (hφn j)) hFirst K (hLip.mono hSsub)
    (d + 2) (by positivity)
  exact ((hC v hv hvn (fun j => holderSeminorm_partialDeriv_le_c2HolderNorm_of_convex
    hσ hσ' hT hTc hv hvn j)).2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvn)

end LatticeProb.Elliptic
