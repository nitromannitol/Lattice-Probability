import LatticeProb.Analysis.Elliptic.HolderComposedOscillation
import LatticeProb.Analysis.Schauder.RoundedChartGeometry
import LatticeProb.Analysis.Schauder.RoundedPrincipalFactor
import LatticeProb.Analysis.Schauder.ScaledBoundaryInverse

/-!
# Rounded charts with small Hölder principal error

Choose a sphere shear with small first derivatives. Then shrink the
physical chart so its derivative is close to its aligned value at
the boundary point.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly LatticeProb.Euclidean.Lattice
open scoped ENNReal NNReal ContDiff

variable {d : ℕ}
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

/-- A rounded chart has the exact boundary correspondence and controls
the coefficients of the transported Dirichlet equation. -/
theorem exists_rounded_boundary_chart {σ δ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hδ : 0 < δ)
    {U : Set (E d)} (hU : IsC2HolderDomain σ U) {p : E d} (hp : p ∈ frontier U)
    (hround : ∀ (i : Fin d) (ε : ℝ), 0 < ε → ∃ (g : E d → ℝ) (ρ : ℝ),
      0 < ρ ∧ ContDiff ℝ ∞ g ∧ g 0 = 0 ∧
      (∀ x t, g (Function.update x i t) = g x) ∧
      (∀ z, radius (z - Pi.single i 1) < 1 → 0 < flattenGraph i 1 g z i) ∧
      (∀ z, radius (z - Pi.single i 1) ≤ 1 → 0 ≤ flattenGraph i 1 g z i) ∧
      (∀ z, radius (z - Pi.single i 1) = 1 → ‖z‖ < ρ → flattenGraph i 1 g z i = 0) ∧
      (∀ z, ‖z‖ < ρ → (radius (z - Pi.single i 1) < 1 ↔ 0 < flattenGraph i 1 g z i)) ∧
      ∀ j, c0HolderNorm σ univ (partialDeriv j g) ≤ ENNReal.ofReal ε) :
    ∃ (q : E d) (R₀ ρ r : ℝ) (Φ Ψ : E d → E d) (L : ℝ≥0),
      0 < R₀ ∧ 0 < ρ ∧ 0 < r ∧ ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 Ψ ∧
      Φ p = q ∧ q ∈ frontier (Ball d) ∧
      Function.LeftInverse Ψ Φ ∧ Function.RightInverse Ψ Φ ∧
      MapsTo Φ (U ∩ ball p R₀) (Ball d) ∧
      MapsTo Ψ (Ball d) U ∧ MapsTo Ψ (closure (Ball d)) (closure U) ∧
      MapsTo Ψ (frontier (Ball d) ∩ ball q ρ) (frontier U) ∧
      LipschitzOnWith L Ψ (Ball d) ∧
      (∀ x R j, c2HolderNorm σ (ball x R) (fun y => Φ y j) < ⊤) ∧
      (∀ j k, c0HolderNorm σ (Ball d) (principalError
        (fun y l j => r * partialDeriv l (fun z => Φ z j) (Ψ y)) j k) ≤ ENNReal.ofReal δ) ∧
      ∀ j, c0HolderNorm σ (Ball d) (fun y => r ^ 2 * laplacian (fun z => Φ z j) (Ψ y)) < ⊤ := by
  obtain ⟨i, R, φ, ψ, hR, hφ, hψ, hφp, hψ₀, hInv, hInv', hφn, hψn, hside, hbase, hI⟩ :=
    exists_aligned_flat_chart hσ hσ' hU hp
  let S := Ball d
  let η := min 1 (δ / (3 * (d + 1)))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηδ : 3 * (d : ℝ) * η ≤ δ := by
    have hm : η * (3 * (d + 1)) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  let H := ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap‖
  let D := max 1 (H ^ σ)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let ε := η / (4 * (d + 1) * D)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨g, ρ, hρ, hg, hg₀, hgInd, hgI, hgC, hgF, hgLocal, hgsmall⟩ := hround i ε hε
  have hgD (j : Fin d) : c0HolderNorm σ S (fun y => partialDeriv j g (y + Pi.single i 1)) ≤
      ENNReal.ofReal (η / (4 * (d + 1))) := by
    let τ (y : E d) := y + Pi.single i 1
    have hτ : LipschitzWith 1 τ := LipschitzWith.of_dist_le_mul (fun x y => by simp [τ, dist_add_right])
    have h := c0HolderNorm_comp_le_of_lipschitzOnWith hσ.le
      ((hgsmall j).trans_lt ENNReal.ofReal_lt_top) (mapsTo_univ τ S) hτ.lipschitzOnWith
    change c0HolderNorm σ S ((partialDeriv j g) ∘ τ) ≤ ENNReal.ofReal _ * _ at h
    have hscale : D * ε = η / (4 * (d + 1)) := by
      dsimp only [ε]
      field_simp
    have hh : c0HolderNorm σ S ((partialDeriv j g) ∘ τ) ≤
        ENNReal.ofReal D * c0HolderNorm σ univ (partialDeriv j g) := by
      simpa only [H, D, NNReal.coe_one, mul_one] using h
    exact hh.trans ((mul_le_mul' le_rfl (hgsmall j)).trans_eq (by rw [← ENNReal.ofReal_mul hD.le, hscale]))
  obtain ⟨C, hC, hCest⟩ := exists_roundedInverse_lipschitz_and_dist_le i
    (hg.of_le (by simp)) (hψ.of_le (by norm_num)) hψ₀
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let F (l j : Fin d) := partialDeriv l (fun x => φ x j)
  have hF (l j : Fin d) : ContDiff ℝ 1 (F l j) :=
    (((contDiff_apply ℝ ℝ j).comp hφ).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  choose L hL using fun l j : Fin d => exists_lipschitzOnWith_ball_of_contDiff (hF l j) p 1
  let W : ℝ := 1 + ∑ l, ∑ j, (L l j : ℝ)
  have hW : 0 < W := by dsimp [W]; positivity
  have hLW (l j : Fin d) : (L l j : ℝ) ≤ W := by
    have h₁ := Finset.single_le_sum (f := fun k => (L l k : ℝ))
      (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (f := fun m => ∑ k, (L m k : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ l)
    exact (h₁.trans h₂).trans (le_add_of_nonneg_left zero_le_one)
  let r := min (1 / C) (min (R / (2 * C)) (min (1 / (2 * C)) (η / (8 * C * W))))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hr1 : r ≤ 1 / C := min_le_left _ _
  have hrR : C * r < R := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
      ((min_le_right _ _).trans (min_le_left _ _) : r ≤ R / (2 * C))
    nlinarith
  have hr0 : C * r < 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) : r ≤ 1 / (2 * C))
    nlinarith
  have hrη : 4 * C * W * r ≤ η / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * C * W)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) : r ≤ η / (8 * C * W))
    nlinarith
  let Φ := roundCoordinates i r g φ
  let Ψ := roundCoordinatesInv i r g ψ
  let K : ℝ≥0 := ⟨C * r, by positivity⟩
  obtain ⟨hΨC, hΨLip⟩ := hCest hr hr1
  have hClosed : closure S ⊆ closedBall (0 : E d) 1 := by
    intro y hy
    exact mem_closedBall_zero_iff.mpr ((pi_norm_le_radius y).trans (mem_closure_coordinate_unitBall_iff.mp hy))
  have hSub : S ⊆ closedBall (0 : E d) 1 := subset_closure.trans hClosed
  have hK : LipschitzOnWith K Ψ S := hΨLip.mono hSub
  have hmapR : MapsTo Ψ (closure S) (ball p R) := by
    intro y hy
    exact mem_ball.mpr (by rw [dist_eq_norm]; exact (hΨC y (hClosed hy)).trans_lt hrR)
  have hmap1 : MapsTo Ψ S (ball p 1) := by
    intro y hy
    exact mem_ball.mpr (by rw [dist_eq_norm]; exact (hΨC y (hSub hy)).trans_lt hr0)
  have hsmall (l j : Fin d) :
      c0HolderNorm σ S (fun y => F l j (Ψ y) - F l j p) ≤ ENNReal.ofReal (η / 2) := by
    have h := c0HolderNorm_comp_sub_const_le_of_lipschitz hσ hσ' hmap1 (hL l j) hK
      (mem_ball_self zero_lt_one) (fun y hy => hΨC y (hSub hy))
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    exact (show 4 * (L l j : ℝ) * (C * r) ≤ 4 * C * W * r by
      calc
        _ ≤ 4 * W * (C * r) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hLW l j) (by norm_num)) (by positivity)
        _ = _ := by ring).trans hrη
  obtain ⟨hΦ, hΦn⟩ := roundCoordinates_holder hσ hσ' i r hg hφ hφn
  obtain ⟨hΨ, _⟩ := roundCoordinatesInv_holder hσ hσ' i r hg hψ hψn
  obtain ⟨hq, hΦp, hΨU, hΨclos, hΨfront, R₀, hR₀, hΦmap⟩ :=
    roundedChart_geometry i hR hr hρ hg₀ hgInd hgI hgC hgF hgLocal hφp hInv'
      hside hΦ.continuous hmapR
  refine ⟨-(Pi.single i 1), R₀, ρ, r, Φ, Ψ, K, hR₀, hρ, hr, hΦ, hΨ, hΦp, hq,
    roundCoordinates_leftInverse i hr.ne' hgInd hInv, roundCoordinates_rightInverse i hr.ne' hgInd hInv',
    hΦmap, hΨU, hΨclos, hΨfront, hK, hΦn, ?_, ?_⟩
  · intro j k
    exact (c0HolderNorm_round_principalError_le hη hη₁ i hr.ne'
      (hg.of_le (by simp)) hgInd (hφ.of_le (by norm_num)) hInv'
      hbase hI hsmall hgD j k).trans (ENNReal.ofReal_le_ofReal hηδ)
  · intro j
    let z := laplacian (fun x => Φ x j)
    have hz : c0HolderNorm σ (ball p R) z < ⊤ :=
      (c0HolderNorm_laplacian_le _ _).trans_lt (hΦn p R j)
    have h := c0HolderNorm_comp_le_of_lipschitzOnWith hσ.le hz
      (fun _ hy => hmapR (subset_closure hy)) hK
    have hfin := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz)
    change c0HolderNorm σ S ((r ^ 2 : ℝ) • (z ∘ Ψ)) < ⊤
    rw [c0HolderNorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

end LatticeProb.Analysis.Schauder
