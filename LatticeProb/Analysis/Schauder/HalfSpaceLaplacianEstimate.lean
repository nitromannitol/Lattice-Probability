import LatticeProb.Analysis.Schauder.HalfSpaceTraceReduction

/-!
# The half-space Laplacian estimate from a forcing trace lift

A lift controlled by the scalar forcing norm supplies the full
half-space estimate in extended nonnegative Hölder norms.
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}

/-- A uniform compactly supported lift of the Laplacian trace yields the
half-space estimate in the coordinate norms. -/
theorem exists_c2HolderNorm_halfSpace_le_of_bounded_trace_lifts {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1)
    (hlift : ∃ L : ℝ, 0 ≤ L ∧ ∀ (i : Fin d) {u : E d → ℝ},
      ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H : ℝ, 0 ≤ H → (∀ x, x i = 0 → |laplacian u x| ≤ H) →
      (∀ x y, x i = 0 → y i = 0 → |laplacian u x - laplacian u y| ≤ H * radius (x - y) ^ σ) →
      ∃ w : E d → ℝ, ContDiff ℝ 2 w ∧ HasCompactSupport w ∧
        (∀ x, x i = 0 → w x = 0 ∧ laplacian w x = laplacian u x) ∧
        c2HolderNorm σ (halfSpace i) w ≤ ENNReal.ofReal (L * H)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) (u : E d → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u → (∀ x, x i = 0 → u x = 0) →
      c2HolderNorm σ (halfSpace i) u ≤ ENNReal.ofReal C *
        (supNorm (halfSpace i) u + c0HolderNorm σ (halfSpace i) (laplacian u)) := by
  obtain ⟨L, hL, hLift⟩ := hlift
  obtain ⟨C, hC, hest⟩ := exists_c2HolderNorm_halfSpace_le_of_trace_lift (d := d) hσ hσ' hL
  refine ⟨C, hC, ?_⟩
  intro i u hu huc hu0
  let S := halfSpace i
  by_cases hf : c0HolderNorm σ S (laplacian u) < ⊤
  · obtain ⟨M₀, hM₀⟩ := hu.continuous.bounded_above_of_compact_support huc
    have hm : supNorm S u < ⊤ :=
      (supNorm_le_of_abs_bound fun x _ => by simpa only [Real.norm_eq_abs] using hM₀ x).trans_lt
        ENNReal.ofReal_lt_top
    let M := (supNorm S u).toReal
    let H := (c0HolderNorm σ S (laplacian u)).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hH : 0 ≤ H := ENNReal.toReal_nonneg
    have hclosure : closure S = {x : E d | 0 ≤ x i} := by
      change closure ((fun x : E d => x i) ⁻¹' Ioi (0 : ℝ)) = _
      rw [← (isOpenMap_eval i).preimage_closure_eq_closure_preimage (continuous_apply i), closure_Ioi]
      rfl
    have hmem (x : E d) (hx : 0 ≤ x i) : x ∈ closure S := by rw [hclosure]; exact hx
    have hm' (x : E d) (hx : 0 ≤ x i) : |u x| ≤ M :=
      ContinuousWithinAt.closure_le (hmem x hx) hu.continuous.continuousWithinAt.abs
        continuousWithinAt_const fun _ hy => abs_le_supNorm_toReal hm hy
    have hc : Continuous (laplacian u) := by
      unfold laplacian secondPartial
      exact continuous_finsetSum _ (fun _ _ => hu.continuous_iteratedFDeriv'.eval continuous_const)
    have hclos := c0HolderNorm_closure_le hσ.le hc.continuousOn hf
    have hfin := hclos.trans_lt hf
    have hsup (x : E d) (hx : 0 ≤ x i) : |laplacian u x| ≤ H :=
      (abs_le_supNorm_toReal_of_c0HolderNorm_lt_top hfin (hmem x hx)).trans
        (ENNReal.toReal_mono hf.ne (le_self_add.trans hclos))
    have hinc (x y : E d) (hx : 0 ≤ x i) (hy : 0 ≤ y i) :
        |laplacian u x - laplacian u y| ≤ H * radius (x - y) ^ σ :=
      (abs_sub_le_holderSeminorm_toReal hfin (hmem x hx) (hmem y hy)).trans
        (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hf.ne (le_add_self.trans hclos))
          (Real.rpow_nonneg (radius_nonneg _) _))
    obtain ⟨w, hw, hwc, htrace, hnorm⟩ := hLift i hu huc H hH
      (fun x hx => hsup x hx.ge) (fun x y hx hy => hinc x y hx.ge hy.ge)
    have h := hest i hu huc hw hwc (fun x hx => ⟨hu0 x hx, htrace x hx⟩)
      hM hH hm' hsup hinc hnorm
    change c2HolderNorm σ S u ≤ _
    simpa only [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add hM hH, M, H,
      ENNReal.ofReal_toReal hm.ne, ENNReal.ofReal_toReal hf.ne] using h
  · have htop : c0HolderNorm σ S (laplacian u) = ⊤ := le_antisymm le_top (le_of_not_gt hf)
    change c2HolderNorm σ S u ≤ ENNReal.ofReal C * (supNorm S u + c0HolderNorm σ S (laplacian u))
    rw [htop, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top

end LatticeProb.Analysis.Schauder
