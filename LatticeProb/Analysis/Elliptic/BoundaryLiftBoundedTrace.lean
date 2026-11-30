import LatticeProb.Analysis.Elliptic.BoundaryLiftExtension
import LatticeProb.Analysis.Elliptic.BoundaryLiftLocalization
import LatticeProb.Analysis.Elliptic.BoundaryLiftPhysicalJets

/-!
# Compact lifts of bounded Hölder boundary traces

The raw lift has quadratic vanishing at the boundary. A fixed height
cutoff preserves its normal Hessian trace and gives uniformly bounded jets
and compact support.
-/

namespace LatticeProb.Elliptic

open Set MeasureTheory HolderExtension LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

private theorem abs_partialDeriv_le_jet (u : E (d := d) → ℝ) (i : Fin d) (x : E (d := d)) :
    |partialDeriv i u x| ≤ ‖iteratedFDeriv ℝ 1 u x‖ := by
  rw [norm_iteratedFDeriv_one]
  simpa only [partialDeriv, Real.norm_eq_abs, Pi.norm_single, abs_one, mul_one] using
    (fderiv ℝ u x).le_opNorm (Pi.single i (1 : ℝ))

private theorem abs_secondPartial_le_jet (u : E (d := d) → ℝ) (i j : Fin d) (x : E (d := d)) :
    |secondPartial i j u x| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  simpa only [secondPartial, Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.norm_single, abs_one, mul_one] using
    (iteratedFDeriv ℝ 2 u x).le_opNorm ![Pi.single i (1 : ℝ), Pi.single j (1 : ℝ)]

/-- A compact lift whose half-space norm is bounded by the size and Hölder
seminorm of the boundary trace of the forcing. -/
theorem exists_boundaryLift_of_bounded_laplacian_trace {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (i : Fin d) {u : E (d := d) → ℝ},
      ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H : ℝ, 0 ≤ H → (∀ x, x i = 0 → |laplacian u x| ≤ H) →
      (∀ x y, x i = 0 → y i = 0 → |laplacian u x - laplacian u y| ≤ H * radius (x - y) ^ σ) →
      ∃ w : E (d := d) → ℝ, ContDiff ℝ 2 w ∧ HasCompactSupport w ∧
        (∀ x, x i = 0 → w x = 0 ∧ laplacian w x = laplacian u x) ∧
        c2HolderNorm σ (halfSpace i) w ≤ ENNReal.ofReal (L * H) := by
  classical
  obtain ⟨η, hη, hηs, hηm⟩ := exists_boundaryLift_profile (volume : Measure (E (d := d)))
  obtain ⟨χ, hχ, hχ1, hχ0, _, A, hA, hχA⟩ := exists_boundaryLift_height_cutoff
  choose C hC hjets using fun i : Fin d =>
    exists_boundaryLift_physical_jets i hσ hσ' hη hηs hηm
  let P := ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap‖
  let Q := max 1 (P ^ σ)
  let D := 1 + ∑ i, C i
  let K := 2 + 64 * A
  let J : ℝ := 1 + d + (d : ℝ) ^ 2 + (d : ℝ) ^ 2 * (2 * 2 ^ σ + 1)
  have hQ : 1 ≤ Q := le_max_left _ _
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hC i).le)
  have hK : 2 ≤ K := by dsimp [K]; linarith
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨J * (K * (D * Q)), by positivity, ?_⟩
  intro n u hu huc H hH huM huH
  obtain ⟨g, R, hR, hg, hge, hgM, hgH, hgs⟩ :=
    exists_laplacian_trace_datum n hσ.le hH hu huc huM huH
  let H' := Q * H
  let B := D * H'
  let F : E (d := d) → ℝ := fun x => ∫ z, boundaryLiftKernel η (x n, x - z) * g z
  let W : E (d := d) → ℝ := fun x => χ (x n) * F x
  have hH' : 0 ≤ H' := mul_nonneg (by linarith) hH
  have hB : 0 ≤ B := mul_nonneg (by linarith) hH'
  have hKB : 0 ≤ K * B := mul_nonneg (by linarith) hB
  have hgM' (x : E (d := d)) : |g x| ≤ H' := (hgM x).trans
    (by dsimp [H']; simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ hH)
  have hgH' (x y : E (d := d)) : |g x - g y| ≤ H' * ‖x - y‖ ^ σ := by
    refine (hgH x y).trans ?_
    calc
      _ ≤ H * (P * ‖x - y‖) ^ σ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (radius_nonneg _) (radius_le_pi_norm _) hσ.le) hH
      _ = (P ^ σ * H) * ‖x - y‖ ^ σ := by
        rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hH) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hF, hFjets⟩ := hjets n hg hH' hgM' hgH'
  have hCB : C n * H' ≤ B := mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ n)).trans
      (le_add_of_nonneg_left zero_le_one)) hH'
  have hgB (x : E (d := d)) : |g x| ≤ B := (hgM' x).trans
    (by dsimp [B]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hH')
  have hBW : B ≤ K * B := by nlinarith [mul_nonneg (show 0 ≤ K - 2 by linarith) hB]
  have hHH (x y : E (d := d)) : |g x - g y| ≤ K * B * ‖x - y‖ ^ σ := by
    refine (hgH' x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    have hHB : H' ≤ B := by
      dsimp [B]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hH'
    exact hHB.trans hBW
  have hopen : IsOpen (halfSpace n) := isOpen_lt continuous_const (continuous_apply n)
  have hW : ContDiffOn ℝ 3 W (halfSpace n) :=
    contDiffOn_height_cutoff_mul n (hχ.of_le (by simp)) hF
  have hWjets (x : E (d := d)) (hx : x ∈ halfSpace n) :
      (|W x| ≤ K * B ∧ |W x| ≤ K * B * (x n) ^ 2) ∧
      ‖iteratedFDeriv ℝ 1 W x‖ ≤ K * B ∧
      ‖iteratedFDeriv ℝ 2 W x‖ ≤ K * B ∧
      (∀ i j, |secondPartial i j W x - (if i = n ∧ j = n then g x else 0)| ≤
        K * B * (x n) ^ σ) ∧
      ‖iteratedFDeriv ℝ 3 W x‖ ≤ K * B * (x n) ^ (σ - 1) := by
    have hs : 0 < x n := hx
    have hBσ : 0 ≤ (x n) ^ σ := Real.rpow_nonneg hs.le _
    have hBσ₁ : 0 ≤ (x n) ^ (σ - 1) := Real.rpow_nonneg hs.le _
    by_cases hlow : x n < 1
    · have hnear : |x n| < (3 / 2 : ℝ) := by rw [abs_of_pos hs]; linarith
      have hWx : W x = F x := by simp only [W, hχ1 _ hnear, one_mul]
      have hjet (k : ℕ) : iteratedFDeriv ℝ k W x = iteratedFDeriv ℝ k F x :=
        iteratedFDeriv_height_cutoff_mul_eq_self n hχ1 F k hnear
      obtain ⟨h0, h1, h2, htrace, h3⟩ := hFjets x hx (by linarith)
      have hs2 : (x n) ^ 2 ≤ 1 := by nlinarith
      have he₂ (i j : Fin d) : secondPartial i j W x = secondPartial i j F x :=
        congrArg (fun A => A ![Pi.single i 1, Pi.single j 1]) (hjet 2)
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [hWx]
        exact h0.trans ((mul_le_mul hCB hs2 (sq_nonneg _) hB).trans (by simpa using hBW))
      · rw [hWx]
        exact h0.trans (mul_le_mul_of_nonneg_right (hCB.trans hBW) (sq_nonneg _))
      · rw [hjet 1]
        exact h1.trans ((mul_le_mul hCB hlow.le hs.le hB).trans (by simpa using hBW))
      · rw [hjet 2]
        exact h2.trans (hCB.trans hBW)
      · intro i j
        rw [he₂ i j]
        exact (htrace i j).trans (mul_le_mul_of_nonneg_right (hCB.trans hBW) hBσ)
      · rw [hjet 3]
        exact h3.trans (mul_le_mul_of_nonneg_right (hCB.trans hBW) hBσ₁)
    · have h₁ : 1 ≤ x n := le_of_not_gt hlow
      have hsσ : 1 ≤ (x n) ^ σ := Real.one_le_rpow h₁ hσ.le
      have hxσ : B ≤ K * B * (x n) ^ σ := hBW.trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsσ (mul_nonneg (by linarith) hB))
      by_cases hhigh : x n ≤ 2
      · obtain ⟨h0, h1, h2, _, h3⟩ := hFjets x hx hhigh
        have hj (k : ℕ) (hk : k ≤ 3) : ‖iteratedFDeriv ℝ k W x‖ ≤ 32 * A * B :=
          norm_iteratedFDeriv_height_cutoff_mul_le_on_slab n hχ hF hA hB hσ' hχA h₁ hhigh
            (h0.trans (mul_le_mul_of_nonneg_right hCB (sq_nonneg _)))
            (by simpa only [norm_iteratedFDeriv_one] using h1.trans (mul_le_mul_of_nonneg_right hCB hs.le))
            (h2.trans hCB) (h3.trans (mul_le_mul_of_nonneg_right hCB hBσ₁)) hk
        have hL : 32 * A * B ≤ K * B := by dsimp [K]; nlinarith [mul_nonneg hA hB]
        have h0' : |W x| ≤ K * B := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hj 0 (by decide)).trans hL
        refine ⟨⟨h0', h0'.trans ?_⟩, (hj 1 (by decide)).trans hL, (hj 2 (by decide)).trans hL, ?_, ?_⟩
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (show 1 ≤ (x n) ^ 2 by nlinarith) (mul_nonneg (by linarith) hB)
        · intro i j
          have hg' : |if i = n ∧ j = n then g x else 0| ≤ B := by
            split_ifs
            · exact hgB x
            · simpa only [abs_zero] using hB
          calc
            _ ≤ |secondPartial i j W x| + |if i = n ∧ j = n then g x else 0| := abs_sub _ _
            _ ≤ 32 * A * B + B := add_le_add ((abs_secondPartial_le_jet W i j x).trans (hj 2 (by decide))) hg'
            _ ≤ K * B := by dsimp [K]; nlinarith [mul_nonneg hA hB]
            _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsσ hKB
        · have hr : (1 / 2 : ℝ) ≤ (x n) ^ (σ - 1) := by
            calc
              _ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num [Real.rpow_neg_one]
              _ ≤ (x n) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos hs hhigh (by norm_num)
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
          refine (hj 3 (by decide)).trans ?_
          calc
            _ = (64 * A * B) * (1 / 2) := by ring
            _ ≤ (K * B) * (x n) ^ (σ - 1) := mul_le_mul
              (by dsimp [K]; nlinarith) hr (by norm_num) (mul_nonneg (by linarith) hB)
      · have hhi : 2 < x n := lt_of_not_ge hhigh
        have hWx : W x = 0 := by simp only [W, hχ0 _ hhi.le, zero_mul]
        have hz (k : ℕ) : iteratedFDeriv ℝ k W x = 0 :=
          iteratedFDeriv_height_cutoff_mul_eq_zero n hχ0 F k hhi
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · rw [hWx, abs_zero]
          exact hKB
        · rw [hWx, abs_zero]
          positivity
        · rw [hz 1, norm_zero]
          exact hKB
        · rw [hz 2, norm_zero]
          exact hKB
        · intro i j
          unfold secondPartial
          rw [hz 2, zero_apply, zero_sub, abs_neg]
          split_ifs
          · exact (hgB x).trans hxσ
          · rw [abs_zero]; positivity
        · rw [hz 3, norm_zero]
          positivity
  obtain ⟨w, hw, hwc, hwtr, hwN⟩ := exists_boundaryLift_of_halfSpace_jets n hσ hσ'
    hKB (show 0 < R + 4 by linarith) hW hg
    (fun x _ y _ => hHH x y)
    (fun x hx => (hWjets x hx).1.1)
    (fun i x hx => (abs_partialDeriv_le_jet W i x).trans (hWjets x hx).2.1)
    (fun i j x hx => (abs_secondPartial_le_jet W i j x).trans (hWjets x hx).2.2.1)
    (fun i j x hx => (hWjets x hx).2.2.2.1 i j)
    (fun i j x hx => (norm_fderiv_secondPartial_le (hW.contDiffAt (hopen.mem_nhds hx)) i j).trans
      (hWjets x hx).2.2.2.2)
    (fun x hx => (hWjets x hx).1.2)
    (fun x hx hxR => cutoff_boundaryLiftKernel_eq_zero_of_norm n hηs hgs hχ0 hx hxR)
  refine ⟨w, hw, hwc, ?_, ?_⟩
  · intro x hx
    have hv : Function.update x n 0 = x := by rw [← hx, Function.update_eq_self]
    simpa only [hge x, hv] using hwtr x hx
  · refine hwN.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp [J, B, H']
    ring

end LatticeProb.Elliptic
