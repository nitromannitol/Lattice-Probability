import LatticeProb.Analysis.Elliptic.HolderCompositionConvex
import LatticeProb.Analysis.Schauder.BilinearEntryBound
import LatticeProb.Analysis.Schauder.ContinuumC2
import LatticeProb.Analysis.Schauder.CoordinateLaplacian
import LatticeProb.Analysis.Schauder.HessianHolderEstimate

/-!
# The coordinate Schauder estimate for compact support

The whole-space Hessian estimate and the gradient bound give the coordinate
Hölder norm of a compactly supported twice differentiable function.
-/

namespace LatticeProb.Analysis.Schauder

open LatticeProb.Elliptic LatticeProb.Euclidean.Lattice Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- A compactly supported function has its entire coordinate `C^{2,σ}` norm bounded
in terms of its supremum and a Hölder bound on its Laplacian. -/
theorem exists_c2HolderNorm_le_of_compactSupport {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : (Fin d → ℝ) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ M H : ℝ, 0 ≤ M → 0 ≤ H → (∀ x, |u x| ≤ M) →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * radius (x - y) ^ σ) →
        c2HolderNorm σ univ u ≤ ENNReal.ofReal (C * (M + H)) := by
  obtain ⟨C, hC, hCest⟩ := exists_abs_sub_dirDeriv_two_le_of_holder_laplacian (d := d) σ hσ hσ'
  let P : ℝ := (2 ^ ((d : ℝ) / 2) + 1) + 32 * 2 ^ ((d : ℝ) / 2) / (σ / 2)
  let F : ℝ := 2 + (d : ℝ) ^ 2 * P
  have hP : 0 < P := by dsimp [P]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨1 + d * F + (d : ℝ) ^ 2 * P + (d : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro u hu huc M H hM hH huM hinc
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  let v := u ∘ e
  have hv : ContDiff ℝ 2 v := hu.comp e.contDiff
  have hvc : HasCompactSupport v := huc.comp_homeomorph e.toHomeomorph
  have heq : v ∘ e.symm = u := by
    funext x
    exact congrArg u (e.apply_symm_apply x)
  have hrad (x : Euc d) : radius (e x) = ‖x‖ := by
    rw [radius_norm]
    rfl
  have hxlap (x : Euc d) : laplacianSum v x = laplacian u (e x) := by
    have h := laplacian_comp_euclideanSpace_equiv_symm v (e x)
    change laplacian (v ∘ e.symm) (e x) = laplacianSum v (e.symm (e x)) at h
    simpa only [heq, e.symm_apply_apply] using h.symm
  have hvM : ∀ x, |v x| ≤ M := fun x => huM (e x)
  have hvincr (x y : Euc d) : |laplacianSum v (x - y) - laplacianSum v x| ≤ H * ‖y‖ ^ σ := by
    rw [hxlap, hxlap]
    have h := hinc (e (x - y)) (e x)
    rw [← e.map_sub, hrad, sub_sub_cancel_left, norm_neg] at h
    exact h
  have hpPoint (x : Euc d) (a b : Euc d) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      |dirDeriv a (dirDeriv b v) x| ≤ P * (M + H) := by
    refine (abs_dirDeriv_two_le_of_holder_laplacian hv hvc hσ hσ'.le hM hH hvM hvincr ha hb x).trans ?_
    dsimp [P]
    have h1 := mul_le_mul_of_nonneg_left (show M ≤ M + H by linarith)
      (by positivity : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) + 1)
    have h2 := mul_le_mul_of_nonneg_left (show H ≤ M + H by linarith)
      (by positivity : 0 ≤ 32 * (2 : ℝ) ^ ((d : ℝ) / 2) / (σ / 2))
    rw [show 32 * (2 : ℝ) ^ ((d : ℝ) / 2) * H / (σ / 2) =
      (32 * (2 : ℝ) ^ ((d : ℝ) / 2) / (σ / 2)) * H by ring]
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hentry (x : Euc d) (i j : Fin d) :
      |iteratedFDeriv ℝ 2 v x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
        P * (M + H) := by
    rw [iteratedFDeriv_two_apply_eq_dirDeriv hv]
    exact hpPoint x _ _ (by simp) (by simp)
  have hhessian (x : Euc d) :
      ‖iteratedFDeriv ℝ 2 v x‖ ≤ (d : ℝ) ^ 2 * (P * (M + H)) := by
    refine (norm_le_sum_abs_apply_single _).trans ?_
    calc
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, P * (M + H) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry x i j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hfirst (i : Fin d) (x : Fin d → ℝ) : |partialDeriv i u x| ≤ F * (M + H) := by
    have h := ((hv.differentiable (by norm_num) (e.symm x)).hasFDerivAt.comp x
      e.symm.hasFDerivAt).fderiv
    change fderiv ℝ (v ∘ e.symm) x = _ at h
    rw [heq] at h
    rw [partialDeriv, h, ContinuousLinearMap.comp_apply]
    change |fderiv ℝ v (e.symm x) (EuclideanSpace.single i 1)| ≤ _
    have hn := norm_fderiv_le_of_abs_le_of_norm_iteratedFDeriv_two_le hv hvM hhessian (e.symm x)
    calc
      _ ≤ ‖fderiv ℝ v (e.symm x)‖ := by
        simpa only [Real.norm_eq_abs, PiLp.norm_single, norm_one, abs_one, mul_one] using
          (fderiv ℝ v (e.symm x)).le_opNorm (EuclideanSpace.single i 1)
      _ ≤ 2 * M + (d : ℝ) ^ 2 * (P * (M + H)) := hn
      _ ≤ 2 * (M + H) + (d : ℝ) ^ 2 * (P * (M + H)) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) le_rfl
      _ = _ := by dsimp [F]; ring
  have hsecond (i j : Fin d) (x : Fin d → ℝ) : |secondPartial i j u x| ≤ P * (M + H) := by
    rw [← heq, secondPartial_comp_euclideanSpace_equiv_symm]
    exact hentry (e.symm x) i j
  have hsecondH (i j : Fin d) (x y : Fin d → ℝ) :
      |secondPartial i j u x - secondPartial i j u y| ≤ C * (M + H) * radius (x - y) ^ σ := by
    rw [← heq, secondPartial_comp_euclideanSpace_equiv_symm, secondPartial_comp_euclideanSpace_equiv_symm]
    rw [iteratedFDeriv_two_apply_eq_dirDeriv hv, iteratedFDeriv_two_apply_eq_dirDeriv hv]
    have hh := hCest v hv hvc M H hM hH hvM hvincr
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (by simp) (by simp) (e.symm x) (e.symm y)
    have hd : ‖e.symm (x - y)‖ = radius (x - y) := by
      rw [radius_norm]
      rfl
    simpa only [← e.symm.map_sub, hd] using hh
  refine (c2HolderNorm_le_of_bounds (fun x _ => huM x) (fun i x _ => hfirst i x)
    (fun i j x _ => hsecond i j x) (fun i j x _ y _ => hsecondH i j x y)).trans ?_
  have hMF : 0 ≤ F * (M + H) := by positivity
  have hMP : 0 ≤ P * (M + H) := by positivity
  have hMC : 0 ≤ C * (M + H) := by positivity
  have hsum : (1 + (d : ℝ) * F + (d : ℝ) ^ 2 * P + (d : ℝ) ^ 2 * C) * (M + H) =
      (M + H) + (∑ _ : Fin d, F * (M + H)) +
        (∑ _ : Fin d, ∑ _ : Fin d, P * (M + H)) +
        (∑ _ : Fin d, ∑ _ : Fin d, C * (M + H)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hMF),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => hMP), ENNReal.ofReal_sum_of_nonneg (fun _ _ => hMC),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hMP),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hMC)]
  exact add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
    le_rfl) le_rfl

end
end LatticeProb.Analysis.Schauder
