import LatticeProb.Analysis.Elliptic.ClassicalDirichletAlgebra
import LatticeProb.Analysis.Elliptic.HolderCoefficientProduct
import LatticeProb.Analysis.Elliptic.HolderDataBounds
import LatticeProb.Analysis.Schauder.CompatibleHalfSpaceSchauder

/-!
# Removing the forcing trace in the half-space estimate

Subtracting a lift with zero boundary value and the prescribed Laplacian
trace reduces the half-space estimate to compatible odd reflection.
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
  LatticeProb.Elliptic.HolderExtension.PatchAssembly LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}

private theorem c0HolderNorm_laplacian_le {σ : ℝ} (S : Set (E d)) (u : E d → ℝ) :
    c0HolderNorm σ S (laplacian u) ≤ c2HolderNorm σ S u := by
  have heq : laplacian u = ∑ i, secondPartial i i u := by
    funext x
    simp only [laplacian, Finset.sum_apply]
  rw [heq]
  refine (c0HolderNorm_finsetSum_le Finset.univ _).trans ?_
  calc
    (∑ i, c0HolderNorm σ S (secondPartial i i u)) ≤
      ∑ i, ∑ j, c0HolderNorm σ S (secondPartial i j u) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.single_le_sum (f := fun j => c0HolderNorm σ S (secondPartial i j u))
          (fun _ _ => zero_le) (Finset.mem_univ i)
    _ ≤ c2HolderNorm σ S u := by
      simp only [c0HolderNorm, Finset.sum_add_distrib, c2HolderNorm]
      rw [add_assoc (supNorm S u + ∑ i, supNorm S (partialDeriv i u))]
      exact le_add_self

private theorem continuous_laplacian {u : E d → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (laplacian u) := by
  unfold laplacian secondPartial
  exact continuous_finsetSum _ (fun i _ => hu.continuous_iteratedFDeriv'.eval continuous_const)

/-- A quantitatively bounded lift of the Laplacian trace extends the compatible
half-space estimate to the given function. -/
theorem exists_c2HolderNorm_halfSpace_le_of_trace_lift {σ L : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) {u w : E d → ℝ},
      ContDiff ℝ 2 u → HasCompactSupport u → ContDiff ℝ 2 w → HasCompactSupport w →
      (∀ x, x i = 0 → u x = 0 ∧ w x = 0 ∧ laplacian w x = laplacian u x) →
      ∀ {M H : ℝ}, 0 ≤ M → 0 ≤ H → (∀ x, 0 ≤ x i → |u x| ≤ M) →
      (∀ x, 0 ≤ x i → |laplacian u x| ≤ H) →
      (∀ x y, 0 ≤ x i → 0 ≤ y i → |laplacian u x - laplacian u y| ≤ H * radius (x - y) ^ σ) →
      c2HolderNorm σ (halfSpace i) w ≤ ENNReal.ofReal (L * H) →
      c2HolderNorm σ (halfSpace i) u ≤ ENNReal.ofReal (C * (M + H)) := by
  obtain ⟨K, hK, hmodel⟩ := exists_c2HolderNorm_halfSpace_le_of_zero_trace (d := d) hσ hσ'
  refine ⟨K * (1 + 2 * L) + L, by positivity, ?_⟩
  intro i u w hu huc hw hwc htrace M H hM hH huM huH huinc hwN
  let S := halfSpace i
  have hclosure : closure S = {x : E d | 0 ≤ x i} := by
    change closure ((fun x : E d => x i) ⁻¹' Ioi (0 : ℝ)) = _
    rw [← (isOpenMap_eval i).preimage_closure_eq_closure_preimage (continuous_apply i), closure_Ioi]
    rfl
  have hwM : supNorm (closure S) w ≤ ENNReal.ofReal (L * H) := by
    have hsup : supNorm S w ≤ ENNReal.ofReal (L * H) := supNorm_le_c2HolderNorm.trans hwN
    have hbound (x : E d) (hx : x ∈ S) : |w x| ≤ L * H := by
      have h := abs_le_supNorm_toReal (hsup.trans_lt ENNReal.ofReal_lt_top) hx
      exact h.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hL hH)))
    apply supNorm_le_of_abs_bound
    intro x hx
    exact ContinuousWithinAt.closure_le hx hw.continuous.continuousWithinAt.abs
      continuousWithinAt_const hbound
  have hwΔ : c0HolderNorm σ (closure S) (laplacian w) ≤ ENNReal.ofReal (L * H) := by
    have h := (c0HolderNorm_laplacian_le S w).trans hwN
    exact (c0HolderNorm_closure_le hσ.le (continuous_laplacian hw).continuousOn
      (h.trans_lt ENNReal.ofReal_lt_top)).trans h
  have hwval {x : E d} (hx : x ∈ closure S) : |w x| ≤ L * H :=
    (abs_le_supNorm_toReal (hwM.trans_lt ENNReal.ofReal_lt_top) hx).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hwM).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hL hH)))
  have hwforcing {x : E d} (hx : x ∈ closure S) : |laplacian w x| ≤ L * H := by
    have hsup := le_self_add.trans hwΔ
    exact (abs_le_supNorm_toReal (hsup.trans_lt ENNReal.ofReal_lt_top) hx).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hL hH)))
  have hwinc {x y : E d} (hx : x ∈ closure S) (hy : y ∈ closure S) :
      |laplacian w x - laplacian w y| ≤ (L * H) * radius (x - y) ^ σ := by
    have h := abs_sub_le_holderSeminorm_toReal (hwΔ.trans_lt ENNReal.ofReal_lt_top) hx hy
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (radius_nonneg _) _))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_add_self.trans hwΔ)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hL hH))
  let v := u - w
  have hv : ContDiff ℝ 2 v := hu.sub hw
  have hvc : HasCompactSupport v := huc.sub hwc
  have hvΔ (x : E d) : laplacian v x = laplacian u x - laplacian w x :=
    laplacian_sub hu.contDiffAt hw.contDiffAt
  have hc (x : E d) (hx : 0 ≤ x i) : x ∈ closure S := by rw [hclosure]; exact hx
  have hvest := hmodel i v hv hvc
    (fun x hx => by have h := htrace x hx; simp [v, h.1, h.2.1])
    (fun x hx => by rw [hvΔ, (htrace x hx).2.2, sub_self])
    (M + L * H) (H + L * H) (by positivity) (by positivity)
    (fun x hx => (abs_sub _ _).trans (add_le_add (huM x hx) (hwval (hc x hx))))
    (fun x hx => by rw [hvΔ]; exact (abs_sub _ _).trans (add_le_add (huH x hx) (hwforcing (hc x hx))))
    (by
      intro x y hx hy
      rw [hvΔ, hvΔ, show laplacian u x - laplacian w x - (laplacian u y - laplacian w y) =
        (laplacian u x - laplacian u y) - (laplacian w x - laplacian w y) by ring, add_mul]
      exact (abs_sub _ _).trans (add_le_add (huinc x y hx hy) (hwinc (hc x hx) (hc y hy))))
  have heq : u = v + w := by
    funext x
    change u x = u x - w x + w x
    ring
  calc
    c2HolderNorm σ S u ≤ c2HolderNorm σ S v + c2HolderNorm σ S w := by
      conv_lhs => rw [heq]
      exact c2HolderNorm_add_le σ S hv hw
    _ ≤ ENNReal.ofReal (K * (M + L * H + (H + L * H))) + ENNReal.ofReal (L * H) :=
      add_le_add hvest hwN
    _ ≤ ENNReal.ofReal ((K * (1 + 2 * L) + L) * (M + H)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg hL hM, mul_nonneg hK.le (mul_nonneg hL hM)]

end LatticeProb.Analysis.Schauder
