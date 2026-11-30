import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# Hölder norms under linear coordinate changes

The bounds depend on the operator norm of the change of variables and apply
to unbounded domains, including a flat half-space.
-/

namespace LatticeProb.Elliptic

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal NNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

private theorem abs_bilinear_apply_le_of_entries (D : E (d := d) →L[ℝ] (E (d := d) →L[ℝ] ℝ))
    {B : ℝ} (hB : 0 ≤ B) (hD : ∀ i j, |D (Pi.single i 1) (Pi.single j 1)| ≤ B)
    (v w : E (d := d)) :
    |D v w| ≤ ((d : ℝ) ^ 2 * B) * ‖v‖ * ‖w‖ := by
  have hentry (i : Fin d) : |D (Pi.single i 1) w| ≤ (d * B) * ‖w‖ := by
    have hi := norm_linearMap_le_of_coordinate_bound (D (Pi.single i 1)) hB (hD i)
    rw [← Real.norm_eq_abs]
    exact ((D (Pi.single i 1)).le_opNorm w).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hb : 0 ≤ (d : ℝ) * B * ‖w‖ := by positivity
  have hw := norm_linearMap_le_of_coordinate_bound (D.flip w) hb (fun i => hentry i)
  calc
    |D v w| = ‖D.flip w v‖ := by rw [ContinuousLinearMap.flip_apply, Real.norm_eq_abs]
    _ ≤ (d * (d * B * ‖w‖)) * ‖v‖ :=
      ((D.flip w).le_opNorm v).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    _ = _ := by ring

/-- A uniformly bounded linear equivalence acts on the coordinate Hölder
norm with a constant depending only on dimension, exponent, and that bound. -/
theorem exists_c2HolderNorm_comp_linearEquiv_le {σ : ℝ} (hσ : 0 ≤ σ) (K : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : E (d := d) ≃L[ℝ] E (d := d)), ‖T.toContinuousLinearMap‖ ≤ (K : ℝ) →
      ∀ {S U : Set (E (d := d))}, MapsTo T S U →
      ∀ {u : E (d := d) → ℝ}, ContDiff ℝ 2 u → c2HolderNorm σ U u < ⊤ →
      c2HolderNorm σ S (u ∘ T) ≤ ENNReal.ofReal C * c2HolderNorm σ U u := by
  let P : ℝ := (d : ℝ) * K
  let Q : ℝ := (‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.toContinuousLinearMap‖ * K) ^ σ
  let C : ℝ := 1 + d * P + (d : ℝ) ^ 2 * P ^ 2 + (d : ℝ) ^ 2 * (P ^ 2 * Q)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro T hT S U hmap u hu hfinite
  let N := (c2HolderNorm σ U u).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hTlip : LipschitzWith K T := T.toContinuousLinearMap.lipschitzWith.weaken (by exact_mod_cast hT)
  have hunit (i : Fin d) : ‖T (Pi.single i 1)‖ ≤ (K : ℝ) := by
    refine (T.toContinuousLinearMap.le_opNorm (Pi.single i 1)).trans ?_
    simpa only [Pi.norm_single, norm_one, mul_one] using hT
  have hcoordinates (x : E (d := d)) (i j : Fin d) :
      secondPartial i j (u ∘ T) x =
        fderiv ℝ (fderiv ℝ u) (T x) (T (Pi.single i 1)) (T (Pi.single j 1)) := by
    have h := T.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (mem_univ (T x)) 2
    rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
    simp only [secondPartial, h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  have hgrad (i : Fin d) (x : E (d := d)) (hx : x ∈ S) :
      |partialDeriv i (u ∘ T) x| ≤ P * N := by
    have h := ((hu.differentiable (by norm_num) (T x)).hasFDerivAt.comp x T.hasFDerivAt).fderiv
    rw [partialDeriv, h, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    have hg := norm_linearMap_le_of_coordinate_bound (fderiv ℝ u (T x)) hN
      (fun j => abs_partialDeriv_le_c2HolderNorm_toReal hfinite j (hmap hx))
    exact ((fderiv ℝ u (T x)).le_opNorm _).trans (by
      calc
        _ ≤ (d * N) * (K : ℝ) := mul_le_mul hg (hunit i) (norm_nonneg _) (by positivity)
        _ = P * N := by dsimp [P]; ring)
  have hsecond (i j : Fin d) (x : E (d := d)) (hx : x ∈ S) :
      |secondPartial i j (u ∘ T) x| ≤ P ^ 2 * N := by
    rw [hcoordinates]
    refine (abs_bilinear_apply_le_of_entries _ hN (fun l k => ?_) _ _).trans ?_
    · simpa only [secondPartial, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        using abs_secondPartial_le_c2HolderNorm_toReal hfinite l k (hmap hx)
    calc
      _ ≤ ((d : ℝ) ^ 2 * N) * K * K := by gcongr; exacts [hunit i, hunit j]
      _ = _ := by dsimp [P]; ring
  have hh (i j : Fin d) (x : E (d := d)) (hx : x ∈ S) (y : E (d := d)) (hy : y ∈ S) :
      |secondPartial i j (u ∘ T) x - secondPartial i j (u ∘ T) y| ≤
        (P ^ 2 * Q * N) * radius (x - y) ^ σ := by
    let D := fderiv ℝ (fderiv ℝ u) (T x) - fderiv ℝ (fderiv ℝ u) (T y)
    rw [hcoordinates, hcoordinates]
    change |D (T (Pi.single i 1)) (T (Pi.single j 1))| ≤ _
    have hr := radius_sub_le_of_lipschitzOnWith hTlip.lipschitzOnWith hx hy
    have hr' : radius (T x - T y) ^ σ ≤ Q * radius (x - y) ^ σ := by
      refine (Real.rpow_le_rpow (radius_nonneg _) hr hσ).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (radius_nonneg _)]
    have hentry (l k : Fin d) : |D (Pi.single l 1) (Pi.single k 1)| ≤
        Q * N * radius (x - y) ^ σ := by
      have h := abs_sub_secondPartial_le_c2HolderNorm_toReal hfinite l k (hmap hx) (hmap hy)
      simp only [secondPartial, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      calc
        _ ≤ N * radius (T x - T y) ^ σ := h
        _ ≤ _ := by rw [mul_comm Q N, mul_assoc]; gcongr
    have hB : 0 ≤ Q * N * radius (x - y) ^ σ :=
      mul_nonneg (mul_nonneg hQ hN) (Real.rpow_nonneg (radius_nonneg _) _)
    refine (abs_bilinear_apply_le_of_entries D hB hentry _ _).trans ?_
    calc
      _ ≤ ((d : ℝ) ^ 2 * (Q * N * radius (x - y) ^ σ)) * K * K := by
        have hC := mul_nonneg (sq_nonneg (d : ℝ)) hB
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hunit i) hC) (hunit j)
          (norm_nonneg _) (mul_nonneg hC K.coe_nonneg)
      _ = _ := by dsimp [P]; ring
  have hs : supNorm U u ≤ c2HolderNorm σ U u := supNorm_le_c2HolderNorm
  have hv (x : E (d := d)) (hx : x ∈ S) : |(u ∘ T) x| ≤ N :=
    (abs_le_supNorm_toReal (hs.trans_lt hfinite) (hmap hx)).trans
      (ENNReal.toReal_mono hfinite.ne hs)
  have hb := c2HolderNorm_le_of_bounds hv hgrad hsecond hh
  have hsum : C * N = N + (∑ _ : Fin d, P * N) +
      (∑ _ : Fin d, ∑ _ : Fin d, P ^ 2 * N) +
      (∑ _ : Fin d, ∑ _ : Fin d, P ^ 2 * Q * N) := by
    simp only [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htotal : c2HolderNorm σ S (u ∘ T) ≤ ENNReal.ofReal (C * N) := by
    rw [hsum, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hN (by positivity)]
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (by positivity : 0 ≤ P * N)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => (by positivity : 0 ≤ P ^ 2 * N)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => (by positivity : 0 ≤ P ^ 2 * Q * N)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => (by positivity : 0 ≤ P ^ 2 * N)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => (by positivity : 0 ≤ P ^ 2 * Q * N))]
      using hb
  simpa only [ENNReal.ofReal_mul (show 0 ≤ C by dsimp [C]; positivity), N,
    ENNReal.ofReal_toReal hfinite.ne] using htotal

end LatticeProb.Elliptic
