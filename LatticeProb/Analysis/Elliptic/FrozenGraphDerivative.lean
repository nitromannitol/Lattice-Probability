import LatticeProb.Analysis.Elliptic.FlattenedEllipticity

/-!
# The frozen derivative of a graph shear

At a fixed point the derivative is a linear graph shear. Its inverse and
its operator norm are controlled by the coordinate gradient bound.
-/

namespace LatticeProb.Elliptic

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- The derivative of a graph shear at a fixed point gives an invertible
principal factor with quantitative bounds in both directions. -/
theorem exists_frozenGraphDerivative (i : Fin d) (ε : ℝ) (hε : ε ^ 2 = 1)
    {g : E (d := d) → ℝ} {x : E (d := d)} (hg : DifferentiableAt ℝ g x)
    (hind : ∀ t, g (Function.update x i t) = g x) {G : ℝ} (hG : 0 ≤ G)
    (hbound : ∀ j, |partialDeriv j g x| ≤ G) :
    ∃ B : E (d := d) ≃L[ℝ] E (d := d),
      (∀ j k, B (Pi.single k 1) j = graphDerivative i ε g x j k) ∧
      ‖B.toContinuousLinearMap‖ ≤ 1 + d * G ∧
      ‖B.symm.toContinuousLinearMap‖ ≤ 1 + d * G := by
  let a := fderiv ℝ g x
  have ha : ‖a‖ ≤ d * G := norm_linearMap_le_of_coordinate_bound a hG hbound
  have hai : a (Pi.single i 1) = 0 := partialDeriv_eq_zero_of_update_eq i hg hind
  have hupdate (y : E (d := d)) (t : ℝ) : a (Function.update y i t) = a y := by
    have heq : Function.update y i t = y + (t - y i) • Pi.single i (1 : ℝ) := by
      ext j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one]
        ring
      · simp [hji]
    rw [heq, map_add, map_smul, hai, smul_zero, add_zero]
  have habs : |ε| = 1 := by
    have hsq : |ε| ^ 2 = 1 := (sq_abs ε).trans hε
    nlinarith [abs_nonneg ε]
  let B : E (d := d) ≃L[ℝ] E (d := d) :=
    { toFun := flattenGraph i ε a
      invFun := unflattenGraph i ε a
      left_inv := unflattenGraph_flattenGraph i ε a hε hupdate
      right_inv := flattenGraph_unflattenGraph i ε a hε hupdate
      map_add' := by
        intro y z
        ext j
        by_cases hji : j = i
        · subst j
          simp only [flattenGraph, Function.update_self, map_add, Pi.add_apply]
          ring
        · simp [flattenGraph, Function.update_of_ne hji]
      map_smul' := by
        intro c y
        ext j
        by_cases hji : j = i
        · subst j
          simp only [flattenGraph, Function.update_self, map_smul, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          ring
        · simp [flattenGraph, Function.update_of_ne hji]
      continuous_toFun := continuous_iff_continuousAt.mpr fun _ =>
        (contDiffAt_flattenGraph i ε a.contDiff.contDiffAt).continuousAt
      continuous_invFun := continuous_iff_continuousAt.mpr fun _ =>
        (contDiffAt_unflattenGraph i ε a.contDiff.contDiffAt).continuousAt }
  have hpoint (y : E (d := d)) : |a y| ≤ (d * G) * ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (a.le_opNorm y).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hbase (y : E (d := d)) (j : Fin d) : |y j| ≤ (1 + d * G) * ‖y‖ := by
    have hj := norm_le_pi_norm y j
    rw [Real.norm_eq_abs] at hj
    exact hj.trans (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hG)))
  have hK : 0 ≤ (1 + d * G : ℝ) := by positivity
  refine ⟨B, ?_, ContinuousLinearMap.opNorm_le_bound _ hK ?_,
    ContinuousLinearMap.opNorm_le_bound _ hK ?_⟩
  · intro j k
    change flattenGraph i ε a (Pi.single k 1) j = _
    by_cases hji : j = i
    · subst j
      simp only [flattenGraph, Function.update_self, graphDerivative,
        Pi.single_apply, eq_comm (a := i) (b := k), a, partialDeriv, ite_true]
    · simp only [flattenGraph, graphDerivative, Function.update_of_ne hji,
        ite_eq_right hji, Pi.single_apply]
  · intro y
    change ‖flattenGraph i ε a y‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))).2
    intro j
    rw [Real.norm_eq_abs]
    by_cases hji : j = i
    · subst j
      rw [flattenGraph, Function.update_self, abs_mul, habs, one_mul]
      calc
        _ ≤ |y i| + |a y| := abs_sub _ _
        _ ≤ ‖y‖ + (d * G) * ‖y‖ :=
          add_le_add (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) (hpoint y)
        _ = _ := by ring
    · simpa only [flattenGraph, Function.update_of_ne hji] using hbase y j
  · intro y
    change ‖unflattenGraph i ε a y‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))).2
    intro j
    rw [Real.norm_eq_abs]
    by_cases hji : j = i
    · subst j
      rw [unflattenGraph, Function.update_self]
      calc
        _ ≤ |a y| + |ε * y i| := abs_add_le _ _
        _ ≤ (d * G) * ‖y‖ + ‖y‖ := by
          rw [abs_mul, habs, one_mul]
          exact add_le_add (hpoint y) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i)
        _ = _ := by ring
    · simpa only [unflattenGraph, Function.update_of_ne hji] using hbase y j

end LatticeProb.Elliptic
