import LatticeProb.Analysis.Elliptic.Dirichlet
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Coordinate jets for a flat boundary lift

The quadratic in the normal coordinate has the prescribed unit normal
Hessian. The derivative of any coordinate Hessian entry is bounded by
the third Fréchet derivative.
-/

namespace LatticeProb.Elliptic

open Set

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- The linear map selecting the normal height and the spatial position. -/
def boundaryLiftParameter (n : Fin d) : E (d := d) →L[ℝ] ℝ × E (d := d) :=
  (ContinuousLinearMap.proj n).prod (ContinuousLinearMap.id ℝ _)

/-- The parameter map has operator norm at most one for the product norms. -/
theorem norm_boundaryLiftParameter_le (n : Fin d) : ‖boundaryLiftParameter n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x n, x)‖ ≤ 1 * ‖x‖
  rw [Prod.norm_def, one_mul]
  exact max_le (norm_le_pi_norm x n) le_rfl

/-- Pulling an iterated derivative back by a linear map of norm at most one
does not increase it on an open smooth locus. -/
theorem norm_iteratedFDeriv_comp_le_of_opNorm_le_one
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (hT : ‖T‖ ≤ 1) {k : ℕ}
    {U : Set Y} (hU : IsOpen U) {f : Y → ℝ} (hf : ContDiffOn ℝ k f U)
    {x : X} (hx : T x ∈ U) :
    ‖iteratedFDeriv ℝ k (f ∘ T) x‖ ≤ ‖iteratedFDeriv ℝ k f (T x)‖ := by
  have hopen : IsOpen (T ⁻¹' U) := hU.preimage T.continuous
  have h := T.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hopen.uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hopen hx, iteratedFDerivWithin_of_isOpen k hU hx] at h
  rw [h]
  have hb := (iteratedFDeriv ℝ k f (T x)).norm_compContinuousLinearMap_le (fun _ => T)
  refine hb.trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hT)

/-- The quadratic with unit second derivative in the normal coordinate. -/
noncomputable def normalQuadratic (n : Fin d) (x : E (d := d)) : ℝ := (x n) ^ 2 / 2

/-- The normal quadratic is smooth. -/
theorem contDiff_normalQuadratic (n : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (normalQuadratic n) := by
  unfold normalQuadratic
  fun_prop

/-- The derivative of the normal quadratic is the normal projection times height. -/
theorem fderiv_normalQuadratic_eq (n : Fin d) (x : E (d := d)) :
    fderiv ℝ (normalQuadratic n) x = x n • ContinuousLinearMap.proj n := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) n x).pow 2).const_mul (1 / 2 : ℝ)
  have he : normalQuadratic n = fun y : E (d := d) => (1 / 2 : ℝ) * (y n) ^ 2 := by
    funext y
    unfold normalQuadratic
    ring
  rw [he, h.fderiv]
  ext v
  simp only [Nat.reduceSub, pow_one, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  ring

/-- The first jet of the normal quadratic is its normal coordinate times projection. -/
theorem partialDeriv_normalQuadratic (n i : Fin d) (x : E (d := d)) :
    partialDeriv i (normalQuadratic n) x = x n * (Pi.single i 1 : E (d := d)) n := by
  rw [partialDeriv, fderiv_normalQuadratic_eq]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]

/-- The first Fréchet derivative is bounded by the absolute normal coordinate. -/
theorem norm_iteratedFDeriv_one_normalQuadratic_le (n : Fin d) (x : E (d := d)) :
    ‖iteratedFDeriv ℝ 1 (normalQuadratic n) x‖ ≤ |x n| := by
  have hproj : ‖(ContinuousLinearMap.proj n : E (d := d) →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm z n
  rw [norm_iteratedFDeriv_one, fderiv_normalQuadratic_eq, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hproj

private theorem iteratedFDeriv_two_normalQuadratic_apply (n : Fin d) (x : E (d := d))
    (m : Fin 2 → E (d := d)) :
    iteratedFDeriv ℝ 2 (normalQuadratic n) x m = m 0 n * m 1 n := by
  rw [iteratedFDeriv_two_apply, funext (fderiv_normalQuadratic_eq n)]
  let P : E (d := d) →L[ℝ] ℝ := ContinuousLinearMap.proj n
  change fderiv ℝ (fun y : E (d := d) => y n • P) x (m 0) (m 1) = _
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) n x).smul_const P).fderiv
  rw [h]
  dsimp [P]
  simp only [ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul]

/-- The Hessian of the normal quadratic is the product of two normal projections. -/
theorem secondPartial_normalQuadratic (n i j : Fin d) (x : E (d := d)) :
    secondPartial i j (normalQuadratic n) x =
      (Pi.single i 1 : E (d := d)) n * (Pi.single j 1 : E (d := d)) n := by
  simp only [secondPartial, iteratedFDeriv_two_normalQuadratic_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The second derivative of the normal quadratic has operator norm at most one. -/
theorem norm_iteratedFDeriv_two_normalQuadratic_le (n : Fin d) (x : E (d := d)) :
    ‖iteratedFDeriv ℝ 2 (normalQuadratic n) x‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro m
  rw [iteratedFDeriv_two_normalQuadratic_apply, Real.norm_eq_abs, abs_mul, one_mul, Fin.prod_univ_two]
  exact mul_le_mul
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (m 0) n)
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (m 1) n)
    (abs_nonneg _) (norm_nonneg _)

/-- The third derivative of the normal quadratic vanishes. -/
theorem iteratedFDeriv_three_normalQuadratic (n : Fin d) (x : E (d := d)) :
    iteratedFDeriv ℝ 3 (normalQuadratic n) x = 0 := by
  have hconst : iteratedFDeriv ℝ 2 (normalQuadratic n) =
      fun _ => iteratedFDeriv ℝ 2 (normalQuadratic n) 0 := by
    funext y
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_two_normalQuadratic_apply, iteratedFDeriv_two_normalQuadratic_apply]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [iteratedFDeriv_succ_apply_left (n := 2), hconst, fderiv_const_apply]
  simp

/-- A derivative of a coordinate Hessian entry is an evaluation of the
third derivative in two coordinate vectors, each of norm one. -/
theorem norm_fderiv_secondPartial_le {f : E (d := d) → ℝ} {x : E (d := d)}
    (hf : ContDiffAt ℝ 3 f x) (i j : Fin d) :
    ‖fderiv ℝ (secondPartial i j f) x‖ ≤ ‖iteratedFDeriv ℝ 3 f x‖ := by
  have hdiff := hf.differentiableAt_iteratedFDeriv (m := 2) (by norm_num)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let m : Fin 3 → E (d := d) := Fin.cons v ![Pi.single i 1, Pi.single j 1]
  have hD := hdiff.iteratedFDeriv_succ_apply_left' (m := m)
  change iteratedFDeriv ℝ 3 f x m = fderiv ℝ (secondPartial i j f) x v at hD
  rw [← hD]
  have h := (iteratedFDeriv ℝ 3 f x).le_opNorm m
  have hm : (∏ k, ‖m k‖) = ‖v‖ := by
    rw [Fin.prod_univ_succ]
    change ‖v‖ * (∏ k : Fin 2, ‖(![Pi.single i 1, Pi.single j 1] : Fin 2 → E (d := d)) k‖) = _
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single, norm_one, mul_one]
  simpa only [hm] using h

end LatticeProb.Elliptic
