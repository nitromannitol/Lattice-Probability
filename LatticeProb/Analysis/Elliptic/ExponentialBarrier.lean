import LatticeProb.Analysis.Elliptic.VariableCoefficientComparison

/-!
# Directional exponential barriers

A positive directional coefficient and a bounded drift give a strict barrier
for the factorized elliptic operator and hence a weak maximum principle.
-/

namespace LatticeProb.Elliptic

open Set
open scoped BigOperators

noncomputable section

private theorem fderiv_exp_coordinate {d : ℕ} (i : Fin d) (κ R : ℝ)
    (x : Fin d → ℝ) :
    fderiv ℝ (fun y : Fin d → ℝ => Real.exp (κ * y i) - Real.exp (κ * R)) x =
      (κ * Real.exp (κ * x i)) • ContinuousLinearMap.proj i := by
  rw [fderiv_sub_const]
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul κ).exp
  convert h.fderiv using 1
  ext v
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
  ring

private theorem second_exp_coordinate {d : ℕ} (i : Fin d) (κ R : ℝ)
    (x v : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 (fun y : Fin d → ℝ => Real.exp (κ * y i) - Real.exp (κ * R)) x
      ![v, v] = κ ^ 2 * Real.exp (κ * x i) * (v i) ^ 2 := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  let f : (Fin d → ℝ) → ℝ := fun y => Real.exp (κ * y i) - Real.exp (κ * R)
  have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  change (fderiv ℝ (fderiv ℝ f) x v) v = _
  have heval : (fun y => fderiv ℝ f y v) =
      fun y => (κ * Real.exp (κ * y i)) * v i := by
    funext y
    simp only [f, fderiv_exp_coordinate, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
  have hclm : fderiv ℝ (fun y => fderiv ℝ f y v) x v =
      (fderiv ℝ (fderiv ℝ f) x v) v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [← hclm, heval]
  have he : DifferentiableAt ℝ (fun y : Fin d → ℝ => Real.exp (κ * y i)) x := by
    fun_prop
  rw [fderiv_mul_const (he.const_mul κ), fderiv_const_mul he,
    fderiv_exp (by fun_prop), fderiv_const_mul (by fun_prop),
    (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
  ring

/-- A directional ellipticity bound produces a nonpositive strict exponential barrier. -/
theorem exists_exponential_barrier {d : ℕ} {ι : Type*} [Fintype ι]
    {U : Set (Fin d → ℝ)} (hcompact : IsCompact (closure U))
    (i : Fin d) {V : (Fin d → ℝ) → ι → (Fin d → ℝ)}
    {b : (Fin d → ℝ) → (Fin d → ℝ)} {μ : (Fin d → ℝ) → ℝ}
    {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hA : ∀ x ∈ U, lam ≤ ∑ k, (V x k i) ^ 2)
    (hb : ∀ x ∈ U, |b x i| ≤ M) (hμ : ∀ x ∈ U, 0 ≤ μ x) :
    ∃ w : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 w ∧
      (∀ x ∈ closure U, w x ≤ 0) ∧
      ∀ x ∈ U, 0 < linearEllipticOperator V b μ w x := by
  classical
  obtain ⟨R, hR⟩ := hcompact.bddAbove_image (continuous_apply i).continuousOn
  let κ : ℝ := 1 + M / lam
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκlam : κ * lam - M = lam := by
    dsimp [κ]
    field_simp
    ring
  let w : (Fin d → ℝ) → ℝ := fun x => Real.exp (κ * x i) - Real.exp (κ * R)
  have hw : ContDiff ℝ 2 w := by dsimp [w]; fun_prop
  have hw0 (x : Fin d → ℝ) (hx : x ∈ closure U) : w x ≤ 0 := by
    have hxi : x i ≤ R := hR ⟨x, hx, rfl⟩
    dsimp [w]
    exact sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxi hκ.le))
  refine ⟨w, hw, hw0, ?_⟩
  intro x hx
  have hs : lam ≤ ∑ k, (V x k i) ^ 2 := hA x hx
  have hdrift : -M ≤ b x i := (abs_le.mp (hb x hx)).1
  have hcoefficient : 0 < κ * (∑ k, (V x k i) ^ 2) + b x i := by
    have hh := mul_le_mul_of_nonneg_left hs hκ.le
    linarith
  have hpositive : 0 < (κ * Real.exp (κ * x i)) *
      (κ * (∑ k, (V x k i) ^ 2) + b x i) :=
    mul_pos (mul_pos hκ (Real.exp_pos _)) hcoefficient
  have hmass : 0 ≤ -(μ x * w x) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hμ x hx) (hw0 x (subset_closure hx)))
  unfold linearEllipticOperator
  change 0 < (∑ k, iteratedFDeriv ℝ 2
    (fun y : Fin d → ℝ => Real.exp (κ * y i) - Real.exp (κ * R)) x ![V x k, V x k]) +
      fderiv ℝ (fun y : Fin d → ℝ => Real.exp (κ * y i) - Real.exp (κ * R)) x (b x) - μ x * w x
  simp only [second_exp_coordinate, fderiv_exp_coordinate, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, ← Finset.mul_sum]
  nlinarith

/-- Directional ellipticity and drift bounds give a single bounded barrier
whose image is at least one for every operator satisfying the bounds. -/
theorem exists_exponential_barrier_uniform {d : ℕ} {ι : Type*} [Fintype ι]
    {U : Set (Fin d → ℝ)} (i : Fin d)
    {R lam B : ℝ} (_hR : 0 ≤ R) (hlam : 0 < lam) (hB : 0 ≤ B)
    (hcoord : ∀ x ∈ closure U, |x i| ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ w : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 w ∧
      (∀ x ∈ closure U, -C ≤ w x ∧ w x ≤ 0) ∧
      ∀ {V : (Fin d → ℝ) → ι → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
        {μ : (Fin d → ℝ) → ℝ},
        (∀ x ∈ U, lam ≤ ∑ k, (V x k i) ^ 2) →
        (∀ x ∈ U, |b x i| ≤ B) → (∀ x ∈ U, 0 ≤ μ x) →
        ∀ x ∈ U, 1 ≤ linearEllipticOperator V b μ w x := by
  let κ := 1 + B / lam
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκlam : κ * lam - B = lam := by
    dsimp [κ]
    field_simp
    ring
  let L := κ * Real.exp (κ * (-R)) * lam
  have hL : 0 < L := by dsimp [L]; positivity
  let w₀ : (Fin d → ℝ) → ℝ := fun x => Real.exp (κ * x i) - Real.exp (κ * R)
  let w := L⁻¹ • w₀
  let C := L⁻¹ * Real.exp (κ * R)
  have hw₀ : ContDiff ℝ 2 w₀ := by dsimp [w₀]; fun_prop
  have hw : ContDiff ℝ 2 w := by
    change ContDiff ℝ 2 (fun x => L⁻¹ • w₀ x)
    exact hw₀.const_smul (L⁻¹ : ℝ)
  have hw₀s (x : Fin d → ℝ) (hx : x ∈ closure U) :
      -Real.exp (κ * R) ≤ w₀ x ∧ w₀ x ≤ 0 := by
    refine ⟨by dsimp [w₀]; linarith [Real.exp_pos (κ * x i)], ?_⟩
    exact sub_nonpos.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mp (hcoord x hx)).2 hκ.le))
  refine ⟨C, by positivity, w, hw, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_left (hw₀s x hx).1 (inv_nonneg.mpr hL.le)
      simpa only [w, C, Pi.smul_apply, smul_eq_mul, mul_neg] using h
    · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hL.le) (hw₀s x hx).2
  · intro V b μ hA hb hμ x hx
    have hprincipal : lam ≤ κ * (∑ k, (V x k i) ^ 2) + b x i := by
      have h1 := mul_le_mul_of_nonneg_left (hA x hx) hκ.le
      have h2 := (abs_le.mp (hb x hx)).1
      linarith
    have hExp : Real.exp (κ * (-R)) ≤ Real.exp (κ * x i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mp (hcoord x (subset_closure hx))).1 hκ.le)
    have hmass : 0 ≤ -(μ x * w₀ x) := neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (hμ x hx) (hw₀s x (subset_closure hx)).2)
    have hOp : L ≤ linearEllipticOperator V b μ w₀ x := by
      have hp : L ≤ κ * Real.exp (κ * x i) * (κ * (∑ k, (V x k i) ^ 2) + b x i) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hExp hκ.le) hprincipal hlam.le (by positivity)
      unfold linearEllipticOperator
      simp only [w₀, second_exp_coordinate, fderiv_exp_coordinate, smul_apply, smul_eq_mul,
        ContinuousLinearMap.proj_apply, ← Finset.mul_sum]
      change L ≤ κ ^ 2 * Real.exp (κ * x i) * (∑ k, (V x k i) ^ 2) +
        (κ * Real.exp (κ * x i)) * b x i - μ x * w₀ x
      nlinarith
    have he : linearEllipticOperator V b μ w x =
        L⁻¹ * linearEllipticOperator V b μ w₀ x := by
      unfold linearEllipticOperator w
      rw [fderiv_const_smul (hw₀.differentiable (by norm_num) x)]
      simp only [iteratedFDeriv_const_smul_apply hw₀.contDiffAt,
        Pi.smul_apply, smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [he]
    simpa only [inv_mul_cancel₀ hL.ne'] using mul_le_mul_of_nonneg_left hOp (inv_nonneg.mpr hL.le)

/-- The weak maximum principle under one directional ellipticity bound. -/
theorem le_zero_of_linearEllipticOperator_nonneg
    {d : ℕ} {ι : Type*} [Fintype ι] {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hcompact : IsCompact (closure U)) (i : Fin d)
    {V : (Fin d → ℝ) → ι → (Fin d → ℝ)} {b : (Fin d → ℝ) → (Fin d → ℝ)}
    {μ u : (Fin d → ℝ) → ℝ} {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hA : ∀ x ∈ U, lam ≤ ∑ k, (V x k i) ^ 2)
    (hb : ∀ x ∈ U, |b x i| ≤ M) (hμ : ∀ x ∈ U, 0 ≤ μ x)
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hbd : ∀ x ∈ frontier U, u x ≤ 0)
    (hLu : ∀ x ∈ U, 0 ≤ linearEllipticOperator V b μ u x) :
    ∀ x ∈ closure U, u x ≤ 0 := by
  obtain ⟨w, hw, hw0, hwL⟩ := exists_exponential_barrier hcompact i hlam hM hA hb hμ
  exact le_zero_of_linearEllipticOperator_nonneg_of_barrier hU hcompact hμ hu huc hbd hLu
    hw.contDiffOn hw.continuous.continuousOn hw0 hwL

end
end LatticeProb.Elliptic
