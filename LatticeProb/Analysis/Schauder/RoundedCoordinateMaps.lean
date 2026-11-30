import LatticeProb.Analysis.Elliptic.CoordinateLaplacianProduct
import LatticeProb.Analysis.Schauder.AlignedFlatChart

/-!
# Rounded boundary coordinates

A dilation of an aligned flat chart followed by a smooth sphere shear
gives a ball chart. The formula for its rescaled first derivative
separates the two principal-factor errors.
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension.InteriorCutoff
open LatticeProb.Elliptic.HolderExtension
open scoped ContDiff ENNReal

variable {d : ℕ}

/-- A smooth shear is smooth to the same order as its graph. -/
theorem contDiff_unflattenGraph_one (i : Fin d) {n : ℕ∞} {g : E d → ℝ}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (unflattenGraph i 1 g) := by
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [unflattenGraph, Function.update_self, one_mul] using hg.add (contDiff_apply ℝ ℝ i)
  · simpa only [unflattenGraph, Function.update_of_ne hj] using
      (contDiff_apply ℝ ℝ j : ContDiff ℝ n (fun x : E d => x j))

/-- Flattening a smooth graph preserves its order of differentiability. -/
theorem contDiff_flattenGraph_one (i : Fin d) {n : ℕ∞} {g : E d → ℝ}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (flattenGraph i 1 g) := by
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [flattenGraph, Function.update_self, one_mul] using (contDiff_apply ℝ ℝ i).sub hg
  · simpa only [flattenGraph, Function.update_of_ne hj] using
      (contDiff_apply ℝ ℝ j : ContDiff ℝ n (fun x : E d => x j))

/-- The derivative of a unit-sign inverse graph shear. -/
theorem partialDeriv_unflattenGraph_one (i j k : Fin d) {g : E d → ℝ}
    {x : E d} (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun y => unflattenGraph i 1 g y j) x =
      (if j = k then 1 else 0) + if j = i then partialDeriv k g x else 0 := by
  classical
  have hcoord : partialDeriv k (fun y : E d => y j) x = if j = k then (1 : ℝ) else 0 := by
    simp [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv, Pi.single_apply]
  by_cases hj : j = i
  · subst j
    have hi : DifferentiableAt ℝ (fun y : E d => y i) x :=
      (hasFDerivAt_apply (𝕜 := ℝ) i x).differentiableAt
    simp only [unflattenGraph, Function.update_self, one_mul, ite_true,
      partialDeriv_add k hg hi, hcoord, add_comm]
  · simp only [unflattenGraph, Function.update_of_ne hj, hcoord, ite_eq_right hj, add_zero]

/-- The derivatives of a graph constant in its normal direction are
constant in that direction as well. -/
theorem partialDeriv_flattenGraph_one_eq_of_normal_invariant (i j : Fin d)
    {g : E d → ℝ} (hg : ∀ x t, g (Function.update x i t) = g x) (x : E d) :
    partialDeriv j g (flattenGraph i 1 g x) = partialDeriv j g x := by
  have hadd (y : E d) (t : ℝ) :
      y + t • Pi.single i (1 : ℝ) = Function.update y i (y i + t) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk]
  have heq : flattenGraph i 1 g x = x + (-g x) • Pi.single i (1 : ℝ) := by
    rw [hadd]
    simp [flattenGraph, sub_eq_add_neg]
  have he : (fun y : E d => g (y + (-g x) • Pi.single i (1 : ℝ))) = g := by
    funext y
    rw [hadd, hg]
  rw [heq]
  have h := congrArg (fun f => partialDeriv j f x) he
  simpa only [partialDeriv, fderiv_comp_add_right] using h

/-- The coordinates obtained by rounding a dilated flat chart and
centering the tangent ball at zero. -/
noncomputable def roundCoordinates (i : Fin d) (r : ℝ) (g : E d → ℝ) (φ : E d → E d)
    (x : E d) : E d :=
  unflattenGraph i 1 g (r⁻¹ • φ x) - Pi.single i 1

/-- The inverse of the rounded coordinates. -/
noncomputable def roundCoordinatesInv (i : Fin d) (r : ℝ) (g : E d → ℝ) (ψ : E d → E d)
    (y : E d) : E d :=
  ψ (r • flattenGraph i 1 g (y + Pi.single i 1))

/-- Rounding and scaling preserve the left inverse identity. -/
theorem roundCoordinates_leftInverse (i : Fin d) {r : ℝ} (hr : r ≠ 0)
    {g : E d → ℝ} (hg : ∀ x t, g (Function.update x i t) = g x)
    {φ ψ : E d → E d} (hInv : Function.LeftInverse ψ φ) :
    Function.LeftInverse (roundCoordinatesInv i r g ψ) (roundCoordinates i r g φ) := by
  intro x
  simp only [roundCoordinates, roundCoordinatesInv, sub_add_cancel,
    flattenGraph_unflattenGraph i 1 g (by norm_num) hg, smul_smul, mul_inv_cancel₀ hr, one_smul]
  exact hInv x

/-- Rounding and scaling preserve the right inverse identity. -/
theorem roundCoordinates_rightInverse (i : Fin d) {r : ℝ} (hr : r ≠ 0)
    {g : E d → ℝ} (hg : ∀ x t, g (Function.update x i t) = g x)
    {φ ψ : E d → E d} (hInv : Function.RightInverse ψ φ) :
    Function.RightInverse (roundCoordinatesInv i r g ψ) (roundCoordinates i r g φ) := by
  intro y
  unfold roundCoordinates roundCoordinatesInv
  rw [hInv (r • flattenGraph i 1 g (y + Pi.single i 1)), smul_smul, inv_mul_cancel₀ hr, one_smul,
    unflattenGraph_flattenGraph i 1 g (by norm_num) hg, add_sub_cancel_right]

/-- The rescaled derivative of the rounded coordinate map is the derivative
of the flat chart plus a term involving the first derivatives of the sphere shear. -/
theorem mul_partialDeriv_roundCoordinates_inv (i : Fin d) {r : ℝ} (hr : r ≠ 0)
    {g : E d → ℝ} (hg : ContDiff ℝ 1 g) (hgind : ∀ x t, g (Function.update x i t) = g x)
    {φ ψ : E d → E d} (hφ : ContDiff ℝ 1 φ) (hInv : Function.RightInverse ψ φ)
    (y : E d) (l j : Fin d) :
    let x := roundCoordinatesInv i r g ψ y
    r * partialDeriv l (fun z => roundCoordinates i r g φ z j) x =
      partialDeriv l (fun z => φ z j) x +
        if j = i then ∑ k, partialDeriv k g (y + Pi.single i 1) * partialDeriv l (fun z => φ z k) x
        else 0 := by
  classical
  let x := roundCoordinatesInv i r g ψ y
  let A (z : E d) := r⁻¹ • φ z
  let H := unflattenGraph i 1 g
  let e : E d := Pi.single i 1
  have hAx : A x = flattenGraph i 1 g (y + e) := by
    change r⁻¹ • φ (ψ (r • flattenGraph i 1 g (y + e))) = _
    rw [hInv (r • flattenGraph i 1 g (y + e)), smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hA : ContDiff ℝ 1 A := hφ.const_smul (r⁻¹ : ℝ)
  have hH : ContDiff ℝ 1 H := contDiff_unflattenGraph_one i hg
  have hA' (k : Fin d) :
      partialDeriv l (fun z => A z k) x = r⁻¹ * partialDeriv l (fun z => φ z k) x := by
    rw [partialDeriv_coord_eq_fderiv_apply (hA.differentiable (by norm_num) x),
      partialDeriv_coord_eq_fderiv_apply (hφ.differentiable (by norm_num) x)]
    change fderiv ℝ (r⁻¹ • φ) x (Pi.single l 1) k = _
    rw [fderiv_const_smul (hφ.differentiable (by norm_num) x)]
    rfl
  have hround : (fun z => roundCoordinates i r g φ z j) = (fun z => H z j) ∘ A - fun _ => e j := rfl
  have hsub : partialDeriv l (fun z => roundCoordinates i r g φ z j) x =
      partialDeriv l ((fun z => H z j) ∘ A) x := by
    rw [hround, partialDeriv, partialDeriv]
    let P := (fun z => H z j) ∘ A
    change fderiv ℝ (fun z => P z - e j) x (Pi.single l 1) = fderiv ℝ P x (Pi.single l 1)
    rw [fderiv_sub_const]
  change r * partialDeriv l (fun z => roundCoordinates i r g φ z j) x =
    partialDeriv l (fun z => φ z j) x +
      if j = i then ∑ k, partialDeriv k g (y + e) * partialDeriv l (fun z => φ z k) x
      else 0
  rw [hsub, partialDeriv_comp (u := fun z => H z j) (hA.differentiable (by norm_num) x)
    (((contDiff_apply ℝ ℝ j).comp hH).differentiable (by norm_num) (A x)) l]
  simp_rw [hA', show ∀ k, partialDeriv k (fun z => H z j) (A x) =
    (if j = k then (1 : ℝ) else 0) + if j = i then partialDeriv k g (y + e) else 0 from by
      intro k
      rw [partialDeriv_unflattenGraph_one i j k (hg.differentiable (by norm_num) (A x)),
        hAx, partialDeriv_flattenGraph_one_eq_of_normal_invariant i k hgind]]
  rw [Finset.mul_sum]
  simp_rw [show ∀ a b c : ℝ, r * ((a + b) * (r⁻¹ * c)) = a * c + b * c from by
    intro a b c
    field_simp [hr]]
  rw [Finset.sum_add_distrib]
  have hdiag : (∑ k, (if j = k then (1 : ℝ) else 0) * partialDeriv l (fun z => φ z k) x) =
      partialDeriv l (fun z => φ z j) x := by simp [ite_mul, Finset.sum_ite_eq]
  rw [hdiag]
  by_cases hj : j = i <;> simp [hj, e]

/-- The rounded chart is (C²), and its coordinates have finite Hölder
norms on every bounded ball. -/
theorem roundCoordinates_holder {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (i : Fin d) (r : ℝ)
    {g : E d → ℝ} (hg : ContDiff ℝ ∞ g) {φ : E d → E d} (hφ : ContDiff ℝ 2 φ)
    (hφn : ∀ p R j, c2HolderNorm σ (Metric.ball p R) (fun x => φ x j) < ⊤) :
    ContDiff ℝ 2 (roundCoordinates i r g φ) ∧
      ∀ p R j, c2HolderNorm σ (Metric.ball p R) (fun x => roundCoordinates i r g φ x j) < ⊤ := by
  let H (y : E d) := unflattenGraph i 1 g (r⁻¹ • y) - Pi.single i 1
  have hH : ContDiff ℝ ∞ H :=
    ((contDiff_unflattenGraph_one i hg).comp (contDiff_id.const_smul (r⁻¹ : ℝ))).sub contDiff_const
  have hH₃ : ContDiff ℝ 3 H := hH.of_le (by simp)
  have hH₂ : ContDiff ℝ 2 H := hH.of_le (by simp)
  have hHn (p : E d) (R : ℝ) (j : Fin d) : c2HolderNorm σ (Metric.ball p R) (fun y => H y j) < ⊤ :=
    c2HolderNorm_ball_lt_top_of_contDiff_three hσ hσ' ((contDiff_apply ℝ ℝ j).comp hH₃) p R
  refine ⟨hH₂.comp hφ, ?_⟩
  intro p R j
  exact c2HolderNorm_ball_comp_coord_lt_top hσ hσ' (φ := φ) (ψ := H) hφ hH₂ hφn hHn p R j

/-- The inverse rounded chart is (C²), with finite coordinate norms on bounded balls. -/
theorem roundCoordinatesInv_holder {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (i : Fin d) (r : ℝ)
    {g : E d → ℝ} (hg : ContDiff ℝ ∞ g) {ψ : E d → E d} (hψ : ContDiff ℝ 2 ψ)
    (hψn : ∀ p R j, c2HolderNorm σ (Metric.ball p R) (fun x => ψ x j) < ⊤) :
    ContDiff ℝ 2 (roundCoordinatesInv i r g ψ) ∧
      ∀ p R j, c2HolderNorm σ (Metric.ball p R) (fun x => roundCoordinatesInv i r g ψ x j) < ⊤ := by
  let H (y : E d) := r • flattenGraph i 1 g (y + Pi.single i 1)
  have hH : ContDiff ℝ ∞ H :=
    ((contDiff_flattenGraph_one i hg).comp (contDiff_id.add contDiff_const)).const_smul r
  have hH₃ : ContDiff ℝ 3 H := hH.of_le (by simp)
  have hH₂ : ContDiff ℝ 2 H := hH.of_le (by simp)
  have hHn (p : E d) (R : ℝ) (j : Fin d) : c2HolderNorm σ (Metric.ball p R) (fun y => H y j) < ⊤ :=
    c2HolderNorm_ball_lt_top_of_contDiff_three hσ hσ' ((contDiff_apply ℝ ℝ j).comp hH₃) p R
  refine ⟨hψ.comp hH₂, ?_⟩
  intro p R j
  exact c2HolderNorm_ball_comp_coord_lt_top hσ hσ' (φ := H) (ψ := ψ) hH₂ hψ hHn hψn p R j

end LatticeProb.Analysis.Schauder
