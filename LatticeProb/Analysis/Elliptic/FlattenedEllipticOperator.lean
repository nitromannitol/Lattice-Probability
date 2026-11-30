import LatticeProb.Analysis.Elliptic.FlattenedEllipticity
import LatticeProb.Analysis.Elliptic.VariableCoefficientComparison

/-!
# The factorized operator in flattened coordinates

The columns of the derivative of the graph shear are the principal
directions. The graph Laplacian contributes a drift only in the normal
coordinate.
-/

namespace LatticeProb.Elliptic

open Set
open scoped ENNReal Topology

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- A column of the principal factor after the graph shear. -/
noncomputable def flattenedDirection (i : Fin d) (ε : ℝ)
    (g : E (d := d) → ℝ) (y : E (d := d)) (l : Fin d) : E (d := d) :=
  fun j => graphDerivative i ε g (unflattenGraph i ε g y) j l

/-- The drift produced by the second derivatives of the coordinate change. -/
noncomputable def flattenedDrift (i : Fin d) (ε : ℝ)
    (g : E (d := d) → ℝ) (y : E (d := d)) : E (d := d) :=
  (-ε * laplacian g (unflattenGraph i ε g y)) • Pi.single i 1

/-- Expanding a Hessian evaluation in coordinate vectors. -/
theorem iteratedFDeriv_two_apply_eq_sum_secondPartial_mul (u : E (d := d) → ℝ)
    (x v w : E (d := d)) :
    iteratedFDeriv ℝ 2 u x ![v, w] =
      ∑ i, ∑ j, (v i * w j) * secondPartial i j u x := by
  let D := fderiv ℝ (fderiv ℝ u) x
  have hsum (z : E (d := d)) : z = ∑ i, z i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h0 (i j : Fin d) : D (Pi.single i 1) (Pi.single j 1) = secondPartial i j u x := by
    simp only [secondPartial, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, D]
  have hsecond (i : Fin d) : D (Pi.single i 1) w =
      ∑ j, w j * secondPartial i j u x := by
    conv_lhs => rw [hsum w]
    simp only [map_sum, map_smul, smul_eq_mul, h0]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change D v w = _
  conv_lhs => rw [hsum v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hsecond]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- The flattened factorized operator is the physical-coordinate Laplacian
of the pullback with the same mass term. -/
theorem linearEllipticOperator_flattened_eq (i : Fin d) (ε : ℝ) (hε : ε ^ 2 = 1)
    {g v : E (d := d) → ℝ} {x : E (d := d)} (hg : ContDiffAt ℝ 2 g x)
    (hind : ∀ z t, g (Function.update z i t) = g z)
    (hv : ContDiffAt ℝ 2 v (flattenGraph i ε g x)) (μ : E (d := d) → ℝ) :
    linearEllipticOperator (flattenedDirection i ε g) (flattenedDrift i ε g) μ v
        (flattenGraph i ε g x) =
      laplacian (v ∘ flattenGraph i ε g) x - μ (flattenGraph i ε g x) * v (flattenGraph i ε g x) := by
  let φ := flattenGraph i ε g
  have hinv : unflattenGraph i ε g (φ x) = x := unflattenGraph_flattenGraph i ε g hε hind x
  have hsum :
      (∑ l, ∑ j, ∑ k, (graphDerivative i ε g x j l * graphDerivative i ε g x k l) *
          secondPartial j k v (φ x)) =
      ∑ j, ∑ k, (∑ l, graphDerivative i ε g x j l * graphDerivative i ε g x k l) *
          secondPartial j k v (φ x) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change linearEllipticOperator (flattenedDirection i ε g) (flattenedDrift i ε g) μ v (φ x) = _
  rw [laplacian_comp_flattenGraph i ε hg hv]
  simp only [linearEllipticOperator, iteratedFDeriv_two_apply_eq_sum_secondPartial_mul,
    flattenedDirection, flattenedDrift, hinv, map_smul, smul_eq_mul]
  rw [hsum]
  unfold partialDeriv
  ring

/-- Pulling a normalized classical Dirichlet solution into the graph chart
gives the flattened equation on the inverse image of its domain. -/
theorem linearEllipticOperator_comp_unflattenGraph_eq_neg (i : Fin d) (ε : ℝ)
    (hε : ε ^ 2 = 1) {g : E (d := d) → ℝ} (hg : ContDiff ℝ 2 g)
    (hind : ∀ z t, g (Function.update z i t) = g z)
    {U : Set (E (d := d))} (hU : IsOpen U) {μ : ℝ}
    {f u v : E (d := d) → ℝ} (hu : IsClassicalDirichletSolution U μ 1 f u)
    (hv : ContDiff ℝ 2 v) (heq : EqOn v u U) :
    EqOn (linearEllipticOperator (flattenedDirection i ε g) (flattenedDrift i ε g) (fun _ => μ)
      (v ∘ unflattenGraph i ε g)) (fun y => -f (unflattenGraph i ε g y)) (unflattenGraph i ε g ⁻¹' U) := by
  let φ := flattenGraph i ε g
  let ψ := unflattenGraph i ε g
  let w := v ∘ ψ
  have hw : ContDiff ℝ 2 w := hv.comp (contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_unflattenGraph i ε hg.contDiffAt)
  have hcomp : w ∘ φ = v := funext fun x =>
    congrArg v (unflattenGraph_flattenGraph i ε g hε hind x)
  intro y hy
  let x := ψ y
  have hx : x ∈ U := hy
  have hxy : φ x = y := flattenGraph_unflattenGraph i ε g hε hind y
  have hevent : v =ᶠ[𝓝 x] u := Filter.eventually_of_mem (hU.mem_nhds hx) heq
  have hΔ : laplacian v x = laplacian u x := by
    unfold laplacian secondPartial
    rw [(hevent.iteratedFDeriv ℝ 2).eq_of_nhds]
  have h := linearEllipticOperator_flattened_eq i ε hε (v := w) (x := x)
    hg.contDiffAt hind hw.contDiffAt (fun _ => μ)
  change linearEllipticOperator (flattenedDirection i ε g) (flattenedDrift i ε g)
    (fun _ => μ) w (φ x) = laplacian (w ∘ φ) x - μ * (w ∘ φ) x at h
  rw [hxy, hcomp, hΔ, heq hx] at h
  have huEq := hu.2.2.2 x hx
  change linearEllipticOperator (flattenedDirection i ε g) (flattenedDrift i ε g)
    (fun _ => μ) w y = -f x
  rw [h]
  linarith

/-- In the normal direction one principal column retains unit size. -/
theorem one_le_sum_flattenedDirection_sq (i : Fin d) (ε : ℝ) (hε : ε ^ 2 = 1)
    {g : E (d := d) → ℝ} (hg : Differentiable ℝ g)
    (hind : ∀ z t, g (Function.update z i t) = g z) (y : E (d := d)) :
    1 ≤ ∑ l, (flattenedDirection i ε g y l i) ^ 2 := by
  let x := unflattenGraph i ε g y
  have hp : partialDeriv i g x = 0 := partialDeriv_eq_zero_of_update_eq i (hg x) (hind x)
  have hi : flattenedDirection i ε g y i i = ε := by
    change graphDerivative i ε g x i i = ε
    simp [graphDerivative, hp]
  calc
    1 = (flattenedDirection i ε g y i i) ^ 2 := by rw [hi, hε]
    _ ≤ ∑ l, (flattenedDirection i ε g y l i) ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (flattenedDirection i ε g y l i)) (Finset.mem_univ i)

end LatticeProb.Elliptic
