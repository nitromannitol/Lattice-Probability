import LatticeProb.Analysis.Elliptic.CoordinateLaplacianProduct
import LatticeProb.Analysis.Elliptic.FlattenedEllipticOperator
import LatticeProb.Analysis.Elliptic.HolderCutoffCoefficients

/-!
# The coordinate form of an elliptic operator

Coordinate expressions allow the Hölder bounds on individual coefficients
to be used in the cutoff and freezing estimates.
-/

namespace LatticeProb.Elliptic

open Filter Set
open scoped Topology

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- The coordinate form of an elliptic operator with drift and mass. -/
noncomputable def coordinateEllipticOperator (a : Fin d → Fin d → E (d := d) → ℝ)
    (b : Fin d → E (d := d) → ℝ) (c u : E (d := d) → ℝ) (x : E (d := d)) : ℝ :=
  (∑ i, ∑ j, a i j x * secondPartial i j u x) +
    (∑ i, b i x * partialDeriv i u x) - c x * u x

/-- The coordinate coefficients of an operator given by its principal directions. -/
theorem linearEllipticOperator_eq_coordinate {ι : Type*} [Fintype ι]
    (V : E (d := d) → ι → E (d := d)) (b : E (d := d) → E (d := d))
    (c u : E (d := d) → ℝ) (x : E (d := d)) :
    linearEllipticOperator V b c u x =
      coordinateEllipticOperator (fun i j y => ∑ k, V y k i * V y k j)
        (fun i y => b y i) c u x := by
  have hb : b x = ∑ i, b x i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hgrad : fderiv ℝ u x (b x) = ∑ i, b x i * partialDeriv i u x := by
    conv_lhs => rw [hb]
    simp only [map_sum, map_smul, smul_eq_mul, partialDeriv]
  have hprincipal :
      (∑ k, ∑ i, ∑ j, (V x k i * V x k j) * secondPartial i j u x) =
        ∑ i, ∑ j, (∑ k, V x k i * V x k j) * secondPartial i j u x := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [linearEllipticOperator, coordinateEllipticOperator,
    iteratedFDeriv_two_apply_eq_sum_secondPartial_mul, hgrad, hprincipal]

/-- The value of the coordinate operator depends only on the local germ of the function. -/
theorem coordinateEllipticOperator_congr {a : Fin d → Fin d → E (d := d) → ℝ}
    {b : Fin d → E (d := d) → ℝ} {c u v : E (d := d) → ℝ} {x : E (d := d)}
    (h : u =ᶠ[𝓝 x] v) :
    coordinateEllipticOperator a b c u x = coordinateEllipticOperator a b c v x := by
  simp only [coordinateEllipticOperator, secondPartial, partialDeriv,
    (h.iteratedFDeriv ℝ 2).eq_of_nhds, h.fderiv_eq, h.eq_of_nhds]

/-- The cutoff rule expressed in terms of individual coordinate coefficients. -/
theorem coordinateEllipticOperator_mul (a : Fin d → Fin d → E (d := d) → ℝ)
    (b : Fin d → E (d := d) → ℝ) (c : E (d := d) → ℝ) {χ u : E (d := d) → ℝ}
    {x : E (d := d)} (hχ : ContDiffAt ℝ 2 χ x) (hu : ContDiffAt ℝ 2 u x) :
    coordinateEllipticOperator a b c (χ * u) x =
      χ x * coordinateEllipticOperator a b c u x +
        ((∑ j, cutoffDriftCoefficient a χ j * partialDeriv j u) +
          cutoffValueCoefficient a b χ * u) x := by
  have hmix :
      (∑ i, ∑ j, a i j x * (partialDeriv j χ x * partialDeriv i u x)) =
        ∑ i, ∑ j, a j i x * (partialDeriv i χ x * partialDeriv j u x) := Finset.sum_comm
  have hsum :
      (∑ j, ∑ i, (a i j x + a j i x) * partialDeriv i χ x * partialDeriv j u x) =
        (∑ i, ∑ j, a i j x * (partialDeriv i χ x * partialDeriv j u x)) +
          ∑ i, ∑ j, a i j x * (partialDeriv j χ x * partialDeriv i u x) := by
    rw [hmix]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc]
    congr 1
    exact Finset.sum_comm
  have hfirst (i : Fin d) := HolderExtension.InteriorCutoff.partialDeriv_mul i
    (hχ.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))
  change coordinateEllipticOperator a b c (fun y => χ y * u y) x = _
  simp only [coordinateEllipticOperator, secondPartial_mul hχ hu, hfirst, cutoffDriftCoefficient,
    cutoffValueCoefficient, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
  conv_rhs => rw [show (∑ j, (∑ i, (a i j x + a j i x) * partialDeriv i χ x) *
      partialDeriv j u x) = ∑ j, ∑ i, (a i j x + a j i x) * partialDeriv i χ x *
        partialDeriv j u x by simp_rw [Finset.sum_mul], hsum]
  simp only [sub_eq_add_neg, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  ring_nf
  have hχsum :
      (∑ i, ∑ j, a i j x * χ x * secondPartial i j u x) =
        ∑ i, ∑ j, χ x * a i j x * secondPartial i j u x := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have husum :
      (∑ i, ∑ j, a i j x * secondPartial i j χ x * u x) =
        ∑ i, ∑ j, u x * a i j x * secondPartial i j χ x := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hχsum, husum]
  ring

/-- A localized equation, using a function that agrees near the support of the cutoff. -/
theorem coordinateEllipticOperator_localize (a : Fin d → Fin d → E (d := d) → ℝ)
    (b : Fin d → E (d := d) → ℝ) (c : E (d := d) → ℝ)
    {S : Set (E (d := d))} {χ u v f : E (d := d) → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hv : ContDiff ℝ 2 v)
    (heq : ∀ x ∈ tsupport χ, v =ᶠ[𝓝 x] u)
    (hLu : EqOn (coordinateEllipticOperator a b c u) f (S ∩ tsupport χ)) :
    EqOn (coordinateEllipticOperator a b c (χ * v))
      (χ * f + (∑ j, cutoffDriftCoefficient a χ j * partialDeriv j v) +
        cutoffValueCoefficient a b χ * v) S := by
  intro x hx
  rw [coordinateEllipticOperator_mul a b c hχ.contDiffAt hv.contDiffAt]
  by_cases hs : x ∈ tsupport χ
  · change χ x * coordinateEllipticOperator a b c v x + _ = (χ * f) x + _ + _
    rw [coordinateEllipticOperator_congr (heq x hs), hLu ⟨hx, hs⟩]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport hs
    simp only [Pi.add_apply, Pi.mul_apply, hzero, zero_mul, zero_add]

/-- The frozen principal part equals the full operator plus its coefficient errors. -/
theorem frozenPrincipal_eq_coordinateEllipticOperator_add
    (A : Fin d → Fin d → ℝ) (a : Fin d → Fin d → E (d := d) → ℝ)
    (b : Fin d → E (d := d) → ℝ) (c u : E (d := d) → ℝ) (x : E (d := d)) :
    (∑ i, ∑ j, A i j * secondPartial i j u x) =
      coordinateEllipticOperator (fun i j y => A i j - a i j y) b c u x +
        ((∑ i, ∑ j, a i j * secondPartial i j u) +
          ((∑ i, (-b i) * partialDeriv i u) + c * u)) x := by
  simp only [coordinateEllipticOperator, Pi.add_apply, Pi.mul_apply, Pi.neg_apply,
    Finset.sum_apply, sub_mul, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  ring

end LatticeProb.Elliptic
