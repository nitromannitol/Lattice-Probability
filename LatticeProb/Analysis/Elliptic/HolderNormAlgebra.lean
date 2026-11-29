import LatticeProb.Analysis.Elliptic.Holder

/-!
# Scalar algebra for coordinate Hölder norms

The Hölder seminorm of a product satisfies the usual two-term estimate.
The estimates also apply to extended-valued norms.
-/

namespace LatticeProb.Elliptic

open LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ} {σ : ℝ} {S : Set (Fin d → ℝ)}

/-- The supremum norm scales by the absolute value of the scalar. -/
theorem supNorm_smul (a : ℝ) (f : (Fin d → ℝ) → ℝ) :
    supNorm S (a • f) = ENNReal.ofReal |a| * supNorm S f := by
  simp only [supNorm, Pi.smul_apply, smul_eq_mul, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg a), ENNReal.mul_iSup]

/-- A constant factor scales every Hölder quotient by its absolute value. -/
theorem holderSeminorm_smul (a : ℝ) (f : (Fin d → ℝ) → ℝ) :
    holderSeminorm σ S (a • f) = ENNReal.ofReal |a| * holderSeminorm σ S f := by
  simp only [holderSeminorm, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
    mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg a), ENNReal.mul_iSup]

/-- The full scalar Hölder norm is absolutely homogeneous. -/
theorem c0HolderNorm_smul (a : ℝ) (f : (Fin d → ℝ) → ℝ) :
    c0HolderNorm σ S (a • f) = ENNReal.ofReal |a| * c0HolderNorm σ S f := by
  simp only [c0HolderNorm, supNorm_smul, holderSeminorm_smul, mul_add]

/-- The supremum norm of a product is at most the product of the supremum norms. -/
theorem supNorm_mul_le (f g : (Fin d → ℝ) → ℝ) :
    supNorm S (f * g) ≤ supNorm S f * supNorm S g := by
  refine iSup₂_le fun x hx => ?_
  rw [Pi.mul_apply, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul' (le_iSup₂_of_le (f := fun x (_ : x ∈ S) => ENNReal.ofReal |f x|) x hx le_rfl)
    (le_iSup₂_of_le (f := fun x (_ : x ∈ S) => ENNReal.ofReal |g x|) x hx le_rfl)

/-- A product increment is bounded by the two weighted factor increments. -/
theorem holderSeminorm_mul_le (f g : (Fin d → ℝ) → ℝ) :
    holderSeminorm σ S (f * g) ≤
      supNorm S f * holderSeminorm σ S g + holderSeminorm σ S f * supNorm S g := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hxy => ?_
  let r := radius (x - y) ^ σ
  have hr : 0 ≤ r := Real.rpow_nonneg (radius_nonneg _) _
  have hfg : |f x * g x - f y * g y| ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
    rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
    simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
  have hf : ENNReal.ofReal (|f x - f y| / r) ≤ holderSeminorm σ S f :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
      (le_iSup_of_le hxy le_rfl))))
  have hg : ENNReal.ofReal (|g x - g y| / r) ≤ holderSeminorm σ S g :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
      (le_iSup_of_le hxy le_rfl))))
  have hxf : ENNReal.ofReal |f x| ≤ supNorm S f := le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  have hyg : ENNReal.ofReal |g y| ≤ supNorm S g := le_iSup_of_le y (le_iSup_of_le hy le_rfl)
  change ENNReal.ofReal (|f x * g x - f y * g y| / r) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((|f x| * |g x - g y| + |f x - f y| * |g y|) / r) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hfg hr)
    _ = ENNReal.ofReal |f x| * ENNReal.ofReal (|g x - g y| / r) +
        ENNReal.ofReal (|f x - f y| / r) * ENNReal.ofReal |g y| := by
      rw [add_div, mul_div_assoc, mul_div_right_comm, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul' (abs_nonneg _)]
    _ ≤ _ := add_le_add (mul_le_mul' hxf hg) (mul_le_mul' hf hyg)

/-- The full scalar Hölder norm is submultiplicative. -/
theorem c0HolderNorm_mul_le (f g : (Fin d → ℝ) → ℝ) :
    c0HolderNorm σ S (f * g) ≤ c0HolderNorm σ S f * c0HolderNorm σ S g := by
  unfold c0HolderNorm
  refine (add_le_add (supNorm_mul_le f g) (holderSeminorm_mul_le f g)).trans ?_
  calc
    _ ≤ (supNorm S f * supNorm S g +
          (supNorm S f * holderSeminorm σ S g + holderSeminorm σ S f * supNorm S g)) +
          holderSeminorm σ S f * holderSeminorm σ S g := le_self_add
    _ = _ := by rw [mul_add, add_mul, add_mul]; ac_rfl

end LatticeProb.Elliptic
