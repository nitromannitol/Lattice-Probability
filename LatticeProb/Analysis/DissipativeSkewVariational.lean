/-
# An infimum formula for a dissipative-skew resolvent

The two resolvents of the opposite skew perturbations give a minimizing
competitor in the infimum formula of Komorowski, Landim and Olla.
-/
import LatticeProb.Analysis.DissipativeSkewOperator

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct

namespace LatticeProb.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The bounded-operator infimum formula** (Komorowski–Landim–Olla,
*Fluctuations in Markov Processes*, Theorem 4.1, p. 138; condition (4.2), p. 137).
The quadratic form of `(lambda I - (S + A))⁻¹` at `V` is the least value of the sum
of the energy of `g` and the dual energy of `V - A g`. -/
theorem resolventQuadratic_eq_sInf (P : DissipativeSkewPair E) {lambda : ℝ}
    (hlambda : 0 < lambda) (V : E) :
    P.resolventQuadratic hlambda V =
      sInf (Set.range fun g : E => P.hEnergy lambda g +
        P.hMinusEnergy hlambda (V - P.A g)) := by
  let x := (P.minusEquiv hlambda).symm V
  let y := (P.plusEquiv hlambda).symm V
  let g := (1 / 2 : ℂ) • (y - x)
  let d := x + g
  have hx : P.H lambda x - P.A x = V := P.minus_apply_inverse hlambda V
  have hy : P.H lambda y + P.A y = V := P.plus_apply_inverse hlambda V
  have hHx : P.H lambda x = V + P.A x := sub_eq_iff_eq_add.mp hx
  have hHy : P.H lambda y = V - P.A y := eq_sub_of_add_eq hy
  have hd : d = (1 / 2 : ℂ) • (x + y) := by
    dsimp [d, g]
    module
  have hbalance : P.H lambda g = -P.A d := by
    rw [hd]
    change P.H lambda ((1 / 2 : ℂ) • (y - x)) =
      -P.A ((1 / 2 : ℂ) • (x + y))
    rw [map_smul, map_sub, map_smul, map_add, hHx, hHy]
    module
  have hdual : V - P.A g = P.H lambda d := by
    change V - P.A g = P.H lambda (x + g)
    rw [map_add, hHx, hbalance]
    change V - P.A g = V + P.A x + -P.A (x + g)
    rw [map_add]
    abel
  have hinv : (P.hEquiv hlambda).symm (V - P.A g) = d := by
    apply (P.hEquiv hlambda).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hdual
  have hdualEnergy : P.hMinusEnergy hlambda (V - P.A g) = P.hEnergy lambda d := by
    rw [hMinusEnergy, hinv, hdual, hEnergy]
  have hzero : re ⟪P.H lambda g, d⟫_ℂ = 0 := by
    rw [hbalance, inner_neg_left, map_neg, P.re_inner_A_self, neg_zero]
  have hzero' : re ⟪P.H lambda d, g⟫_ℂ = 0 := by
    rw [P.re_inner_H_symm, inner_re_symm, hzero]
  have hdecomp : x = d - g := by
    change x = x + g - g
    rw [add_sub_cancel_right]
  have henergy : P.hEnergy lambda x = P.hEnergy lambda d + P.hEnergy lambda g := by
    rw [hdecomp]
    simp only [hEnergy, map_sub, inner_sub_left, inner_sub_right, hzero, hzero', sub_zero]
    abel
  have hres : P.resolventQuadratic hlambda V = P.hEnergy lambda x := by
    change re ⟪V, x⟫_ℂ = _
    rw [hEnergy, ← hx, inner_sub_left, map_sub, P.re_inner_A_self, sub_zero]
  have hattain : P.hEnergy lambda g + P.hMinusEnergy hlambda (V - P.A g) =
      P.resolventQuadratic hlambda V := by
    rw [hdualEnergy, hres, henergy, add_comm]
  have hleast : IsLeast
      (Set.range fun g : E => P.hEnergy lambda g + P.hMinusEnergy hlambda (V - P.A g))
      (P.resolventQuadratic hlambda V) := by
    refine ⟨⟨g, hattain⟩, ?_⟩
    rintro _ ⟨g', rfl⟩
    exact P.resolventQuadratic_le hlambda V g'
  exact hleast.csInf_eq.symm

end LatticeProb.Analysis.DissipativeSkewPair
