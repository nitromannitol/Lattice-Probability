/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneA4Exponent at commit fdb5cad; only the module paths of local imports are changed, and deprecated names are replaced.
   Declarations, examples and checks that the copied results do not use are omitted. -/
module

public import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.LaneA4Gaussian
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.Iface.Statements

@[expose] public section

 

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc

 

theorem laneA4_exponent_cancel (ξ Q : ℝ) :
    -(ξ * Q) + (ξ * min ξ Q - (min ξ Q) ^ 2 / 2) =
      -hitExponent ξ Q := by
  by_cases h : ξ ≤ Q
  · rw [min_eq_left h]
    simp only [hitExponent, ite_eq_left h]
    ring
  · have h' : Q < ξ := lt_of_not_ge h
    rw [min_eq_right h'.le]
    simp only [hitExponent, ite_eq_right h]
    ring

 

end SupercriticalLQGUniqueness.B2.DG20Conc
