import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWBoundaryHitAssembly
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWFixedRealTraceNull
import LatticeProb.LQG.QuantumZipper.Proofs.RS.OnePointRadiusBound

/-!
# The chordal SLE boundary hitting estimate

The conformal-radius bound controls hits at positive height. Nullity of
fixed real point hits treats the endpoints of the semicircle.
-/

namespace QuantumZipper.Thm18Asm.LWFar

/-- The boundary hitting estimate of Lawler–Werness Proposition 2.6 in
the frozen open-disk formulation. -/
theorem bdryHitStmt_holds (κ : ℝ) : BdryHitStmt κ := by
  rcases le_or_gt κ 0 with hκ | hκ
  · exact bdryHitStmt_of_nonpos_or_eight_le (Or.inl hκ)
  rcases lt_or_ge κ 8 with hκ8 | hκ8
  · exact bdryHitStmt_of_uniformRadiusBound_of_fixedRealTraceNull hκ hκ8
      (RS.prob_logCR_lt_unif hκ hκ8) (fixedRealTraceNull_holds hκ hκ8)
  · exact bdryHitStmt_of_nonpos_or_eight_le (Or.inr hκ8)

end QuantumZipper.Thm18Asm.LWFar
