/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module LQGDimension.Assembly.AStarProved at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted. -/
import LatticeProb.LQG.Dimension.Assembly.AStar
import LatticeProb.LQG.Dimension.Gaussian.Basic
import LatticeProb.LQG.Dimension.Gaussian.SudakovFernique
import LatticeProb.LQG.Dimension.Section2.ZCovPSD
import LatticeProb.LQG.Dimension.Section2.Finite
import LatticeProb.LQG.Dimension.Section2.Subadditive
import LatticeProb.LQG.Dimension.Section2.LowerBound

/-!
# The first assertion of Theorem 1.1, unconditionally

`a_n` is finite and subadditive, and `0 < a* = lim a_n / n = inf_{n ≥ 1} a_n / n`.
-/

namespace LQGDimension

theorem aOneFinite : Blueprint.AOneFinite :=
  aOneFinite_of sudakovFernique gramBridge gramRepresentation maxIntegrable zCovPSD

theorem aSubadditiveE : Blueprint.ASubadditiveE :=
  aSubadditiveE_of sudakovFernique gramBridge gramRepresentation maxIntegrable zCovPSD

theorem aLinearLowerBound : Blueprint.ALinearLowerBound :=
  aLinearLowerBound_of sudakovFernique gramBridge gramRepresentation maxIntegrable zCovPSD

/-- **Theorem 1.1, first assertion.** -/
theorem theorem11_aStar : Theorem11_AStar :=
  theorem11_aStar_of aOneFinite aSubadditiveE aLinearLowerBound

end LQGDimension
