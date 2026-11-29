/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.Frozen.ExitGreen at commit 31e7483; only the module paths of local imports are changed. -/
import Mathlib
import LatticeProb.LQG.MatedCRT.Frozen.LFMultigraph
import LatticeProb.LQG.MatedCRT.Frozen.Dart
import LatticeProb.LQG.MatedCRT.Frozen.Dtgt
import LatticeProb.LQG.MatedCRT.Frozen.OutDarts
import LatticeProb.LQG.MatedCRT.Frozen.Deg
import LatticeProb.LQG.MatedCRT.Frozen.State
import LatticeProb.LQG.MatedCRT.Frozen.StateMeasurableSpace
import LatticeProb.LQG.MatedCRT.Frozen.WalkLaw
import LatticeProb.LQG.MatedCRT.Frozen.VertexPath
import LatticeProb.LQG.MatedCRT.Frozen.HitTime
import LatticeProb.LQG.MatedCRT.Frozen.Recurrent
import LatticeProb.LQG.MatedCRT.Frozen.VerticesMeeting
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTPath2
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTEdge
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTIsLocallyFinite
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTGraph
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTField
import LatticeProb.LQG.MatedCRT.Frozen.IsMatingOfTreesCoupling

/-!
# Statement definition: `LFMultigraph.exitGreen`

One of the seven definitions of the statement surface of the formalization of Gwynne–Miller–Sheffield,
*Harmonic functions on mated-CRT maps* (arXiv:1807.07511), here
called [18]. The definition is the frozen statement text, with the library namespace renamed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRTHarmonic

namespace LFMultigraph

variable {V E : Type*} (G : LFMultigraph V E)

/-- **The Green's function of simple random walk at the exit time from `U`** ([18] §1.5):
`Gr_τ(x, y) = E_x[#{n < τ : X_n = y}] = ∑_n P_x[X_n = y, n < τ]`, with `τ` the first time the walk is outside `U`
(`Markov.hitTime`, time `0` included) and `P_x` the walk law `walkLaw`. -/
def exitGreen (U : Set V) (x y : V) : ℝ≥0∞ :=
  ∑' n : ℕ, G.walkLaw x {ω | G.vertexPath ω n = y ∧ (n : ℕ∞) < Markov.hitTime Uᶜ (G.vertexPath ω)}

end LFMultigraph

end MatedCRTHarmonic
