/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.Frozen.EnergyOn at commit fdb5cad; only the module paths of local imports are changed. -/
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
# Statement definition: `LFMultigraph.energyOn`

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

/-- **[18] Definition 1.1 on the subgraph induced by `S`**:
`Energy(g; G(S)) = ∑_{{x,y} ∈ E(G(S))} (g(x) − g(y))²`, the sum over the edges of `G` with both ends in `S` (the edges
of the induced subgraph `G(S)` of [18] (1.5)), parallel edges counted with multiplicity; a loop contributes `0`.
`ℝ≥0∞`-valued: a sum of nonnegative terms, finite for finite `S`. -/
def energyOn (S : Set V) (g : V → ℝ) : ℝ≥0∞ :=
  ∑' e : {e : E // G.src e ∈ S ∧ G.tgt e ∈ S}, ENNReal.ofReal ((g (G.src e.1) - g (G.tgt e.1)) ^ 2)

end LFMultigraph

end MatedCRTHarmonic
