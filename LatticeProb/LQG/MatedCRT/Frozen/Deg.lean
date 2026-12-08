/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.Frozen.Deg at commit 31e7483; only the module paths of local imports are changed. -/
module

public import Mathlib
public import LatticeProb.LQG.MatedCRT.Frozen.LFMultigraph
public import LatticeProb.LQG.MatedCRT.Frozen.Dart
public import LatticeProb.LQG.MatedCRT.Frozen.OutDarts

@[expose] public section

/-!
# Frozen definition: `LFMultigraph.deg`

The number of edge ends at `x`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRTHarmonic

namespace LFMultigraph

variable {V E : Type*} (G : LFMultigraph V E)

/-- The degree: number of edge ends at `x`, loops counted twice. -/
def deg (x : V) : ℕ := (G.outDarts x).card

end LFMultigraph

end MatedCRTHarmonic
