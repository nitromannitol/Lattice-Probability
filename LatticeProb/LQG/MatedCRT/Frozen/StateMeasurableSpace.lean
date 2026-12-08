/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.Frozen.StateMeasurableSpace at commit 31e7483; only the module paths of local imports are changed. -/
module

public import Mathlib
public import LatticeProb.LQG.MatedCRT.Frozen.LFMultigraph
public import LatticeProb.LQG.MatedCRT.Frozen.State

@[expose] public section

/-!
# Frozen definition: `LFMultigraph.instMeasurableSpaceState`

The discrete σ-algebra `⊤` on `State`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRTHarmonic

namespace LFMultigraph

variable {V E : Type*} (G : LFMultigraph V E)

instance instMeasurableSpaceState : MeasurableSpace G.State := ⊤

end LFMultigraph

end MatedCRTHarmonic
