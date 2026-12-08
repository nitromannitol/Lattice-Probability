/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.Frozen.Dsrc at commit 31e7483; only the module paths of local imports are changed. -/
module

public import Mathlib
public import LatticeProb.LQG.MatedCRT.Frozen.LFMultigraph
public import LatticeProb.LQG.MatedCRT.Frozen.Dart

@[expose] public section

/-!
# Frozen definition: `LFMultigraph.dsrc`

The vertex a dart leaves.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRTHarmonic

namespace LFMultigraph

variable {V E : Type*} (G : LFMultigraph V E)

/-- The vertex a dart leaves. -/
def dsrc (d : G.Dart) : V := if d.2 then G.tgt d.1 else G.src d.1

end LFMultigraph

end MatedCRTHarmonic
