/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.Frozen.WalkLaw at commit 31e7483; only the module paths of local imports are changed. -/
module

public import Mathlib
public import LatticeProb.LQG.MatedCRT.Frozen.LFMultigraph
public import LatticeProb.LQG.MatedCRT.Frozen.State
public import LatticeProb.LQG.MatedCRT.Frozen.StateMeasurableSpace
public import LatticeProb.LQG.MatedCRT.Frozen.WalkKernel
public import LatticeProb.LQG.MatedCRT.Frozen.WalkKernelIsMarkov
public import LatticeProb.LQG.MatedCRT.Frozen.ChainLaw

@[expose] public section

/-!
# Frozen definition: `LFMultigraph.walkLaw`

`Markov.chainLaw walkKernel (inl x)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRTHarmonic

namespace LFMultigraph

variable {V E : Type*} (G : LFMultigraph V E)

/-- The law of simple random walk from `x`, at the level of edge ends. -/
def walkLaw (x : V) : Measure (ℕ → G.State) :=
  Markov.chainLaw G.walkKernel (show G.State from Sum.inl x)

end LFMultigraph

end MatedCRTHarmonic
