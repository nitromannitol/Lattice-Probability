/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.Frozen.DirichletEnergy at commit fdb5cad; only the module paths of local imports are changed. -/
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
# Statement definition: `dirichletEnergy`

One of the seven definitions of the statement surface of the formalization of Gwynne–Miller–Sheffield,
*Harmonic functions on mated-CRT maps* (arXiv:1807.07511), here
called [18]. The definition is the frozen statement text, with the library namespace renamed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRTHarmonic

/-- **[18] Definition 1.2 for differentiable functions**: `Energy(f; D) = ∫_D |∇f(z)|² dz`. Defined only for an
open `D` (argument `_hD`) and `f` differentiable on `D` (argument `_hf`); on an open `D` this makes `f` differentiable
at every point of `D`, so `fderiv ℝ f z` is the pointwise gradient there and never `fderiv`'s junk value.
`‖fderiv ℝ f z‖` is the operator norm of `df_z : ℂ →L[ℝ] ℝ`, which equals the Euclidean norm `|∇f(z)|`. -/
def dirichletEnergy (f : ℂ → ℝ) (D : Set ℂ) (_hD : IsOpen D) (_hf : DifferentiableOn ℝ f D) : ℝ≥0∞ :=
  ∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)

end MatedCRTHarmonic
