-- Ported from Divisible-Sandpile-Percolation, Sandpile/External/HeatKernelBoundsProved.lean, commit 061ca74e.
import Mathlib
import LatticeProb.Prob.CubeKilledStopping.Support.HeatKernelGradient

/-!
# The heat-kernel estimates are proved

The three heat-kernel estimates of `sandpile.tex:1126-1140` are proved.
The existing input proposition and all dependent statements remain unchanged;
this theorem supplies a witness of that proposition.
-/

/-- The three heat-kernel estimates in `sandpile.tex:1126-1140`
(label `ssec-green-estimates`): Gaussian upper bound, total-variation gradient
between same-parity starts, and maximal displacement. All three are proved. -/
theorem LatticeProb.CubeKilledStopping.heatKernelBounds : LatticeProb.CubeKilledStopping.HeatKernelBounds
:= by
  intro d hd
  exact ⟨LatticeProb.CubeKilledStopping.Statements.gaussianUpper d hd, LatticeProb.CubeKilledStopping.exists_heatKernel_tv_gradient d hd,
    LatticeProb.CubeKilledStopping.maxDisplacement d hd⟩
