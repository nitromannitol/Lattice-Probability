/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.Frozen.EuclideanAnnulusOuterRadius at commit fdb5cad; only the module paths of local imports are changed. -/
module

public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.EuclideanAnnulusInnerRadius

@[expose] public section

/-! Scratch freeze split of SLUMetric.lean:179. -/
set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace SupercriticalLQGUniqueness
namespace EuclideanAnnulus

/-- Outer radius of a valid Euclidean annulus. -/
def outerRadius (A : EuclideanAnnulus) : ℝ := A.1.2.2
end EuclideanAnnulus
end SupercriticalLQGUniqueness
