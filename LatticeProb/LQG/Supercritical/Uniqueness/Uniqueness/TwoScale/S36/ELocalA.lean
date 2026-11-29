/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.Uniqueness.TwoScale.S36.ELocalA at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.TwoScale.S36.EProjection
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.FieldTranslations
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.PathInfimum.PathInf
import LatticeProb.LQG.Metric.Meas.UM
import LatticeProb.LQG.Metric.Field.StandardBorelRange
import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.IsLFPPExponent
import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI2
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.EqualNormalizer.AroundLocality
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.Barrier.Barrier
import LatticeProb.LQG.Metric.Field.CircleAvgProc
import LatticeProb.LQG.Metric.Field.CircleAvgRate
import LatticeProb.LQG.Metric.Papers.GM.S1.Subseq
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Positivity.Witnesses.AX3
import LatticeProb.LQG.Metric.Papers.CONF.S3D112M4
import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17CoreB
import LatticeProb.LQG.Supercritical.Uniqueness.SLUFieldSupport
import LatticeProb.LQG.Metric.Metric.InternalOps
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.InternalMetrics.InternalOfInternal
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.LocalEvents.LocalEventToolkit
import LatticeProb.LQG.Metric.Papers.GM.S3.DeterministicCore
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.PlanarSeparation.PathHit
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import LatticeProb.LQG.Metric.Field.CircleAvgGP
import LatticeProb.LQG.Metric.Field.CircleAvgBridge
import Mathlib.Algebra.Order.Round
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Positivity.Witnesses.AX9
import LatticeProb.LQG.Metric.Papers.CONF.S3L35
import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.WeylScale
import LatticeProb.LQG.Metric.Metric.CurveLength
import LatticeProb.LQG.Metric.Topo.Disconnect
import LatticeProb.LQG.Metric.Topo.RectCross
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Analysis.Convex.PathConnected
import LatticeProb.LQG.Supercritical.Uniqueness.NV1Evidence
import LatticeProb.LQG.Metric.Field.Measurable
import LatticeProb.LQG.Metric.Blueprint.LMResults
import LatticeProb.LQG.Metric.Papers.LM.L3_4M6
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LatticeProb.LQG.Metric.Papers.DFGPS.P4_1StepCross
import LatticeProb.LQG.Metric.Metric.WeylScaling
import LatticeProb.LQG.Metric.Field.CircleAvgLaw
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.OneScale.CanonicalH
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.OneScale.Smoothing




 














set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SupercriticalLQGUniqueness.Uniqueness.TwoScale.S36

open LQGMetric (DistC DistOn addConst restrictTo)

 

section ScaleOptimal

variable {d₁ e₁ d₂ e₂ : LSCMetric} {k : ℝ≥0∞}

end ScaleOptimal

 

 
abbrev muH {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistC) : Measure DistC :=
  (P.prod BiLipschitz.OneScale.standardGaussian).map (BiLipschitz.OneScale.gaussianShift h)

theorem muH_isProb {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : LQGMetric.IsWholePlaneGFF h P) : IsProbabilityMeasure (muH P h) :=
  (Measure.isProbabilityMeasure_map_iff
    (BiLipschitz.OneScale.gff_gaussianShift P h hh).measurable.aemeasurable).2 inferInstance

section Canonical

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (h : Ω → DistC)

 
end Canonical

end SupercriticalLQGUniqueness.Uniqueness.TwoScale.S36
