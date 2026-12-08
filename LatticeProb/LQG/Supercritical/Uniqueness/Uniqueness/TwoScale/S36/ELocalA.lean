/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.Uniqueness.TwoScale.S36.ELocalA at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.TwoScale.S36.EProjection
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.FieldTranslations
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.PathInfimum.PathInf
public import LatticeProb.LQG.Metric.Meas.UM
public import LatticeProb.LQG.Metric.Field.StandardBorelRange
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.IsLFPPExponent
public import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI2
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.EqualNormalizer.AroundLocality
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.Barrier.Barrier
public import LatticeProb.LQG.Metric.Field.CircleAvgProc
public import LatticeProb.LQG.Metric.Field.CircleAvgRate
public import LatticeProb.LQG.Metric.Papers.GM.S1.Subseq
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Positivity.Witnesses.AX3
public import LatticeProb.LQG.Metric.Papers.CONF.S3D112M4
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17CoreB
public import LatticeProb.LQG.Supercritical.Uniqueness.SLUFieldSupport
public import LatticeProb.LQG.Metric.Metric.InternalOps
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.InternalMetrics.InternalOfInternal
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.LocalEvents.LocalEventToolkit
public import LatticeProb.LQG.Metric.Papers.GM.S3.DeterministicCore
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.PlanarSeparation.PathHit
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import LatticeProb.LQG.Metric.Field.CircleAvgGP
public import LatticeProb.LQG.Metric.Field.CircleAvgBridge
public import Mathlib.Algebra.Order.Round
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Positivity.Witnesses.AX9
public import LatticeProb.LQG.Metric.Papers.CONF.S3L35
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.WeylScale
public import LatticeProb.LQG.Metric.Metric.CurveLength
public import LatticeProb.LQG.Metric.Topo.Disconnect
public import LatticeProb.LQG.Metric.Topo.RectCross
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Analysis.Convex.PathConnected
public import LatticeProb.LQG.Supercritical.Uniqueness.NV1Evidence
public import LatticeProb.LQG.Metric.Field.Measurable
public import LatticeProb.LQG.Metric.Blueprint.LMResults
public import LatticeProb.LQG.Metric.Papers.LM.L3_4M6
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LatticeProb.LQG.Metric.Papers.DFGPS.P4_1StepCross
public import LatticeProb.LQG.Metric.Metric.WeylScaling
public import LatticeProb.LQG.Metric.Field.CircleAvgLaw
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.OneScale.CanonicalH
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.OneScale.Smoothing

@[expose] public section




 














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
