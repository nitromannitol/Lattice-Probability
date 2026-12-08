/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.PfeAxioms.LocalObservableFiniteMeasurable at commit fdb5cad; only the module paths of local imports are changed, and deprecated names are replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.PathInfimum.PathInf
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.LscTop.Metrizable
public import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI2
public import LatticeProb.LQG.Metric.Metric.Internal
public import LatticeProb.LQG.Supercritical.Uniqueness.Support.LSCMetricLowerSemicontinuous
public import Mathlib.Topology.Semicontinuity.Basic
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.LscTop.Limits
public import LatticeProb.LQG.Metric.Metric.InternalOps
public import LatticeProb.LQG.Metric.Topo.Shortcut
public import LatticeProb.LQG.Metric.Metric.CurveLength
public import LatticeProb.LQG.Metric.Metric.WeylConcat
public import LatticeProb.LQG.Metric.Metric.CurveNatural
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.IsLFPPExponent
public import LatticeProb.LQG.Metric.Papers.LM.T1_7G2
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.PlanarSeparation.PathHit
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.PfeWeyl.LFPPWeyl
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.TwoScale.S36.EProjection
public import Mathlib.Data.List.ChainOfFn
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Objects.CorrectedEvent.EventPredicate
public import LatticeProb.LQG.Metric.Topo.RectMeet
public import LatticeProb.LQG.Metric.Topo.CrosscutRadial
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import LatticeProb.LQG.Metric.Metric.Geodesic
public import LatticeProb.LQG.Metric.Topo.Disconnect
public import Mathlib.Order.Interval.Set.Union
public import LatticeProb.LQG.Metric.Topo.RectCross
public import LatticeProb.LQG.Metric.Field.CameronMartin
public import LatticeProb.LQG.Metric.Blueprint.M2Defs
public import LatticeProb.LQG.Metric.Papers.GM.S6.GeodSelN
public import LatticeProb.LQG.Metric.Field.CircleAvgGauss
public import LatticeProb.LQG.Metric.Field.MeasurableAvg
public import LatticeProb.LQG.Supercritical.Uniqueness.NV1Evidence
public import LatticeProb.LQG.Metric.Metric.WeylScaling
public import LatticeProb.LQG.Metric.Field.CircleAvgLaw
public import LatticeProb.LQG.Metric.Field.Measurable
public import LatticeProb.LQG.Metric.Papers.GM.S1.Subseq
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.WeylScale
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.Barrier.Barrier
public import LatticeProb.LQG.Metric.Field.CircleAvgProc
public import LatticeProb.LQG.Metric.Field.CircleAvgRate
public import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI
public import Mathlib
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.Iface.Statements
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import LatticeProb.LQG.Metric.Papers.LM.T1_7N1
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.CountableBase.Annulus
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.EqualNormalizer.AroundLocality
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.TwoScale.Consolidated.RationalAround
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LatticeProb.LQG.Metric.Field.CircleAvgBridge
public import LatticeProb.LQG.Metric.Field.CircleAvgCont
public import LatticeProb.LQG.Metric.Field.CircleAvgPairing
public import LatticeProb.LQG.Metric.LFPP.WeylField
public import LatticeProb.LQG.Metric.Meas.UM
public import LatticeProb.LQG.Metric.Field.StandardBorelRange
public import LatticeProb.LQG.Metric.Papers.LM.L3_1N2P3
public import LatticeProb.LQG.Metric.Field.GermSplitA
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.InternalMetrics.InternalOfInternal
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.LocalEvents.LocalEventToolkit
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import LatticeProb.LQG.Metric.Field.CircleAvgGP
public import Mathlib.Algebra.Order.Round
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Positivity.Witnesses.AX9
public import LatticeProb.LQG.Metric.Papers.CONF.S3L35
public import Mathlib.Analysis.Convex.PathConnected
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.FieldTranslations
public import LatticeProb.LQG.Metric.Blueprint.LMResults
public import LatticeProb.LQG.Metric.Papers.LM.L3_4M6
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LatticeProb.LQG.Metric.Papers.DFGPS.P4_1StepCross
public import LatticeProb.LQG.Metric.Prob.PolishContinuousMap
public import LatticeProb.LQG.Metric.Papers.GM.S3.GoodAnnulus
public import LatticeProb.LQG.Metric.Papers.GM.S5.Prop43bInv
public import LatticeProb.LQG.Metric.Papers.GM.S5.Prop43Out
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.PfeWeyl.NormalizedLFPP
public import LatticeProb.LQG.Metric.LFPP.Length
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Positivity.Witnesses.AX3
public import LatticeProb.LQG.Metric.LFPP.WeylUpper
public import LatticeProb.LQG.Metric.Papers.DDDF.RSWPath
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17CoreB

@[expose] public section

 

set_option autoImplicit false
noncomputable section

open MeasureTheory
open LQGMetric LQGMetric.DFGPS.L217

namespace SupercriticalLQGUniqueness.B2.PfeAxioms

theorem measurable_normalizedLFPPMetric_comp
    {Ω : Type} [MeasurableSpace Ω]
    (ξ : ℝ) (a : Set.Ioi (0 : ℝ))
    {X : Ω → C(ℂ, ℝ)} (hX : ∀ z, Measurable fun ω => X ω z) :
    Measurable fun ω => PfeWeyl.normalizedLFPPMetric ξ a (X ω) := by
  let : MeasurableSpace LSCFun := borel LSCFun
  let : BorelSpace LSCFun := ⟨rfl⟩
  apply B2.LscTop.measurable_iff_toLSCFun.mpr
  have h := B2.LscTop.measurable_rescaledLFPPFun_comp ξ a hX
  convert h using 1
  funext ω
  apply Subtype.ext
  funext p
  exact PfeWeyl.normalizedLFPPMetric_toLSCFun ξ a (X ω) p

end SupercriticalLQGUniqueness.B2.PfeAxioms
