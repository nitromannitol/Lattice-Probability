/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.PfeAxioms.LocalObservableFiniteMeasurable at commit fdb5cad; only the module paths of local imports are changed, and deprecated names are replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.PathInfimum.PathInf
import LatticeProb.LQG.Supercritical.Uniqueness.B2.LscTop.Metrizable
import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI2
import LatticeProb.LQG.Metric.Metric.Internal
import LatticeProb.LQG.Supercritical.Uniqueness.Support.LSCMetricLowerSemicontinuous
import Mathlib.Topology.Semicontinuity.Basic
import LatticeProb.LQG.Supercritical.Uniqueness.B2.LscTop.Limits
import LatticeProb.LQG.Metric.Metric.InternalOps
import LatticeProb.LQG.Metric.Topo.Shortcut
import LatticeProb.LQG.Metric.Metric.CurveLength
import LatticeProb.LQG.Metric.Metric.WeylConcat
import LatticeProb.LQG.Metric.Metric.CurveNatural
import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.IsLFPPExponent
import LatticeProb.LQG.Metric.Papers.LM.T1_7G2
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.PlanarSeparation.PathHit
import LatticeProb.LQG.Supercritical.Uniqueness.B2.PfeWeyl.LFPPWeyl
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.TwoScale.S36.EProjection
import Mathlib.Data.List.ChainOfFn
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Objects.CorrectedEvent.EventPredicate
import LatticeProb.LQG.Metric.Topo.RectMeet
import LatticeProb.LQG.Metric.Topo.CrosscutRadial
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import LatticeProb.LQG.Metric.Metric.Geodesic
import LatticeProb.LQG.Metric.Topo.Disconnect
import Mathlib.Order.Interval.Set.Union
import LatticeProb.LQG.Metric.Topo.RectCross
import LatticeProb.LQG.Metric.Field.CameronMartin
import LatticeProb.LQG.Metric.Blueprint.M2Defs
import LatticeProb.LQG.Metric.Papers.GM.S6.GeodSelN
import LatticeProb.LQG.Metric.Field.CircleAvgGauss
import LatticeProb.LQG.Metric.Field.MeasurableAvg
import LatticeProb.LQG.Supercritical.Uniqueness.NV1Evidence
import LatticeProb.LQG.Metric.Metric.WeylScaling
import LatticeProb.LQG.Metric.Field.CircleAvgLaw
import LatticeProb.LQG.Metric.Field.Measurable
import LatticeProb.LQG.Metric.Papers.GM.S1.Subseq
import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.WeylScale
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.Barrier.Barrier
import LatticeProb.LQG.Metric.Field.CircleAvgProc
import LatticeProb.LQG.Metric.Field.CircleAvgRate
import LatticeProb.LQG.Supercritical.Uniqueness.SLUMetricAPI
import Mathlib
import LatticeProb.LQG.Supercritical.Uniqueness.B2.Iface.Statements
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import LatticeProb.LQG.Metric.Papers.LM.T1_7N1
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.CountableBase.Annulus
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.EqualNormalizer.AroundLocality
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.TwoScale.Consolidated.RationalAround
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import LatticeProb.LQG.Metric.Field.CircleAvgBridge
import LatticeProb.LQG.Metric.Field.CircleAvgCont
import LatticeProb.LQG.Metric.Field.CircleAvgPairing
import LatticeProb.LQG.Metric.LFPP.WeylField
import LatticeProb.LQG.Metric.Meas.UM
import LatticeProb.LQG.Metric.Field.StandardBorelRange
import LatticeProb.LQG.Metric.Papers.LM.L3_1N2P3
import LatticeProb.LQG.Metric.Field.GermSplitA
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.InternalMetrics.InternalOfInternal
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.LocalEvents.LocalEventToolkit
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import LatticeProb.LQG.Metric.Field.CircleAvgGP
import Mathlib.Algebra.Order.Round
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Positivity.Witnesses.AX9
import LatticeProb.LQG.Metric.Papers.CONF.S3L35
import Mathlib.Analysis.Convex.PathConnected
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.FieldTranslations
import LatticeProb.LQG.Metric.Blueprint.LMResults
import LatticeProb.LQG.Metric.Papers.LM.L3_4M6
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LatticeProb.LQG.Metric.Papers.DFGPS.P4_1StepCross
import LatticeProb.LQG.Metric.Prob.PolishContinuousMap
import LatticeProb.LQG.Metric.Papers.GM.S3.GoodAnnulus
import LatticeProb.LQG.Metric.Papers.GM.S5.Prop43bInv
import LatticeProb.LQG.Metric.Papers.GM.S5.Prop43Out
import LatticeProb.LQG.Supercritical.Uniqueness.B2.PfeWeyl.NormalizedLFPP
import LatticeProb.LQG.Metric.LFPP.Length
import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Positivity.Witnesses.AX3
import LatticeProb.LQG.Metric.LFPP.WeylUpper
import LatticeProb.LQG.Metric.Papers.DDDF.RSWPath
import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17CoreB

 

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
