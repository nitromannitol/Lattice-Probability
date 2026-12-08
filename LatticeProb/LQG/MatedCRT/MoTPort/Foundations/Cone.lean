/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.MoTPort.Foundations.Cone at commit fdb5cad; only the module paths of local imports are changed, deprecated names are replaced and a deprecated import is replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
/- Provenance: ported from an earlier mating-of-trees formalization; only imports and namespace names were changed. -/
module

public import LatticeProb.LQG.MatedCRT.MoTPort.Foundations.ConeArea
public import LatticeProb.LQG.MatedCRT.MoTPort.Foundations.Params
public import LatticeProb.LQG.QuantumZipper.LQG.WedgeProcess
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence
public import LatticeProb.LQG.QuantumZipper.Field.CoordsFull
public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
public import LatticeProb.LQG.Metric.Field.ExistGFF
public import LatticeProb.LQG.Metric.Blueprint.M2Defs
public import LatticeProb.LQG.Metric.Statement.LQGMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import LatticeProb.LQG.Metric.Blueprint.LMResults
public import LatticeProb.LQG.Metric.Field.ZeroBoundary
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import LatticeProb.LQG.Metric.Blueprint.DFGPSEstimates
public import LatticeProb.LQG.Metric.Blueprint.CONFDefs
public import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoDegree
public import LatticeProb.LQG.Metric.Papers.GM.S2.TightLaw
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Moments.Variance
public import LatticeProb.LQG.Metric.Field.Measurable
public import LatticeProb.LQG.Metric.Metric.Internal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LatticeProb.LQG.Metric.Metric.Geodesic
public import LatticeProb.LQG.Metric.Metric.InternalC
public import LatticeProb.LQG.Metric.Statement.Metric
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.Measurability
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.EReal.Lemmas
public import LatticeProb.LQG.Metric.Metric.InternalLimitC
public import LatticeProb.LQG.Metric.Papers.GM.S2.SpatialIndepCirc
public import LatticeProb.LQG.Metric.Field.CircleAvgRate
public import LatticeProb.LQG.Metric.Field.GFFLaw
public import LatticeProb.LQG.Metric.Papers.DFGPS.Nodes
public import LatticeProb.LQG.Metric.Metric.LengthSpace
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import LatticeProb.LQG.Metric.Papers.GM.S1.Dilate
public import LatticeProb.LQG.Metric.Papers.GM.S3.DeterministicScale
public import LatticeProb.LQG.Metric.Field.ZeroBoundaryAffine
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import LatticeProb.LQG.Metric.Field.MeasurableAvg
public import LatticeProb.LQG.Metric.Field.MarkovExt
public import LatticeProb.LQG.QuantumZipper.GFF.Kernels
public import LatticeProb.LQG.QuantumZipper.Field.Sample
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux1
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.MapComap
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux2
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.Polar
public import LatticeProb.LQG.Metric.Field.ZeroBoundaryExt
public import LatticeProb.LQG.Metric.Statement.LFPP
public import LatticeProb.LQG.Metric.LFPP.DistOn
public import LatticeProb.LQG.Metric.Papers.DDDF.LenBasic
public import Mathlib.MeasureTheory.Measure.Prod
public import LatticeProb.LQG.Metric.Field.WhiteNoiseCont
public import LatticeProb.LQG.Metric.Field.WhiteNoiseKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Finset.Basic
public import LatticeProb.LQG.Metric.Field.HeatMollifyVar
public import LatticeProb.LQG.Metric.Field.HeatMollifyCont
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CoordRegKolm
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.KolmN
public import LatticeProb.LQG.Metric.Metric.WeylBasic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import LatticeProb.LQG.Metric.LFPP.PathOps
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import LatticeProb.LQG.Metric.LFPP.PathPiece
public import LatticeProb.LQG.Metric.Field.GFFInvariance
public import LatticeProb.LQG.Metric.Field.CircleAvgAffine
public import LatticeProb.LQG.Metric.Metric.WeylLQG
public import LatticeProb.LQG.Metric.Metric.InternalOps
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ConditionalProbability
public import LatticeProb.LQG.Metric.Statement.GFF
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import LatticeProb.LQG.Metric.Field.HeatKernelSquareGreen6
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence.GaussianSeries
public import Mathlib.Probability.Moments.Covariance
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSampleKolmogorov
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
public import LatticeProb.LQG.Metric.Field.GreenSquare2
public import LatticeProb.LQG.Metric.Papers.DDDF.P29Second
public import LatticeProb.LQG.Metric.Field.HeatKernelSquareTheta
public import LatticeProb.LQG.Metric.Field.KilledHeatBound
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.L2Space
public import LatticeProb.LQG.Metric.Gaussian.FerniqueDZZ
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_1RadialMain
public import LatticeProb.LQG.Metric.Papers.GM.S1.FieldAux
public import Mathlib.MeasureTheory.Integral.Indicator
public import LatticeProb.LQG.QuantumZipper.Proofs.NonVacuity
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17Core2H

@[expose] public section

/-!
# Quantum cones (DMS Def 4.10)

DMS (arXiv:1409.7055v4) Def `def::quantum_cone` (L2198–2201): for `α < Q`, the
`α`-quantum cone is the field `h` on `ℂ` whose average on `∂B(0,e^{-s})` is `A_s`, with `A_s` as
in Def 4.5 (L2071) "except with `B_{2s}` and `B̂_{2s}` replaced by `B_s` and `B̂_s`", and whose
lateral part (projection onto `H₂(ℂ)`, Lemma `lem::c_spaces_orthogonal` L2187) is that of a
whole-plane GFF. Weight `W = 2γ(Q − α)` (Table 1.2, DMS (1.?) `eqn::quantum_cone_weight`; our
`coneAlpha γ W = Q − W/(2γ)`, Params.lean).

* `conePath α Q b b'` is a thin layer over QuantumZipper's `wedgePath` (QZ/LQG/WedgeProcess.lean)
  by Brownian scaling: `wedgePath (Q + 2(α−Q)) Q (b(2·)/√2) (b'(2·)/√2) (t/2)`. In QZ's convention
  (`t = −log|z|`, circle average at radius `e^{-t}` equal to `Q t + A_t`) it is `b_t + (α−Q)t` for
  `t ≥ 0` (`conePath_of_nonneg`; so `Q t + A_t = b_t + α t`, DMS's `B_s + αs`) and the
  last-zero-normalized path `b'_s + (Q−α)s` for `t < 0` (`conePath_of_neg`).
* `IsConeProcess` copies the shape of QZ's `IsWedgeProcess`; `isWedgeProcess_of_isConeProcess`:
  a cone process run at twice the speed is a QZ wedge process with `α' = Q + 2(α−Q)` (mathlib
  `IsBrownianReal.smul`).
* `coneField y A Q = y + (Q(−log|·|) + A_{−log|·|})` (the `Field` analogue of QZ `wedgeField`).
* `IsQuantumCone γ W Y P`: the law of `Y` up to dilation and rotation (`surfLawC`, ConeArea.lean)
  is that of `coneField (lateralPartC X) A Q` with `X` a whole-plane GFF (LM `IsWholePlaneGFF`)
  and `A` an independent cone process. The same canonicalization makes DMS's choice of embedding
  (circle-average embedding) irrelevant, exactly as for QZ's `IsQuantumWedge`.
* `exists_isQuantumCone`: for every `W > 0` there is a quantum cone, given the open node C.meas
  (`ConeRefMeas`, needed for the measurability guards of `IsQuantumCone`) (construction as in
  WedgeExist.lean / QZ `NonVacuity`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Pointwise

namespace MatedCRTHarmonic.MoTPort

open QuantumZipper LQGMetric

/-- the cone radial path (DMS Def 4.10: Def 4.5 with `B_{2s}` replaced by `B_s`), QZ convention:
`QZ.wedgePath` of the Brownian-rescaled paths, run at half speed -/
def conePath (α Q : ℝ) (b b' : ℝ≥0 → ℝ) : ℝ → ℝ :=
  fun t => wedgePath (Q + 2 * (α - Q)) Q (fun s => (√2)⁻¹ * b (2 * s))
    (fun s => (√2)⁻¹ * b' (2 * s)) (t / 2)

/-- the `∞`-side path `b'_s − (α−Q)s` of the cone, before the last-zero shift -/
def coneTail (α Q : ℝ) (b' : ℝ≥0 → ℝ) : ℝ → ℝ := fun s => b' s.toNNReal - (α - Q) * s

/-- `A` is the radial process of an `α`-quantum cone: `conePath` of two independent standard
Brownian motions (shape of QZ `IsWedgeProcess`) -/
def IsConeProcess {Ω : Type*} [MeasurableSpace Ω] (α Q : ℝ) (A : ℝ → Ω → ℝ) (P : Measure Ω) :
    Prop :=
  ∃ B B' : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧ IsBrownianReal B' P ∧
    IndepFun (pathOf B) (pathOf B') P ∧
    ∀ ω t, A t ω = conePath α Q (fun s => B s ω) (fun s => B' s ω) t

/-- the cone field on `ℂ`: `y + Q(−log|·|) + A_{−log|·|}` (the `Field` analogue of QZ `wedgeField`) -/
def coneField (y : Field) (A : ℝ → ℝ) (Q : ℝ) : Field :=
  y + ofFunC fun z => Q * (-Real.log ‖z‖) + A (-Real.log ‖z‖)

namespace Cone

lemma two_mul_toNNReal (s : ℝ) : (2 : ℝ≥0) * s.toNNReal = (2 * s).toNNReal := by
  rw [Real.toNNReal_mul zero_le_two]; simp

lemma two_mul_toNNReal_half (t : ℝ) : (2 : ℝ≥0) * (t / 2).toNNReal = t.toNNReal := by
  rw [two_mul_toNNReal]; congr 1; ring

/-- for `t ≥ 0` (inside the unit disc): `A_t = b_t + (α − Q) t` -/
theorem conePath_of_nonneg (α Q : ℝ) (b b' : ℝ≥0 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    conePath α Q b b' t = b t.toNNReal + (α - Q) * t := by
  have ht2 : 0 ≤ t / 2 := by positivity
  simp only [conePath, wedgePath, ite_eq_left ht2, two_mul_toNNReal_half]
  have : Real.sqrt 2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [← mul_assoc, this, one_mul]; ring

/-- the rescaled tail used by `wedgePath` is `coneTail` at twice the time -/
lemma wedgeTail_eq (α Q : ℝ) (b' : ℝ≥0 → ℝ) :
    (fun s : ℝ => Real.sqrt 2 * ((√2)⁻¹ * b' (2 * s.toNNReal)) - (Q + 2 * (α - Q) - Q) * s) =
      fun s => coneTail α Q b' (2 * s) := by
  funext s
  have : Real.sqrt 2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [← mul_assoc, this, one_mul, two_mul_toNNReal, coneTail]; ring

lemma lastZero_comp_two_mul (C : ℝ → ℝ) :
    lastZero (fun s => C (2 * s)) = lastZero C / 2 := by
  unfold lastZero
  have e : {s : ℝ | 0 ≤ s ∧ C (2 * s) = 0} = (2⁻¹ : ℝ) • {u : ℝ | 0 ≤ u ∧ C u = 0} := by
    ext s
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
    simp only [Set.mem_ofPred_eq, inv_inv, smul_eq_mul]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by positivity, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  rw [e, Real.sSup_smul_of_nonneg (by norm_num), smul_eq_mul]; ring

/-- for `t < 0` (outside the unit disc): `A_t = C(−t + s₀)` with `C_s = b'_s + (Q − α)s` and `s₀`
the last zero of `C` (DMS Def 4.10 with Def 4.5: the conditioned side, realized after the last
zero as in QZ `wedgePath`) -/
theorem conePath_of_neg (α Q : ℝ) (b b' : ℝ≥0 → ℝ) {t : ℝ} (ht : t < 0) :
    conePath α Q b b' t =
      coneTail α Q b' (-t + lastZero (coneTail α Q b')) := by
  have ht2 : ¬ 0 ≤ t / 2 := by intro h; linarith
  simp only [conePath, wedgePath, ite_eq_right ht2]
  rw [wedgeTail_eq, lastZero_comp_two_mul]
  have key := congrFun (wedgeTail_eq α Q b') (-(t / 2) + lastZero (coneTail α Q b') / 2)
  rw [key]
  congr 1; ring

/-! ## Cone processes are wedge processes at twice the speed (Brownian scaling) -/

lemma measurable_scaleTwo :
    Measurable fun (p : ℝ≥0 → ℝ) (s : ℝ≥0) => (√2)⁻¹ * p (2 * s) :=
  measurable_pi_iff.mpr fun s => (measurable_pi_apply (2 * s)).const_mul _

lemma isBrownianReal_scaleTwo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianReal (fun s ω => (√2)⁻¹ * B (2 * s) ω) P := by
  have := hB.smul (c := 2) two_ne_zero
  simpa using this

/-- **Brownian scaling**: `t ↦ A_{2t}` of a cone process is QZ's wedge process with
`α' = Q + 2(α − Q)` (so all a.s. path facts of `QZ.IsWedgeProcess` transfer to cones) -/
theorem isWedgeProcess_of_isConeProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α Q : ℝ} {A : ℝ → Ω → ℝ} (hA : IsConeProcess α Q A P) :
    IsWedgeProcess (Q + 2 * (α - Q)) Q (fun t ω => A (2 * t) ω) P := by
  obtain ⟨B, B', hB, hB', hI, hA⟩ := hA
  refine ⟨fun s ω => (√2)⁻¹ * B (2 * s) ω, fun s ω => (√2)⁻¹ * B' (2 * s) ω,
    isBrownianReal_scaleTwo hB, isBrownianReal_scaleTwo hB', ?_, fun ω t => ?_⟩
  · exact hI.comp measurable_scaleTwo measurable_scaleTwo
  · show A (2 * t) ω = _
    rw [hA, conePath, mul_div_cancel_left₀ t two_ne_zero]

/-! ## Existence -/

end Cone

end MatedCRTHarmonic.MoTPort
