/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module QuantumZipper.Proofs.LQG.WedgeCanonical4 at commit fdb5cad; only the module paths of local imports are changed; deprecated names are replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.BoundaryExistence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodSample
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSampleKolmogorov
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleMeanValue
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.Measurability
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceAS
public import Mathlib.Logic.Equiv.List
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaOffsets
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LocalRule
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaLogSing
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.SmoothingConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm12.CharFun
public import LatticeProb.LQG.QuantumZipper.Field.CoordsFull
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.LinearAlgebra.Complex.Determinant
public import LatticeProb.LQG.QuantumZipper.Field.Sample
public import LatticeProb.LQG.QuantumZipper.Common.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsets
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Basic.Real.Pointwise
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FractionalMoments
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasurable
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.TietzeExtension
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LogSingularity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeTranslation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodMeasurableReg
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceVague
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence
public import LatticeProb.LQG.QuantumZipper.LQG.WedgeProcess
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsetsModulus
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.CameronMartin
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSample
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FiniteArea
public import LatticeProb.LQG.QuantumZipper.Proofs.NonVacuity

@[expose] public section

/-!
# M4-A5-WEDGE (TASKS R23): assembly of (a), (b), (c) from the two analytic inputs

* `continuous_wedgePath`, `ae_continuous_wedgeProcess`: the wedge radial path is continuous for
  continuous driving paths started at `0` (the two branches glue at `t = 0` because the
  backward path vanishes at its last zero; if the zero set is unbounded, `lastZero` is the junk
  value `0` and the backward path vanishes there too).
* `ae_qAreaMeasure_wedgeField_eq`: the local density rule `μ_W = e^{γ g} μ_X` of
  `WedgeCan.qAreaMeasure_wedgeField_eq` holds almost surely, together with the free-field inputs
  (no circle atoms, positivity) and continuity of the profile `g` on `ℍ`.
* `ae_hasAreaProfile_wedgeField_of`: R23 (a) from the two analytic inputs (finite area of
  `B(0,a) ∩ ℍ`, infinite total area), via `AreaProfile.hasAreaProfile_of`.
* `ae_wedge_canonical_spec_of_profile`: R23 (b) from (a) (`CanonicalGood.scaleParam_spec`,
  `CanonicalGood.canonical_spec`, `LogSingGood.wedgeRefGoodAS_holds`).
* `ae_unitArea_of_fieldLawFull_eq`: transfer of the event
  `IsLQGGood γ x ∧ μ_x(B(0,1) ∩ ℍ) = 1` through an identity of `fieldLawFull` laws (the event
  is a measurable function of `coordsFull`).

Source: Sheffield, *Conformal weldings of random surfaces* (arXiv:1012.4797), §1.6, p. 21
("a finite amount of µ_h mass in each bounded neighborhood of 0 and an infinite amount in each
neighborhood of ∞", and the normalization `µ_h(B₁(0) ∩ ℍ) = 1`). The assembly steps are
elementary (own arguments).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace QuantumZipper

namespace WedgeCan4

/-! ## 1. Continuity of the wedge radial path -/

/-- A continuous path with `g 0 = 0` vanishes at its last zero (also in the junk case of an
unbounded zero set, where `lastZero g = 0`). -/
theorem apply_lastZero_eq_zero {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) :
    g (lastZero g) = 0 := by
  unfold lastZero
  by_cases hb : BddAbove {s : ℝ | 0 ≤ s ∧ g s = 0}
  · have hc : IsClosed {s : ℝ | 0 ≤ s ∧ g s = 0} :=
      (isClosed_le continuous_const continuous_id).inter (isClosed_eq hg continuous_const)
    exact (hc.csSup_mem ⟨0, le_rfl, h0⟩ hb).2
  · rw [Real.sSup_of_not_bddAbove hb]; exact h0

/-- **The wedge radial path is continuous** for continuous driving paths started at `0`. -/
theorem continuous_wedgePath {α Q : ℝ} {b b' : ℝ≥0 → ℝ} (hb : Continuous b)
    (hb' : Continuous b') (h0 : b 0 = 0) (h0' : b' 0 = 0) :
    Continuous (wedgePath α Q b b') := by
  set Bt : ℝ → ℝ := fun s => Real.sqrt 2 * b' s.toNNReal - (α - Q) * s with hBt
  have hBtc : Continuous Bt :=
    (continuous_const.mul (hb'.comp continuous_real_toNNReal)).sub
      (continuous_const.mul continuous_id)
  have hBt0 : Bt 0 = 0 := by simp [hBt, h0']
  have hz : Bt (lastZero Bt) = 0 := apply_lastZero_eq_zero hBtc hBt0
  show Continuous fun t : ℝ => if 0 ≤ t then Real.sqrt 2 * b t.toNNReal + (α - Q) * t
    else Bt (-t + lastZero Bt)
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id ?_
  · exact (continuous_const.mul (hb.comp continuous_real_toNNReal)).add
      (continuous_const.mul continuous_id)
  · exact hBtc.comp (continuous_neg.add continuous_const)
  · intro t ht
    have ht' : t = 0 := ht.symm
    subst ht'
    simp [h0, hz]

/-- **A wedge radial process has a.s. continuous paths.** -/
theorem ae_continuous_wedgeProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α Q : ℝ}
    {A : ℝ → Ω → ℝ} (hA : IsWedgeProcess α Q A P) : ∀ᵐ ω ∂P, Continuous fun t => A t ω := by
  obtain ⟨B, B', hB, hB', -, hAe⟩ := hA
  filter_upwards [hB.cont, hB'.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    hB'.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h2 h3 h4
  have e : (fun t => A t ω) = wedgePath α Q (fun s => B s ω) (fun s => B' s ω) :=
    funext fun t => hAe ω t
  rw [e]
  exact continuous_wedgePath h1 h2 h3 h4

/-! ## 2. The density rule, almost surely -/

variable {γ α : ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  {X : Ω' → FieldSample} {A : ℝ → Ω' → ℝ}

/-! ## 2b. Input (i) reduces to the unit half-disc -/

/-! ## 3. Transfer of the unit-area event through `fieldLawFull` -/

section Transfer

open Factorization CoordsFull

end Transfer

/-! ## 4. (a), (b), (c) from the two analytic inputs -/

end WedgeCan4

end QuantumZipper
