/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module QuantumZipper.Proofs.Zipper.WedgeLawRef at commit fdb5cad; only the module paths of local imports are changed; deprecated names are replaced.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsets
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Basic.Real.Pointwise
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LocalRule
public import LatticeProb.LQG.QuantumZipper.LQG.Local
public import LatticeProb.LQG.QuantumZipper.Field.CoordsFull
public import LatticeProb.LQG.QuantumZipper.LQG.Measures
public import LatticeProb.LQG.QuantumZipper.GFF.Defs
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.Measurability
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Logic.Equiv.List
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.BoundaryExistence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceAS
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodMeasurableReg
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaExistenceVague
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.Basic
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
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasND
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeTranslation
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeMeasurable
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence
public import LatticeProb.LQG.QuantumZipper.LQG.WedgeProcess
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMExistence
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeCanonical4
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FractionalMoments
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.GoodSample
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularClosure
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSampleKolmogorov
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Admissible
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.LogSingularity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaOffsets
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AllOffsetsModulus
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleMeanValue
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleContinuity
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.CircleFubini
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.SmoothingConvergence
public import LatticeProb.LQG.QuantumZipper.Proofs.Thm12.CharFun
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
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.BMLLN
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.Polar
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.RealDeriv
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.DualNorm
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.WedgeRestriction
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import LatticeProb.LQG.QuantumZipper.GFF.Kernels
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux1
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.MapComap
public import LatticeProb.LQG.Dimension.LFPP.CouplingAux2
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AtomlessUncond
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.AreaLogSing
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.SetAlgebra
public import LatticeProb.LQG.QuantumZipper.Proofs.Section5.Prop16MeasArea
public import LatticeProb.LQG.QuantumZipper.Proofs.Probability.CameronMartin
public import LatticeProb.LQG.QuantumZipper.Proofs.NonVacuity
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.FiniteArea
public import LatticeProb.LQG.QuantumZipper.Proofs.LQG.RegularSample
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.MixedLocal
public import LatticeProb.LQG.QuantumZipper.Proofs.GFF.K3.HalfDiscMarkov

@[expose] public section

/-!
# WEDGE-LAW (1): the reference law of a quantum wedge does not depend on the witness

`Prop16Asm.RefWedgeLawUnique γ α`: for two reference tuples `(X, A)` on `(Ω, P)` and `(X', A')`
on `(Ω', P')` (free field modulo constants, independent `α`-wedge radial process), the reference
fields `canonical γ (h† + Q(−log|·|) + A_{−log|·|})` have the same `fieldLawFull H` law.
In the paper this is implicit in the definition of the wedge (Sheffield, arXiv:1012.4797,
§1.6, (1.10); Duplantier–Miller–Sheffield, arXiv:1409.7055, Def. 4.5: the wedge is *defined* by
the law of this construction). The Lean proof, for `0 < γ < 2`, `α < Q`:

1. **Canonical data from coordinates.** On the a.s. good event (`LogSingGood.wedgeRefGoodAS_holds`)
   the data of `canonical γ W` is `Dγ (coordsFull W)` for a fixed measurable `Dγ`
   (`WedgeMeas.canonical_eq_resc`, `WedgeMeas.scaleG_coords`).
2. **Coordinates from (lateral Gaussian family, radial path).** A.s.
   `coordsFull W = Φ (L, A)` where `L n = X(fcN n) − X(radSmear (fcN n))` is a countable family
   of balanced Gaussian differences (`WedgeTK.latCoords_X_ae`) and `A` is the (a.s. continuous)
   radial path, read through the measurable dyadic extension `extP` (own elementary device).
3. **Laws.** `L` and `A` are independent (functions of `X` and of `A`); the law of `L` is fixed by
   its covariances (`WedgeRes.map_gaussFam_eq₂`: finite-dimensional distributions determine the
   law, Kallenberg, *Foundations of Modern Probability*, 2nd ed., Prop. 3.2 / Thm. 6.16, used
   through mathlib's projective-limit uniqueness); the law of `A` is the image of two independent
   Brownian path laws (`WedgeRes.map_path_eq`) under `wedgePath`, measurable on pairs of
   continuous paths (`WedgeMeas.measurable_wedgePath_joint`).

Own bookkeeping on top of the cited project results (the law identities are the standard
"finite-dimensional distributions determine the law" and "independence gives the product law").
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace QuantumZipper

namespace WedgeLaw

open CoordsFull

/-! ## 1. A measurable continuous extension of a path from dyadic points -/

/-- The path `a` read at the dyadic roundings `dyadicRound k t → t`. Equal to `a` for
continuous `a`, and jointly measurable in `(a, t)` for the product σ-algebra on paths. -/
def extP (a : ℝ → ℝ) (t : ℝ) : ℝ := limUnder atTop fun k : ℕ => a (dyadicRound k t)

theorem measurable_extP : Measurable fun p : (ℝ → ℝ) × ℝ => extP p.1 p.2 := by
  have hk : ∀ k : ℕ, Measurable fun p : (ℝ → ℝ) × ℝ => p.1 (dyadicRound k p.2) := by
    intro k
    have hg : Measurable fun q : (ℝ → ℝ) × ℤ => q.1 ((q.2 : ℝ) / (2 : ℝ) ^ k) :=
      measurable_from_prod_countable_left fun m => by
        exact measurable_pi_apply ((m : ℝ) / (2 : ℝ) ^ k)
    have hfl : Measurable fun t : ℝ => ⌊(2 : ℝ) ^ k * t⌋ :=
      Measurable.floor (measurable_id.const_mul ((2 : ℝ) ^ k))
    exact hg.comp (measurable_fst.prodMk (hfl.comp measurable_snd))
  exact (StronglyMeasurable.limUnder fun k => (hk k).stronglyMeasurable).measurable

theorem extP_of_continuous {a : ℝ → ℝ} (ha : Continuous a) : extP a = a := by
  funext t
  exact ((ha.tendsto t).comp (GoodMeas.tendsto_dyadicRound' t)).limUnder_eq

/-! ## 2. The coordinate map `Φ` and the canonical data map `Dγ` -/

/-! ## 3. Per-witness representation -/

/-- The radial path. -/
def pathA {Ω : Type*} (A : ℝ → Ω → ℝ) (ω : Ω) : ℝ → ℝ := fun t => A t ω

/-- Pairs of continuous paths (the natural domain of `wedgePath`). -/
abbrev CPair : Type := {q : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) // Continuous q.1 ∧ Continuous q.2}

/-- The wedge path of a pair of continuous paths. -/
def wS (α Q : ℝ) (q : CPair) : ℝ → ℝ := wedgePath α Q q.1.1 q.1.2

theorem measurable_wS (α Q : ℝ) : Measurable (wS α Q) := by
  have h := WedgeMeas.measurable_wedgePath_joint (Ω := CPair) α Q
    (B := fun s q => q.1.1 s) (B' := fun s q => q.1.2 s) (fun q => q.2.1) (fun q => q.2.2)
    (fun s => (measurable_pi_apply s).comp (measurable_fst.comp measurable_subtype_coe))
    (fun s => (measurable_pi_apply s).comp (measurable_snd.comp measurable_subtype_coe))
  exact measurable_pi_iff.2 fun t => h.comp (measurable_id.prodMk measurable_const)

section Witness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A measurable reading of the radial path through a pair of continuous Brownian paths. -/
theorem exists_path_rep {A : ℝ → Ω → ℝ} {α Q : ℝ} (hA : IsWedgeProcess α Q A P) :
    ∃ ι : Ω → CPair, Measurable ι ∧ (pathA A =ᵐ[P] wS α Q ∘ ι) ∧
      ∃ B B' : ℝ≥0 → Ω → ℝ, IsPreBrownianReal B P ∧ IsPreBrownianReal B' P ∧
        Measurable (fun ω s => B s ω) ∧ Measurable (fun ω s => B' s ω) ∧
        IndepFun (fun ω s => B s ω) (fun ω s => B' s ω) P ∧
        ∀ ω, (ι ω).1 = ((fun s => B s ω), (fun s => B' s ω)) := by
  obtain ⟨B, B', hB, hB', hind, hAB⟩ := hA
  obtain ⟨Bt, hBtm, hBtc, hBtB⟩ := WedgeRes.exists_good_version hB
  obtain ⟨Bt', hBtm', hBtc', hBtB'⟩ := WedgeRes.exists_good_version hB'
  have hpm : Measurable fun ω s => Bt s ω :=
    measurable_pi_iff.2 fun s => hBtm.comp (measurable_const.prodMk measurable_id)
  have hpm' : Measurable fun ω s => Bt' s ω :=
    measurable_pi_iff.2 fun s => hBtm'.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun ω => ⟨((fun s => Bt s ω), (fun s => Bt' s ω)), hBtc ω, hBtc' ω⟩,
    (hpm.prodMk hpm').subtype_mk, ?_, Bt, Bt', ?_, ?_, hpm, hpm', ?_, fun ω => rfl⟩
  · filter_upwards [hBtB, hBtB'] with ω h1 h2
    funext t
    have e1 : (fun s => B s ω) = fun s => Bt s ω := funext fun s => (h1 s).symm
    have e2 : (fun s => B' s ω) = fun s => Bt' s ω := funext fun s => (h2 s).symm
    show A t ω = wedgePath α Q (fun s => Bt s ω) (fun s => Bt' s ω) t
    rw [hAB ω t, e1, e2]
  · exact hB.toIsPreBrownianReal.congr fun s => (hBtB.mono fun ω h => (h s).symm)
  · exact hB'.toIsPreBrownianReal.congr fun s => (hBtB'.mono fun ω h => (h s).symm)
  · exact hind.congr (hBtB.mono fun ω h => funext fun s => (h s).symm)
      (hBtB'.mono fun ω h => funext fun s => (h s).symm)

theorem aemeasurable_pathA {A : ℝ → Ω → ℝ} {α Q : ℝ} (hA : IsWedgeProcess α Q A P) :
    AEMeasurable (pathA A) P := by
  obtain ⟨ι, hι, hae, -⟩ := exists_path_rep hA
  exact ((measurable_wS α Q).comp hι).aemeasurable.congr hae.symm

end Witness

/-! ## 4. Cross-witness law identities -/

section Cross

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

end Cross

end WedgeLaw

end QuantumZipper
