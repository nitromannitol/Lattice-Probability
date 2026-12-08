module

public import Mathlib
public import LatticeProb.Gauss.GFF
public import LatticeProb.LQG.MeasureConstruction.LQGMeasure
public import LatticeProb.Topology.CrosscutsAndCutPoints.PlaneTopology
public import LatticeProb.LQG.MeasureConstruction.LQGMeasureInputs
public import LatticeProb.LQG.MeasureConstruction.LQGMeasureNonatomic
public import LatticeProb.LQG.MeasureConstruction.LQGMeasureNonatomicMassRescaled
public import LatticeProb.LQG.MeasureConstruction.LQGMeasureNonatomicMassTail
public import LatticeProb.LQG.MeasureConstruction.LQGMeasureFullSupport3

@[expose] public section

/-!
# Square positivity of the LQG measure

The statement of square positivity is defined here, and its proof from the three input binders (`hDG`, `hCC`, `hE`, the
literature inputs of module `LatticeProb.LQG.MeasureConstruction.LQGMeasureInputs`) is `lqgMeasureSquarePositiveLP_of_inputs`, through the
full-support statement `LQGMeasureFullSupportStmtLP` (module `LatticeProb.LQG.MeasureConstruction.LQGMeasureFullSupport3`).

* `LatticeProb.Topology.exists_isOpen_nonempty_subset_closedDyadicSquare`: every closed dyadic square contains a
  nonempty open set.
* `LatticeProb.LQG.LQGMeasureSquarePositiveLP`: the statement of square positivity of the LQG measure; a definition only.
* `LatticeProb.LQG.ae_pos_closedDyadicSquare_of_charges`: the elementary step: if almost
  surely `μ` charges every nonempty open set, then almost surely `μ(S) > 0` for every closed dyadic square `S`. No LQG input.
-/

open MeasureTheory Set Filter Topology Metric

universe u

namespace LatticeProb.Topology

/-- A closed dyadic square contains a nonempty open rectangle: the open product of the open intervals
`(j 2^{-n}, (j+1) 2^{-n})` and `(k 2^{-n}, (k+1) 2^{-n})`. -/
theorem exists_isOpen_nonempty_subset_closedDyadicSquare (n j k : ℤ) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ U ⊆ closedDyadicSquare n j k := by
  have hs : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have h1 : (j : ℝ) * 2 ^ (-n) < ((j : ℝ) + 1) * 2 ^ (-n) := by nlinarith
  have h2 : (k : ℝ) * 2 ^ (-n) < ((k : ℝ) + 1) * 2 ^ (-n) := by nlinarith
  refine ⟨Ioo ((j : ℝ) * 2 ^ (-n)) (((j : ℝ) + 1) * 2 ^ (-n)) ×ℂ
    Ioo ((k : ℝ) * 2 ^ (-n)) (((k : ℝ) + 1) * 2 ^ (-n)), ?_, ?_, ?_⟩
  · exact isOpen_Ioo.reProdIm isOpen_Ioo
  · exact Complex.reProdIm_nonempty.2 ⟨nonempty_Ioo.2 h1, nonempty_Ioo.2 h2⟩
  · exact (Complex.reProdIm_subset_iff).2
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

end LatticeProb.Topology

namespace LatticeProb.LQG

open LatticeProb.Gauss LatticeProb.Topology

/-- **Square positivity of the LQG measure**: for `0 < γ < 2` and `α₀ < Q`, on every
whole-plane GFF space in `Type u` and for every LQG measure `μ` of the field, almost surely every closed dyadic square has
positive mass. Proved from the inputs by `lqgMeasureSquarePositiveLP_of_inputs` (below). -/
def LQGMeasureSquarePositiveLP : Prop :=
  ∀ (γ α₀ : ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ S : Set ℂ, LatticeProb.Topology.IsClosedDyadicSquare S → ∀ᵐ ω ∂P, 0 < μ ω S

/-- Elementary step: if almost surely `μ` charges every nonempty
open set, then almost surely `μ(closedDyadicSquare n j k) > 0`. The closed square contains a nonempty open rectangle, and
the measure is monotone. No LQG input is used. -/
theorem ae_pos_closedDyadicSquare_of_charges {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Ω → Measure ℂ}
    (h : ∀ᵐ ω ∂P, ∀ U : Set ℂ, IsOpen U → U.Nonempty → 0 < μ ω U) (n j k : ℤ) :
    ∀ᵐ ω ∂P, 0 < μ ω (closedDyadicSquare n j k) := by
  obtain ⟨U, hUo, hUne, hUS⟩ := exists_isOpen_nonempty_subset_closedDyadicSquare n j k
  filter_upwards [h] with ω hω
  exact lt_of_lt_of_le (hω U hUo hUne) (measure_mono hUS)

/-- The elementary step for a set `S` that is a closed dyadic square (`LatticeProb.Topology.IsClosedDyadicSquare`). -/
theorem ae_pos_isClosedDyadicSquare_of_charges {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Ω → Measure ℂ}
    (h : ∀ᵐ ω ∂P, ∀ U : Set ℂ, IsOpen U → U.Nonempty → 0 < μ ω U) {S : Set ℂ}
    (hS : LatticeProb.Topology.IsClosedDyadicSquare S) : ∀ᵐ ω ∂P, 0 < μ ω S := by
  obtain ⟨n, j, k, rfl⟩ := hS
  exact ae_pos_closedDyadicSquare_of_charges h n j k

open LatticeProb.LQG.LQGMeasureNonatomicMass in
/-- **Square positivity from the literature inputs**, with the three binders `hDG`, `hCC`, `hE`. The scaled
multiscale step `WholePlaneScaledBallMassStepLP` and the non-atomicity `LQGMeasureNonatomicLP` are derived from the
binders by the proved lemmas `rescaledBallMassUniformStep_lp`, `wholePlaneScaledBallMassStep_of_uniform_lp`,
`circleAverageDyadicTailStep_lp` and `lqgMeasureNonatomic_lp`; the full-support statement `LQGMeasureFullSupportStmtLP` is `lqgMeasureFullSupportStmt_of_scaled_lp`; square positivity is the elementary step
`ae_pos_isClosedDyadicSquare_of_charges`. No hypothesis beyond the three binders. -/
theorem lqgMeasureSquarePositiveLP_of_inputs
    (hDG : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ) (hC : Ω → (ℂ → ℝ) → ℝ)
      (hcirc : Ω → ℝ → ℂ → ℝ), WholePlaneLQGBallMassBoundsLP P γ hC hcirc)
    (hCC : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ) (hC : Ω → (ℂ → ℝ) → ℝ)
      (hcirc : Ω → ℝ → ℂ → ℝ), LQGMeasureCoordChangeLP P γ 0 hC hcirc)
    (hE : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ α : ℝ) (hC : Ω → (ℂ → ℝ) → ℝ)
      (hcirc : Ω → ℝ → ℂ → ℝ), LQGMeasureExistenceLP P γ α hC hcirc) :
    LQGMeasureSquarePositiveLP.{u} := by
  intro γ α₀ hγ hγ2 hα Ω _ P hC hcirc μ hG hμ S hS
  have hS' : WholePlaneScaledBallMassStepLP.{u} :=
    wholePlaneScaledBallMassStep_of_uniform_lp (rescaledBallMassUniformStep_lp hDG hCC)
      circleAverageDyadicTailStep_lp
  have hFull : LQGMeasureFullSupportStmtLP.{u} :=
    lqgMeasureFullSupportStmt_of_scaled_lp hS' (fun Ω _ P γ hC hcirc => hE Ω P γ 0 hC hcirc)
      (lqgMeasureNonatomic_lp hDG hCC hE)
  exact ae_pos_isClosedDyadicSquare_of_charges (hFull γ α₀ hγ hγ2 hα Ω P hC hcirc μ hG hμ) hS

end LatticeProb.LQG
