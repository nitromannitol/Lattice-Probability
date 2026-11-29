import LatticeProb.Walk.ReflectedGMS.GMS.Theorem116Statement
import LatticeProb.Topology.BrownianCurveLaws.TranslatedCurveLawContinuity
import LatticeProb.Walk.GraphClocks.CellConfigVisitPathLaw

/-!
# Gwynne–Miller–Sheffield, Theorem 3.10 — the statement

Source: E. Gwynne, J. Miller, S. Sheffield, *An invariance principle for ergodic scale-free random
environments*, arXiv:1807.07515, Theorem 3.10 (§3.3, "Convergence is uniform in the starting
point"). For `z ∈ ℂ` let `Y^z` be the simple random walk on `H` started from the cell `H_z`
containing `z`; let `Ŷ^z_j` be an arbitrarily chosen point of the cell `Y^z_j`, extended from `ℕ₀`
to `[0, ∞)` by piecewise linear interpolation; let `Σ` be the covariance matrix of Theorem 1.16.
For each fixed compact set `A ⊂ ℂ`, almost surely, as `ε → 0`, the maximum over `z ∈ A` of the
Prokhorov distance between the conditional law of `ε Ŷ^{z/ε}` given `H` and the law of Brownian
motion started from `z` with covariance matrix `Σ`, for the topology on curves modulo time
parametrization of (1.8), tends to `0`.

## Encoding

* Curves modulo time parametrization: `UnboundedRayCurveSpace 2`, continuous paths with unbounded
  range modulo zero distance for the local curve distance of (1.8) (the `e^{-r}`-weighted average
  over `r > 1` of the distance modulo time parametrization of the paths stopped at their exits from
  `B_r(0)`), with its Borel σ-algebra.
* The law modulo time parametrization of a law `μ` on continuous paths, `unboundedCurveLaw μ`, is
  the restriction of `μ` to the paths with unbounded range, projected to curve classes. A path law
  charging bounded paths loses that mass, so a Prokhorov bound against a probability law is never
  vacuous.
* The walk `Y^z` is given by the law `Q` of its jump chain (`IsSRWLaw`, as in Theorem 1.16), and
  `ε Ŷ` is the path through the points `ε p(Y_j)` at the integer times `j`, linearly interpolated
  (`CellConfig.scaledStepPath`).
* `H_z` is any cell containing `z`: the bound holds for every containing cell, hence for every
  choice of `H_z`. The point `p K ∈ K` is arbitrary and fixed before `A` and `ε`.
* For each compact `A` almost surely: the statement has one almost sure event for all compact sets
  (equivalent, since every compact set lies in one of countably many closed discs).
* `Σ` is the covariance of Theorem 1.16: the statement repeats the convergence of Theorem 1.16 for
  the same `target`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open LatticeProb.UnboundedRayIntervalIntegrand LatticeProb.UnboundedRayCurveSpace
open StatementIngredients

noncomputable section

local instance : MeasurableSpace (LatticeProb.UnboundedRayCurveSpace 2) := borel _

/-- The law modulo time parametrization of a law `μ` on continuous planar paths: the restriction of
`μ` to the paths with unbounded range, projected to their classes in `UnboundedRayCurveSpace 2`. -/
def unboundedCurveLaw (μ : Measure (Path 2)) : Measure (LatticeProb.UnboundedRayCurveSpace 2) :=
  (μ.comap (Subtype.val : UnboundedRay 2 → Path 2)).map project

namespace CellConfig

/-- `ε Ŷ`: the path through the points `ε p(ω j)` at the integer times `j`, linearly interpolated
(GMS, Theorem 3.10). -/
def scaledStepPath (H : CellConfig) (p : H.cells → Plane) (ε : ℝ) (ω : ℕ → H.cells) : Path 2 :=
  LatticeProb.ConstantStepInterpolation.continuousPlanePath 1 (fun n => ε • p (ω n))

/-- The law modulo time parametrization of `ε Ŷ` when the jump chain has law `Q`. -/
def walkCurveLaw (H : CellConfig) (p : H.cells → Plane) (ε : ℝ) (Q : Measure (ℕ → H.cells)) :
    Measure (LatticeProb.UnboundedRayCurveSpace 2) :=
  unboundedCurveLaw (Q.map (H.scaledStepPath p ε))

end CellConfig

/-- The law modulo time parametrization of Brownian motion with the covariance of `target`, started
from `z`: the local curve law of the translated Brownian path law. -/
def brownianCurveLaw (target : AnisotropicBrownianTarget) (z : Plane) :
    Measure (LatticeProb.UnboundedRayCurveSpace 2) :=
  translatedCurveProbability (target.pathLaw : Measure (Path 2))
    (ae_unbounded_range_anisotropicBrownian target) z

open CellConfig in
/-- **Gwynne–Miller–Sheffield, Theorem 3.10.** Under the hypotheses of Theorem 1.16, with the
Brownian covariance of Theorem 1.16, almost surely: for every choice of points `p K ∈ K`, every
compact set `A` and every `δ > 0`, for all small `ε > 0`, for every `z ∈ A`, every cell `K`
containing `z / ε` and every law `Q` of the simple random walk started from `K`, the Lévy–Prokhorov
distance between the law of `ε Ŷ` modulo time parametrization and the law of Brownian motion with
covariance `Σ` started from `z` modulo time parametrization is less than `δ`.

This declaration states a proposition; it does not assert that it has been proved. -/
def Theorem3_10 : Prop :=
  ∀ (μ : Measure GMSSpace) [IsProbabilityMeasure μ],
    MassTransport μ → ErgodicModuloScaling μ → FiniteExpectation μ → ConnectedAlongLines μ →
    ∃ target : AnisotropicBrownianTarget,
      (∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
        ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
          ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target) ∧
      ∀ᵐ H ∂μ, ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ∀ A : Set Plane, IsCompact A → ∀ δ : ℝ, 0 < δ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            ∀ z ∈ A, ∀ K : H.1.cells, ε⁻¹ • z ∈ ((K : Cell) : Set Plane) →
              ∀ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K Q →
                levyProkhorovEDist (H.1.walkCurveLaw p ε Q) (brownianCurveLaw target z) <
                  ENNReal.ofReal δ

end

end ReflectedGMS.GMS
