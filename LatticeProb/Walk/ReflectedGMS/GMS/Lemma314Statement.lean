import LatticeProb.Walk.ReflectedGMS.GMS.Theorem310Statement
import LatticeProb.Prob.CellConfigurations.CellConfigCovariantDyadicRelatives

/-!
# Gwynne–Miller–Sheffield, Lemma 3.14 — the statement

Source: E. Gwynne, J. Miller, S. Sheffield, *An invariance principle for ergodic scale-free random
environments*, arXiv:1807.07515, Lemma 3.14 (§3.3, p. 44), with Notation 3.13. Let `D` be the
uniform dyadic system of §2.1, independent of `H`, and `S_k` the square of `D` of generation `k`
containing the origin. For a square `S`, `S^P` is the union of the four dyadic parents of `S`, the
square with the same centre as `S` and side length `3|S|`. Almost surely, the supremum over all
`z ∈ S_k` of the Prokhorov distance between the conditional law given `(H, D)` of the point where
the linearly interpolated walk `Ŷ^z` exits `S_k^P` and the Euclidean harmonic measure on `∂S_k^P`
as viewed from `z`, with respect to `|S_k|⁻¹` times the Euclidean metric, tends to `0` as `k → ∞`.
Here "Euclidean harmonic" refers to the Brownian motion with the covariance matrix `Σ` of
Theorem 1.16 (§3.3, p. 43).

## Encoding

* The dyadic system is `q = (s, o¹, o²) ∼ dyadicLaw`, and `S_k = squareAt q.1 q.2.1 q.2.2 k 0`,
  the closed square `[a, a + ℓ] × [b, b + ℓ]` with `a = gridFloor q.1 q.2.1 k 0`,
  `b = gridFloor q.1 q.2.2 k 0` and `ℓ = 2 ^ (s + k)`, in the complex coordinates of the plane
  (`planeCoord`).
* `S^P` is used through its interior `(a - ℓ, a + 2ℓ) × (b - ℓ, b + 2ℓ)`
  (`openParentBlock a b ℓ`), and "the point where a path exits `S^P`" is the path at its first
  exit time from this open square (`exitPointFrom`, built on `BouRabeeGwynne.continuousExitTime`).
* `Ŷ^z` is the path through the points `p(Y_j)` at the integer times `j`, linearly interpolated
  (`CellConfig.scaledStepPath p 1`), where `Y` is the simple random walk started from a cell `K`
  containing `z`, with jump-chain law `Q` (`IsSRWLaw K Q`); the statement holds for every cell
  containing `z` and every choice of points `p K ∈ K`.
* The Euclidean harmonic measure of `∂U` viewed from `z` is the law of the first exit point from
  `U` of `z` plus the Brownian path of the target (`euclideanHarmonicMeasure`).
* The Prokhorov distance with respect to `ℓ⁻¹` times the Euclidean metric is the Lévy–Prokhorov
  distance between the images of the two laws under `x ↦ ℓ⁻¹ • x`.
* `Σ` is the covariance of Theorem 1.16: as in `Theorem3_10`, the statement repeats the convergence
  of Theorem 1.16 for the same `target`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

noncomputable section

/-- The point where the path `z + ω` first leaves `U`: the value of `z + ω` at its first exit time
from `U` (`BouRabeeGwynne.continuousExitTime U z ω`); the value `z + ω 0` if `z + ω` never leaves
`U`. -/
def exitPointFrom (U : Set Plane) (z : Plane) (ω : BouRabeeGwynne.BrownianPath 2) : Plane :=
  z + ω (BouRabeeGwynne.continuousExitTime U z ω).toNNReal

/-- The interior `(a - ℓ, a + 2ℓ) × (b - ℓ, b + 2ℓ)` of the parent block `S^P` of the square
`S = [a, a + ℓ] × [b, b + ℓ]` (the union of the four dyadic parents of `S`; GMS, Notation 3.13),
in the plane. -/
def openParentBlock (a b ℓ : ℝ) : Set Plane :=
  planeCoord '' {w : ℂ | a - ℓ < w.re ∧ w.re < a + 2 * ℓ ∧ b - ℓ < w.im ∧ w.im < b + 2 * ℓ}

/-- The Euclidean harmonic measure of `∂U` viewed from `z`, for the Brownian motion of `target`:
the law of the first exit point from `U` of the Brownian motion started from `z`. -/
def euclideanHarmonicMeasure (target : AnisotropicBrownianTarget) (U : Set Plane) (z : Plane) :
    Measure Plane :=
  (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)).map (exitPointFrom U z)

namespace CellConfig

/-- The law of the point where the linearly interpolated walk `Ŷ` exits `U`, when the jump chain
of the walk has law `Q`. -/
def walkExitLaw (H : CellConfig) (p : H.cells → Plane) (U : Set Plane)
    (Q : Measure (ℕ → H.cells)) : Measure Plane :=
  Q.map fun ω => exitPointFrom U 0 (H.scaledStepPath p 1 ω)

end CellConfig

/-- The side length `2 ^ (s + k)` of the squares of generation `k` of the dyadic system
`q = (s, o¹, o²)`. -/
def dyadicSide (q : DyadicCoord) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ (q.1 + (k : ℝ))

/-- The interior of the parent block `S_k^P` of the square `S_k` of generation `k` containing the
origin. -/
def originOpenParentBlock (q : DyadicCoord) (k : ℤ) : Set Plane :=
  openParentBlock (gridFloor q.1 q.2.1 k 0) (gridFloor q.1 q.2.2 k 0) (dyadicSide q k)

open CellConfig in
/-- **Gwynne–Miller–Sheffield, Lemma 3.14.** Under the hypotheses of Theorem 1.16, with the
Brownian covariance of Theorem 1.16, for almost every configuration `H` and almost every dyadic
system `q`: for every choice of points `p K ∈ K` and every `δ > 0`, for all large `k`, for every
`z ∈ S_k`, every cell `K` containing `z` and every law `Q` of the simple random walk started from
`K`, the Lévy–Prokhorov distance, after scaling by `|S_k|⁻¹`, between the law of the point where
`Ŷ` exits `S_k^P` and the Euclidean harmonic measure on `∂S_k^P` viewed from `z` is less than `δ`.

This declaration states a proposition; it does not assert that it has been proved. -/
def Lemma3_14 : Prop :=
  ∀ (μ : Measure GMSSpace) [IsProbabilityMeasure μ],
    MassTransport μ → ErgodicModuloScaling μ → FiniteExpectation μ → ConnectedAlongLines μ →
    ∃ target : AnisotropicBrownianTarget,
      (∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
        ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
          ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target) ∧
      ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ p : H.1.cells → Plane,
        (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℤ in atTop,
          ∀ z ∈ planeCoord '' squareAt q.1 q.2.1 q.2.2 k 0, ∀ K : H.1.cells,
            z ∈ ((K : Cell) : Set Plane) →
            ∀ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K Q →
              levyProkhorovEDist
                ((H.1.walkExitLaw p (originOpenParentBlock q k) Q).map
                  fun x => (dyadicSide q k)⁻¹ • x)
                ((euclideanHarmonicMeasure target (originOpenParentBlock q k) z).map
                  fun x => (dyadicSide q k)⁻¹ • x) < ENNReal.ofReal δ

end

end ReflectedGMS.GMS
