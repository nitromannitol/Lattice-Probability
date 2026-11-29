import LatticeProb.Prob.CellConfigurations.CellConfigCovariantDyadicRelatives

/-!
# Gwynne–Miller–Sheffield, Lemma 3.14: few bad starting points in the squares around the origin

Let `H` be a random cell configuration satisfying the mass-transport principle and `D` an
independent uniform dyadic system, with origin squares `S_k`. Let `E(S, H, z)` be an event about a
square `S`, the configuration `H` and a starting point `z` which is covariant under the
similarities of the plane (for instance: the exit point of the walk on `H` started from the cell
of `z` from the parent block `S^P` is close in law to the harmonic measure of `∂S^P` seen from
`z`).

In the proof of Lemma 3.14 of arXiv:1807.07515 (p. 45) starting points `z_1, …, z_N` are sampled
uniformly from the capped square `Ŝ_m`, and the dyadic re-sampling property (Lemma 2.3) together
with Theorem 1.16 is used to pass from the start at the origin to the starts at the `z_j`, almost
surely along all `m`. This module states the almost sure property that this step provides to the
rest of the proof, as a named proposition (`BadStartFractionTendsToZero`): if almost surely the
origin is a good start for all large origin squares, then almost surely the Lebesgue fraction of
bad starting points `z ∈ S_k` (bad for the square `S_k` itself) tends to `0`. The assembly of
Theorem 3.10 takes it as a hypothesis; it is not proved here.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LatticeProb.CellConfigCappedSquare

open ReflectedGMS ReflectedGMS.GMS DyadicOffset

/-- **Few bad starts in the squares around the origin** (the almost sure form of the re-sampling
step in the proof of Lemma 3.14 of arXiv:1807.07515): for every event `E(S, H, z)` about a square,
a configuration and a starting point which is jointly measurable (in the corner coordinates of the
square, the configuration and the point) and covariant under the similarities of the plane, if
for `μ`-almost every configuration and almost every dyadic system the origin is a good start for
every large enough square `S_k` around the origin, then for `μ`-almost every configuration and
almost every dyadic system the Lebesgue fraction of the points `z ∈ S_k` at which `E(S_k, H, z)`
fails tends to `0` as `k → ∞`.

This declaration states a proposition; it does not assert that it has been proved. -/
def BadStartFractionTendsToZero (μ : Measure GMSSpace) : Prop :=
  ∀ E : Set ℂ → GMSSpace → ℂ → Prop,
    MeasurableSet {p : (ℝ × ℝ × ℝ) × GMSSpace × ℂ |
      E (cornerSquare p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2} →
    (∀ (s : ℝ) (u : Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' → ∀ (S : Set ℂ) (w : ℂ),
        (E ((fun z : ℂ => s • z + similarityOffset s u) '' S) H'
          (s • w + similarityOffset s u) ↔ E S H w)) →
    (∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ᶠ j : ℤ in atTop,
      E (squareAt q.1 q.2.1 q.2.2 j 0) H 0) →
    ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, Tendsto (fun j : ℤ =>
      (volume (squareAt q.1 q.2.1 q.2.2 j 0))⁻¹ *
        volume {z | z ∈ squareAt q.1 q.2.1 q.2.2 j 0 ∧
          ¬ E (squareAt q.1 q.2.1 q.2.2 j 0) H z}) atTop (𝓝 0)

end LatticeProb.CellConfigCappedSquare
