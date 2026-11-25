import LatticeProb.Bonanno.ReflectedGMS.GMS.Lemma314LexMin
import LatticeProb.Bonanno.ReflectedGMS.GMS.Theorem116
import LatticeProb.Bonanno.ReflectedGMS.GMS.SquareExitRegularity
import LatticeProb.Bonanno.ReflectedGMS.GMS.GoodStartMeasurable
import LatticeProb.Bonanno.ReflectedGMS.GMS.BadStartFractionErgodic
import LatticeProb.Bonanno.ReflectedGMS.GMS.WalkLeavesBoundedSets

/-!
# Lemma 3.14 of GMS for the lexicographic minima, from the disconnection at the origin

Gwynne–Miller–Sheffield, arXiv:1807.07515, Lemma 3.14, for the walk through the lexicographic
minima of the cells (`lemma3_14_lexMin`), with its hypotheses discharged:

* the convergence and the recurrence by Theorem 1.16 (`theorem1_16`);
* the escape of the walk from bounded sets by connectedness along lines
  (`ae_leavesBoundedSets`);
* the continuity of the Brownian exit point from the parent blocks
  (`exitPointContinuousAt_unitSquareStarts`);
* the vanishing area fraction of bad starts (`badStartFractionTendsToZero`);
* the measurability of the good-start events (`measurableSet_goodStartEvent`).

The disconnection at the origin (`OriginDisconnection`, condition 3 on p. 45 of
arXiv:1807.07515) stays a hypothesis.

## Main results

* `lemma3_14_lexMin_of_originDisconnection`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

/-- **Lemma 3.14 of arXiv:1807.07515 for the walk through the lexicographic minima of the
cells**, under the hypotheses of Theorem 1.16 and the disconnection at the origin: there is a
Brownian target for which the convergence of Theorem 1.16 holds and, almost surely, for almost
every dyadic system, for every `δ > 0`, for all large `k`, for every `z ∈ S_k`, every cell `K`
containing `z` and every law `Q` of the simple random walk started from `K`, the exit law of `Ŷ`
from `S_k^P` and the Euclidean harmonic measure of `∂S_k^P` seen from `z`, both scaled by
`|S_k|⁻¹`, are at Lévy–Prokhorov distance less than `δ`. -/
theorem lemma3_14_lexMin_of_originDisconnection {μ : Measure GMSSpace} [IsProbabilityMeasure μ]
    (hMT : MassTransport μ) (hErg : ErgodicModuloScaling μ) (hFE : FiniteExpectation μ)
    (hL : ConnectedAlongLines μ)
    (horigin : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ OriginDisconnection μ δ η) :
    ∃ target : AnisotropicBrownianTarget,
      (∀ᵐ H ∂μ, ∀ (K₀ : H.1.cells) (Q : Measure (ℕ → H.1.cells)), H.1.IsSRWLaw K₀ Q →
        ∀ p : H.1.cells → Plane, (∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane)) →
          ConvergesWeaklyInC Q (H.1.interpolatedWalk p) target) ∧
      ∀ᵐ H ∂μ, ∀ᵐ q ∂dyadicLaw, ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℤ in atTop,
        ∀ z ∈ planeCoord '' squareAt q.1 q.2.1 q.2.2 k 0, ∀ K : H.1.cells,
          z ∈ ((K : Cell) : Set Plane) →
          ∀ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K Q →
            levyProkhorovEDist
              ((H.1.walkExitLaw (fun K : H.1.cells => InvarianceAssembly.lexMin (K : Cell))
                (originOpenParentBlock q k) Q).map fun x => (dyadicSide q k)⁻¹ • x)
              ((euclideanHarmonicMeasure target (originOpenParentBlock q k) z).map
                fun x => (dyadicSide q k)⁻¹ • x) < ENNReal.ofReal δ := by
  obtain ⟨target, hconv, hrec, -⟩ := theorem1_16 μ hMT hErg hFE hL
  exact ⟨target, hconv, lemma3_14_lexMin hMT hFE hL hconv hrec (ae_leavesBoundedSets hL)
    (exitPointContinuousAt_unitSquareStarts target) (badStartFractionTendsToZero hMT)
    (measurableSet_goodStartEvent target) horigin⟩

end ReflectedGMS.GMS
