/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module LQGMetric.Prob.SkorokhodPartition at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.Prob.WeakConvergenceAndTightness.SkorokhodPartition
import Mathlib.MeasureTheory.Measure.Portmanteau

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Skorokhod representation, step 1: partitions into small continuity sets

For a probability measure `P` on a separable pseudo-metric space `S` and `ε > 0` there is a
finite measurable partition `B 0, B 1, …, B k` of `S` with `P (∂ B i) = 0` for all `i`,
`P (B 0) < ε`, and `diam (B i) < ε` for `i ≥ 1` (indices `> k` give `∅`).

Source: Billingsley, *Convergence of Probability Measures*, 2nd ed. (1999), proof of
Theorem 6.7, first paragraph (p. 70, display (6.4)): cover `S` by countably many balls with
`P`-null boundary and radius `< ε / 2`, keep the first `k` of them (total mass `> 1 - ε`) and
disjointify. (Billingsley chooses the balls around all points of a separable support and
extracts a countable subcover; we take balls around a dense sequence with radii in
`(ε / 4, ε / 2)`, which gives the cover directly.)

The theorems of this file are proved by the theorems of the same name in `LatticeProb.Prob.WeakConvergenceAndTightness.SkorokhodPartition`.
-/

open MeasureTheory Set Metric Filter Topology Function
open scoped ENNReal

namespace LQGMetric

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]

lemma measure_frontier_union_null (P : Measure S) {s t : Set S} (hs : P (frontier s) = 0)
    (ht : P (frontier t) = 0) : P (frontier (s ∪ t)) = 0 :=
  LatticeProb.Skorokhod.measure_frontier_union_null P hs ht

lemma measure_frontier_inter_null (P : Measure S) {s t : Set S} (hs : P (frontier s) = 0)
    (ht : P (frontier t) = 0) : P (frontier (s ∩ t)) = 0 :=
  LatticeProb.Skorokhod.measure_frontier_inter_null P hs ht

lemma measure_frontier_compl_null (P : Measure S) {s : Set S} (hs : P (frontier s) = 0) :
    P (frontier sᶜ) = 0 :=
  LatticeProb.Skorokhod.measure_frontier_compl_null P hs

lemma measure_frontier_biUnion_range_null (P : Measure S) {A : ℕ → Set S}
    (hA : ∀ j, P (frontier (A j)) = 0) (k : ℕ) :
    P (frontier (⋃ l ∈ Finset.range k, A l)) = 0 :=
  LatticeProb.Skorokhod.measure_frontier_biUnion_range_null P hA k

/-- **Billingsley (6.4).** A finite partition of `S` into `P`-continuity sets, all but the first
of diameter `< ε`, the first of mass `< ε`. -/
theorem exists_skorokhodPartition [OpensMeasurableSpace S] [TopologicalSpace.SeparableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (B : ℕ → Set S), (∀ i, MeasurableSet (B i)) ∧ Pairwise (Disjoint on B) ∧
      (⋃ i, B i) = univ ∧ (∀ i, k < i → B i = ∅) ∧ (∀ i, P (frontier (B i)) = 0) ∧
      P (B 0) < ENNReal.ofReal ε ∧ ∀ i, i ≠ 0 → ∀ x ∈ B i, ∀ y ∈ B i, dist x y < ε :=
  LatticeProb.Skorokhod.exists_skorokhodPartition P hε

end LQGMetric
