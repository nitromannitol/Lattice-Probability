import LatticeProb.Walk.ReflectedGMS.GMS.ExitPointClock
import LatticeProb.Walk.CellWalks.CellConfigFirstHitExitLaw
import LatticeProb.Walk.CellWalks.CellConfigSRWValidPaths
import LatticeProb.Walk.CellWalks.CellConfigFiniteExit

/-!
# Gwynne–Miller–Sheffield, Lemma 3.12 for the exit law of the walk from a parent block

The proof of Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515, p. 45) applies
Lemma 3.12 (p. 44): if the walk started from `x` disconnects `y` from the boundary cells before
hitting them with probability at least `1 - δ`, the exit laws of the walks started from `x` and
from `y` are at total variation distance at most `δ`. This module specializes the Lévy–Prokhorov
form of Lemma 3.12 proved in `LatticeProb.Walk.CellWalks.CellConfigFirstHitExitLaw` to the law
`walkExitLaw` of the point where `Ŷ` exits a bounded convex open set `U`, the boundary cells being
the cells meeting the frontier of an open set `V ⊆ U`.

* `CellConfig.LeavesBoundedSets`: almost surely the walk visits a cell disjoint from any given
  bounded set;
* `hitTime_frontier_ne_top_of_disjoint`: a walk along adjacent cells started from a cell meeting
  the open set `V` which visits a cell disjoint from `V` hits a cell meeting `∂V`;
* `walkExitLaw_eq_map_exitPointFrom`: the exit law of `Ŷ` is the exit law of the interpolated
  walk of Theorem 1.16 at scale `1`;
* `levyProkhorovEDist_walkExitLaw_le_of_separation`: Lemma 3.12 for `walkExitLaw`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open BouRabeeGwynne MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients

noncomputable section

namespace CellConfig

/-- Almost surely the simple random walk on `H` visits a cell disjoint from any given bounded
set, from every starting cell. -/
def LeavesBoundedSets (H : CellConfig) : Prop :=
  ∀ (K₀ : H.cells) (Q : Measure (ℕ → H.cells)), H.IsSRWLaw K₀ Q →
    ∀ B : Set Plane, Bornology.IsBounded B →
      ∀ᵐ ω ∂Q, ∃ n, Disjoint ((ω n : Cell) : Set Plane) B

end CellConfig

/-- The jump chain of the simple random walk started from `K₀` starts at `K₀` almost surely. -/
theorem ae_zero_eq_of_isSRWLaw {H : CellConfig} {K₀ : H.cells} {Q : Measure (ℕ → H.cells)}
    (hQ : H.IsSRWLaw K₀ Q) : ∀ᵐ ω ∂Q, ω 0 = K₀ := by
  let : IsProbabilityMeasure Q := hQ.1
  apply (mem_ae_iff_prob_eq_one ((measurableSet_singleton K₀).preimage
    (measurable_pi_apply 0))).2
  have heq : {ω : ℕ → H.cells | ω 0 = K₀} =
      {ω | ∀ i : Fin 1, ω i = (fun _ => K₀) i} := by
    ext ω
    constructor
    · intro h i
      fin_cases i
      exact h
    · intro h
      exact h 0
  change Q {ω : ℕ → H.cells | ω 0 = K₀} = 1
  rw [heq, hQ.2 0 (fun _ => K₀)]
  simp

private theorem measure_setOf_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Ω → Prop} (h : ∀ᵐ ω ∂μ, P ω) : μ {ω | P ω} = 1 := by
  apply le_antisymm prob_le_one
  have h0 : μ {ω | P ω}ᶜ = 0 := by
    rw [compl_ofPred]
    exact ae_iff.1 h
  calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
    _ = μ ({ω | P ω} ∪ {ω | P ω}ᶜ) := by rw [union_compl_self]
    _ ≤ μ {ω | P ω} + μ {ω | P ω}ᶜ := measure_union_le _ _
    _ = μ {ω | P ω} := by rw [h0, add_zero]

/-- **The walk hits the cells meeting `∂V`.** A walk along adjacent cells of a cell configuration,
started from a cell meeting the open set `V`, which visits a cell disjoint from `V`, hits a cell
meeting the frontier of `V`. -/
theorem hitTime_frontier_ne_top_of_disjoint {H : CellConfig} (hH : H.IsCellConfiguration)
    {V : Set Plane} (hV : IsOpen V) {ω : ℕ → H.cells}
    (hadj : ∀ n, H.Adj (ω n) (ω (n + 1)))
    (hstart : (((ω 0 : Cell) : Set Plane) ∩ V).Nonempty) {n : ℕ}
    (hn : Disjoint ((ω n : Cell) : Set Plane) V) :
    hitTime {K : H.cells | (((K : Cell) : Set Plane) ∩ frontier V).Nonempty} ω ≠ ⊤ := by
  intro htop
  have hnot : ∀ m, ¬ (((ω m : Cell) : Set Plane) ∩ frontier V).Nonempty := fun m hm =>
    htop.not_lt (lt_of_le_of_lt (hitTime_le_of_mem
      (show ω m ∈ {K : H.cells | (((K : Cell) : Set Plane) ∩ frontier V).Nonempty} from hm))
      (ENat.natCast_lt_top m))
  have key : ∀ m, (((ω m : Cell) : Set Plane) ∩ V).Nonempty →
      ((ω m : Cell) : Set Plane) ⊆ V := by
    intro m hm
    refine IsPreconnected.subset_left_of_subset_union hV isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) ?_ hm
      (hH.isConnected _ (ω m).2).isPreconnected
    intro x hx
    by_cases hc : x ∈ closure V
    · left
      by_contra hxV
      exact hnot m ⟨x, hx, hc, by rwa [hV.interior_eq]⟩
    · right
      exact hc
  have hsub : ∀ m, ((ω m : Cell) : Set Plane) ⊆ V := by
    intro m
    induction m with
    | zero => exact key 0 hstart
    | succ m ih =>
      obtain ⟨x, hx1, hx2⟩ := hH.adj_inter _ _ (hadj m)
      exact key (m + 1) ⟨x, hx2, ih hx1⟩
  obtain ⟨x, hx⟩ := (hH.interior_nonempty _ (ω n).2).mono interior_subset
  exact Set.disjoint_left.1 hn hx (hsub n hx)

/-- **The exit law of `Ŷ` and of the interpolated walk at scale `1`.** On a recurrent
configuration with positive holding times, the law of the point where `Ŷ` leaves the open set `U`
is the law of the point where the interpolated walk of Theorem 1.16 at scale `1` leaves `U`. -/
theorem walkExitLaw_eq_map_exitPointFrom {H : CellConfig} [Countable H.cells]
    (hrec : H.Recurrent) (hpos : ∀ K, 0 < H.holding K) {K₀ : H.cells}
    {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K₀ Q) (p : H.cells → Plane) {U : Set Plane}
    (hU : IsOpen U) :
    H.walkExitLaw p U Q = Q.map (fun ω => exitPointFrom U 0 (H.interpolatedWalk p 1 ω)) := by
  have h := CellConfig.map_walkExitLaw_smul hrec hpos hQ p (ε := 1) one_pos hU
  simp only [NNReal.coe_one, inv_one, one_smul, Set.preimage_id', Measure.map_id'] at h
  exact h

/-- **Lemma 3.12 for the exit law of `Ŷ`.** Let `H` be a recurrent cell configuration without
isolated cells on which the walk leaves bounded sets, `U` a bounded convex open set and `V ⊆ U` an
open set such that every cell meeting `∂V` lies in `U`. Let `x` and `y` be cells meeting `V`, with
`y ∈ B`. If with probability at least `1 - δ` the trace of the walk started from `x` before it
hits the cells meeting `∂V` separates `B` from those cells in the adjacency graph, then the laws
of the points where `Ŷ` started from `x` and from `y` leaves `U` are at Lévy–Prokhorov distance at
most `δ`. -/
theorem levyProkhorovEDist_walkExitLaw_le_of_separation {H : CellConfig} [Countable H.cells]
    (hH : H.IsCellConfiguration) (hne : ∀ K : H.cells, ∃ K' : H.cells, H.Adj K K')
    (hrec : H.Recurrent) (hleave : H.LeavesBoundedSets) {U V : Set Plane} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U) (hV : IsOpen V) (hVU : V ⊆ U)
    (p : H.cells → Plane) (hp : ∀ K : H.cells, p K ∈ ((K : Cell) : Set Plane))
    (hlast : ∀ K : H.cells, (((K : Cell) : Set Plane) ∩ frontier V).Nonempty →
      ((K : Cell) : Set Plane) ⊆ U)
    (B : Set H.cells) {x y : H.cells} {Qx Qy : Measure (ℕ → H.cells)}
    (hQx : H.IsSRWLaw x Qx) (hQy : H.IsSRWLaw y Qy)
    (hxV : (((x : Cell) : Set Plane) ∩ V).Nonempty) (hyV : (((y : Cell) : Set Plane) ∩ V).Nonempty)
    (hyB : y ∈ B) {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : 1 - δ ≤ (Qx {ω | GraphSeparates H.graph
      (traceBefore id {K : H.cells | (((K : Cell) : Set Plane) ∩ frontier V).Nonempty} ω) B
      {K : H.cells | (((K : Cell) : Set Plane) ∩ frontier V).Nonempty}}).toReal) :
    levyProkhorovEDist (H.walkExitLaw p U Qx) (H.walkExitLaw p U Qy) ≤ ENNReal.ofReal δ := by
  have hpos : ∀ K, 0 < H.holding K :=
    LatticeProb.CellConfigWalk.holding_pos_of_forall_exists_adj hH hne
  have hgood : ∀ {z : H.cells} {Q : Measure (ℕ → H.cells)}, H.IsSRWLaw z Q →
      (((z : Cell) : Set Plane) ∩ V).Nonempty →
      ∀ᵐ ω ∂Q, (((ω 0 : Cell) : Set Plane) ∩ V).Nonempty ∧ (∀ n, H.Adj (ω n) (ω (n + 1))) ∧
        H.JumpTimesUnbounded ω ∧ ∃ n, Disjoint ((ω n : Cell) : Set Plane) U := by
    intro z Q hQ hzV
    filter_upwards [ae_zero_eq_of_isSRWLaw hQ,
      LatticeProb.CellConfigWalk.ae_valid_paths_of_recurrent H hH hne hrec hQ,
      hleave z Q hQ U hUb] with ω h0 hval hleaveω
    refine ⟨?_, hval.2, hval.1, hleaveω⟩
    rw [h0]
    exact hzV
  have hhit : ∀ {z : H.cells} {Q : Measure (ℕ → H.cells)}, H.IsSRWLaw z Q →
      (((z : Cell) : Set Plane) ∩ V).Nonempty →
      ∀ᵐ ω ∂Q, hitTime {K : H.cells | (((K : Cell) : Set Plane) ∩ frontier V).Nonempty} ω ≠ ⊤ :=
    fun hQ hzV => (hgood hQ hzV).mono fun ω h => by
      obtain ⟨n, hn⟩ := h.2.2.2
      exact hitTime_frontier_ne_top_of_disjoint hH hV h.2.1 h.1 (hn.mono_right hVU)
  have hQxP := hQx.1
  have hQyP := hQy.1
  have h := LatticeProb.CellConfigSRW.levyProkhorovEDist_exitPosition_le_of_set_separation H hH
    hne hrec hV hVU hconv hU p hp hlast (ε := 1) one_pos
    (fun z hz => by rwa [NNReal.coe_one, one_smul]) B hQx hQy hyB hδ hD
    (measure_setOf_eq_one_of_ae (hhit hQx hxV)) (measure_setOf_eq_one_of_ae (hhit hQy hyV))
    ((hgood hQx hxV).and (hhit hQx hxV) |>.mono fun ω h => by
      obtain ⟨n, hn⟩ := h.1.2.2.2
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2,
        LatticeProb.CellConfigInterpolation.continuousExitTime_ne_top_of_visit H p ω hpos
          h.1.2.2.1 one_pos U n (by
            rw [NNReal.coe_one, one_smul]
            exact fun hU' => Set.disjoint_left.1 hn (hp (ω n)) hU')⟩)
    ((hgood hQy hyV).and (hhit hQy hyV) |>.mono fun ω h => by
      obtain ⟨n, hn⟩ := h.1.2.2.2
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2,
        LatticeProb.CellConfigInterpolation.continuousExitTime_ne_top_of_visit H p ω hpos
          h.1.2.2.1 one_pos U n (by
            rw [NNReal.coe_one, one_smul]
            exact fun hU' => Set.disjoint_left.1 hn (hp (ω n)) hU')⟩)
  rw [walkExitLaw_eq_map_exitPointFrom hrec hpos hQx p hU,
    walkExitLaw_eq_map_exitPointFrom hrec hpos hQy p hU]
  have hfun : (fun ω => exitPointFrom U 0 (H.interpolatedWalk p 1 ω)) = fun ω =>
      (H.interpolatedWalk p 1 ω) (continuousExitTime U 0 (H.interpolatedWalk p 1 ω)).toNNReal := by
    funext ω
    exact zero_add _
  rw [hfun]
  exact h

end

end ReflectedGMS.GMS
